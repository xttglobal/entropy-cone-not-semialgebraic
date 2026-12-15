/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSBehrendFamily

/-! The actual Behrend family with an explicit ambient-size upper bound.
This exposes the size estimate needed for effective approximation and stability. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators Classical
namespace DiscreteEntropy.RSBehrend

theorem exists_bounded_family (d : ℕ) (hd : 0<d) :
    ∃ (M : ℕ) (T : Finset ℕ), T ⊆ Finset.range M ∧ ThreeAPFree (T : Set ℕ) ∧
      0<T.card ∧ 2^(d*d) ≤ 2*M+1 ∧ 2*M+1 ≤ T.card*2^(6*d) ∧
      2*M+1 ≤ 3*2^(d*(d+1)) ∧ T.card ≤ M := by
  let m : ℕ := 2^d
  let b : ℕ := 2*m-1
  let M : ℕ := b^d
  obtain ⟨T,hT,hcard,hfree⟩ := rothNumberNat_spec M
  have hm : 0<m := pow_pos (by norm_num) _
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd
  have hmR : (0 : ℝ)<m := by exact_mod_cast hm
  have hb : (m : ℝ)^d/((d : ℝ)*(m : ℝ)^2) ≤ (T.card : ℝ) := by
    simpa only [hcard,M,b,Nat.cast_pow,Nat.cast_mul] using (Behrend.bound_aux' d m)
  have hprodR : (m : ℝ)^d ≤ (T.card : ℝ)*((d : ℝ)*(m : ℝ)^2) :=
    (div_le_iff₀ (by positivity)).mp hb
  have hprod : m^d ≤ T.card*(d*m^2) := by exact_mod_cast hprodR
  have hpos : 0<T.card := by
    by_contra h
    have hzero : T.card=0 := Nat.eq_zero_of_not_pos h
    have hh : m^d ≤ 0 := by simpa only [hzero,zero_mul] using hprod
    exact (Nat.not_le_of_gt (pow_pos hm d)) hh
  have hmb : m≤b := by dsimp [b]; omega
  have hM : 0<M := pow_pos (lt_of_lt_of_le hm hmb) _
  have hlower : 2^(d*d) ≤ 2*M+1 := by
    calc
      2^(d*d)=(2^d)^d := by rw [pow_mul]
      _=m^d := rfl
      _≤M := Nat.pow_le_pow_left hmb d
      _≤2*M+1 := by omega
  have hbupper : b≤2*m := by dsimp [b]; omega
  have hupper : 2*M+1 ≤ 3*m*(m^d) := by
    calc
      2*M+1 ≤ 3*M := by omega
      _ ≤ 3*((2*m)^d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbupper d)
      _ = 3*m*(m^d) := by rw [mul_pow]; change 3*(m*m^d)=3*m*m^d; ring
  have hdensity : 2*M+1 ≤ T.card*2^(6*d) := by
    calc
      2*M+1 ≤ 3*m*(m^d) := hupper
      _ ≤ 3*m*(T.card*(d*m^2)) := Nat.mul_le_mul_left _ hprod
      _ = (3*d)*(m^3)*T.card := by ring
      _ ≤ (8^d)*(m^3)*T.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (three_mul_le_eight_pow d))
      _ = 2^(3*d+d*3)*T.card := by
        dsimp [m]
        rw [show (8 : ℕ)=2^3 by norm_num,← pow_mul,← pow_mul,← pow_add]
      _ = T.card*2^(6*d) := by
        rw [show 3*d+d*3=6*d by omega, Nat.mul_comm]
  have hnupper : 2*M+1 ≤ 3*2^(d*(d+1)) := by
    calc
      2*M+1 ≤ 3*m*(m^d) := hupper
      _ = 3*2^(d*(d+1)) := by
        dsimp [m]
        rw [← pow_mul, mul_assoc, ← pow_add]
        congr 2
        ring
  have hsize : T.card ≤ M := by simpa using Finset.card_le_card hT
  exact ⟨M,T,hT,hfree,hpos,hlower,hdensity,hnupper,hsize⟩


end DiscreteEntropy.RSBehrend
