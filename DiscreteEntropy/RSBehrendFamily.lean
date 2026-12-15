/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Tactic

/-! Quantitative finite progression-free sets for the actual palette lift.
No entropy statement or universal stability conclusion is assumed here. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators Classical
namespace DiscreteEntropy.RSBehrend

theorem three_mul_le_eight_pow (d : ℕ) : 3*d ≤ 8^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hp0 : 0 < (8 : ℕ)^d := pow_pos (by norm_num) _
    rw [pow_succ]
    omega

theorem natCast_injOn_range (M : ℕ) :
    Set.InjOn (fun a : ℕ => (a : ZMod (2*M+1))) (Finset.range M : Set ℕ) := by
  intro a ha b hb he
  have haM : a<M := Finset.mem_range.mp ha
  have hbM : b<M := Finset.mem_range.mp hb
  have haN : a<2*M+1 := by omega
  have hbN : b<2*M+1 := by omega
  simpa only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt haN,Nat.mod_eq_of_lt hbN] using he

theorem natCast_threeAPFree (M : ℕ) (T : Finset ℕ) (hT : T ⊆ Finset.range M)
    (hf : ThreeAPFree (T : Set ℕ)) :
    ThreeAPFree ((T.image (fun a : ℕ => (a : ZMod (2*M+1)))) : Set (ZMod (2*M+1))) := by
  intro a ha b hb c hc he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
  have hiM : i<M := Finset.mem_range.mp (hT hi)
  have hjM : j<M := Finset.mem_range.mp (hT hj)
  have hkM : k<M := Finset.mem_range.mp (hT hk)
  have hleft : i+k<2*M+1 := by omega
  have hright : j+j<2*M+1 := by omega
  have he' : ((i+k : ℕ) : ZMod (2*M+1))=((j+j : ℕ) : ZMod (2*M+1)) := by
    simpa only [Nat.cast_add] using he
  have hnat : i+k=j+j := by
    simpa only [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hleft,Nat.mod_eq_of_lt hright] using he'
  have hij : i=j := hf hi hj hk hnat
  simp only [hij]

theorem exists_nat_family (d : ℕ) (hd : 0<d) :
    ∃ (M : ℕ) (T : Finset ℕ), T ⊆ Finset.range M ∧ ThreeAPFree (T : Set ℕ) ∧
      0<T.card ∧ 2^(d*d) ≤ 2*M+1 ∧ 2*M+1 ≤ T.card*2^(6*d) := by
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
  exact ⟨M,T,hT,hfree,hpos,hlower,hdensity⟩

end DiscreteEntropy.RSBehrend
