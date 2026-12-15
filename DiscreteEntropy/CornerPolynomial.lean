/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.CornerDominance
import DiscreteEntropy.PolynomialCoefficientBounds

/-! A one-polynomial sign condition cannot isolate one quadrant at every
scale down to an explicit degree-dependent floor. -/
noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace DiscreteEntropy.Approximation.Corner

theorem sum_residual_lt {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (i : α) (hi : 0 < |f i|)
    (hf : ∀ j, j ≠ i → (4*Fintype.card α : ℝ)*|f j| < |f i|) :
    |(∑ j, f j)-f i| < |f i| := by
  classical
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have he : (∑ j, f j)-f i = ∑ j ∈ Finset.univ.erase i, f j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  rw [he]
  have hs : (4*Fintype.card α : ℝ)*|∑ j ∈ Finset.univ.erase i, f j| ≤
      (Fintype.card α : ℝ)*|f i| := by
    calc
      _ ≤ (4*Fintype.card α : ℝ)*(∑ j ∈ Finset.univ.erase i, |f j|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = ∑ j ∈ Finset.univ.erase i, (4*Fintype.card α : ℝ)*|f j| := by rw [Finset.mul_sum]
      _ ≤ ∑ _j ∈ Finset.univ.erase i, |f i| := by
        apply Finset.sum_le_sum
        intro j hj
        exact (hf j (Finset.mem_erase.mp hj).1).le
      _ = ((Finset.univ.erase i).card : ℝ)*|f i| := by simp
      _ ≤ (Fintype.card α : ℝ)*|f i| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset (a := i) (s := Finset.univ)))
  have hp := mul_pos hn hi
  nlinarith only [hs,hp]

theorem same_leading_sign (a b c : ℝ) (ha : |a-c| < |c|)
    (hb : |b-c| < |c|) (h : a ≤ 0) : b < 0 := by
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc] at ha'
    linarith only [ha'.1,h]
  · rw [abs_of_neg (lt_of_not_ge hc)] at hb'
    linarith only [hb'.2]

theorem same_monomial_corner (a b : ℕ) :
    ∃ sx sy : ℝ, |sx|=1 ∧ |sy|=1 ∧ (sx=-1 ∨ sy=-1) ∧ sx^a*sy^b=1 := by
  by_cases ha : Even a
  · exact ⟨-1,1,by norm_num,by norm_num,Or.inl rfl,by simp [ha.neg_one_pow]⟩
  by_cases hb : Even b
  · exact ⟨1,-1,by norm_num,by norm_num,Or.inr rfl,by simp [hb.neg_one_pow]⟩
  have hao : Odd a := Nat.not_even_iff_odd.mp ha
  have hbo : Odd b := Nat.not_even_iff_odd.mp hb
  exact ⟨-1,-1,by norm_num,by norm_num,Or.inl rfl,by simp [hao.neg_one_pow,hbo.neg_one_pow]⟩

def exponent (D : ℕ) (m : Fin 2 →₀ ℕ) : ℕ := m 0+(D+1)*m 1

theorem exponent_injective (P : MvPolynomial (Fin 2) ℝ) (D : ℕ)
    (hD : P.totalDegree ≤ D) :
    Function.Injective (fun m : {m // m ∈ P.support} => exponent D m.val) := by
  intro m n h
  have hm := (support_plane_degree P m.property).trans hD
  have hn := (support_plane_degree P n.property).trans hD
  have hh := congrArg (fun t => t % (D+1)) h
  have h0 : m.val 0=n.val 0 := by
    simpa [exponent,Nat.add_mod,Nat.mod_eq_of_lt (show m.val 0<D+1 by omega),
      Nat.mod_eq_of_lt (show n.val 0<D+1 by omega)] using hh
  have h1 : m.val 1=n.val 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < D+1 by omega)
    dsimp [exponent] at h
    omega
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem eval_support_sum (P : MvPolynomial (Fin 2) ℝ) (z : Plane) :
    eval z P = ∑ m : {m // m ∈ P.support}, P.coeff m.val*(z 0^m.val 0*z 1^m.val 1) := by
  rw [plane_eval_sum]
  exact (Finset.sum_attach _ _).symm

theorem corner_weight (D : ℕ) (t sx sy : ℝ) (ht : 0 ≤ t)
    (hx : |sx|=1) (hy : |sy|=1) (m : Fin 2 →₀ ℕ) :
    |(sx*t)^m 0*(sy*t^(D+1))^m 1| = t^(exponent D m) := by
  rw [abs_mul,abs_pow,abs_pow,abs_mul,abs_mul,hx,hy,abs_of_nonneg ht,
    abs_of_nonneg (pow_nonneg ht _)]
  simp only [one_mul,← pow_mul,← pow_add,exponent]

def errorFloor (D : ℕ) : ℝ :=
  Real.exp (-((3*((D+1 : ℕ)^2)^2+1 : ℕ) : ℝ)*
    Real.log (4*((D+1 : ℕ)^2) : ℝ)*(D+1))

theorem scale_bounds (D n r : ℕ) (hn : 0 < n) (hnD : n ≤ (D+1)^2)
    (hr : r ≤ n^2) :
    let t := Real.exp (-((3*(r : ℝ)+1)*Real.log (4*n : ℝ)))
    0 < t ∧ t ≤ 1/4 ∧ errorFloor D ≤ t^(D+1) := by
  dsimp only
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log (4*n : ℝ) := Real.log_nonneg (by linarith only [hn1])
  have hlarge : Real.log (4*n : ℝ) ≤ (3*(r : ℝ)+1)*Real.log (4*n : ℝ) := by
    have hh := mul_nonneg (Nat.cast_nonneg r) hL
    nlinarith only [hh]
  refine ⟨Real.exp_pos _,?_,?_⟩
  · calc
      _ ≤ Real.exp (-Real.log (4*n : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hlarge)
      _ = (4*n : ℝ)⁻¹ := by rw [Real.exp_neg,Real.exp_log (by positivity)]
      _ ≤ 1/4 := by rw [inv_eq_one_div]; apply (div_le_iff₀ (by positivity : (0 : ℝ)<4*n)).mpr; nlinarith only [hn1]
  · rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hrD : r ≤ ((D+1)^2)^2 := hr.trans (Nat.pow_le_pow_left hnD 2)
    have hrc : (3*(r : ℝ)+1) ≤ (3*(((D+1)^2)^2 : ℕ)+1 : ℕ) := by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 3 hrD) 1
    have hlog : Real.log (4*n : ℝ) ≤ Real.log (4*((D+1 : ℕ)^2) : ℝ) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.mul_le_mul_left 4 hnD
    have hh := mul_le_mul hrc hlog hL (by positivity : (0 : ℝ) ≤ (3*(((D+1)^2)^2 : ℕ)+1 : ℕ))
    have hfinal := mul_le_mul_of_nonneg_right hh (by positivity : (0 : ℝ) ≤ D+1)
    push_cast at *
    nlinarith only [hfinal]

theorem polynomial_corner_witness (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0)
    (D : ℕ) (hD : P.totalDegree ≤ D) :
    ∃ t sx sy : ℝ, 0 < t ∧ t ≤ 1/4 ∧ errorFloor D ≤ t^(D+1) ∧
      |sx|=1 ∧ |sy|=1 ∧ (sx=-1 ∨ sy=-1) ∧
      (eval ![t,t^(D+1)] P ≤ 0 → eval ![sx*t,sy*t^(D+1)] P < 0) := by
  classical
  let α := {m // m ∈ P.support}
  haveI : Nonempty α := by
    obtain ⟨m,hm⟩ := support_nonempty.mpr hP
    exact ⟨⟨m,hm⟩⟩
  let c : α → ℝ := fun m => P.coeff m.val
  let w : α → ℕ := fun m => exponent D m.val
  have hc : ∀ m, c m ≠ 0 := fun m => mem_support_iff.mp m.property
  have hw : Function.Injective w := exponent_injective P D hD
  obtain ⟨r,i,hi⟩ := exists_dominant_power c w hc hw
  let t : ℝ := Real.exp (-((3*(r.val : ℝ)+1)*Real.log (4*Fintype.card α)))
  change ∀ j, j ≠ i → (4*Fintype.card α : ℝ)*(|c j| *t^(w j)) < |c i| *t^(w i) at hi
  have hnD : Fintype.card α ≤ (D+1)^2 := by
    simpa [α] using support_plane_card P D hD
  obtain ⟨ht,ht1,hfloor⟩ := scale_bounds D (Fintype.card α) r.val Fintype.card_pos hnD (by omega)
  change 0 < t at ht
  change t ≤ 1/4 at ht1
  change errorFloor D ≤ t^(D+1) at hfloor
  obtain ⟨sx,sy,hx,hy,hneg,hmono⟩ := same_monomial_corner (i.val 0) (i.val 1)
  let f : ℝ → ℝ → α → ℝ := fun a b m =>
    c m*((a*t)^m.val 0*(b*t^(D+1))^m.val 1)
  have habs (a b : ℝ) (ha : |a|=1) (hb : |b|=1) (m : α) :
      |f a b m| = |c m| *t^(w m) := by
    dsimp only [f,w]
    rw [abs_mul,corner_weight D t a b ht.le ha hb]
  have hres (a b : ℝ) (ha : |a|=1) (hb : |b|=1) :
      |eval ![a*t,b*t^(D+1)] P-f a b i| < |f a b i| := by
    have hfi : 0 < |f a b i| := by
      rw [habs a b ha hb i]
      exact mul_pos (abs_pos.mpr (hc i)) (pow_pos ht _)
    have hdom : ∀ j, j ≠ i → (4*Fintype.card α : ℝ)*|f a b j| < |f a b i| := by
      intro j hji
      rw [habs a b ha hb j,habs a b ha hb i]
      exact hi j hji
    have hh := sum_residual_lt (f a b) i hfi hdom
    rw [eval_support_sum]
    simpa [f,c,α] using hh
  have hsame : f sx sy i=f 1 1 i := by
    dsimp only [f]
    rw [mul_pow,mul_pow]
    calc
      _ = c i*(sx^i.val 0*sy^i.val 1)*(t^i.val 0*(t^(D+1))^i.val 1) := by ring
      _ = _ := by rw [hmono]; simp
  refine ⟨t,sx,sy,ht,ht1,hfloor,hx,hy,hneg,?_⟩
  intro hp
  have hp' := hres 1 1 (by norm_num) (by norm_num)
  have hq' := hres sx sy hx hy
  simp only [one_mul] at hp'
  rw [hsame] at hq'
  exact same_leading_sign _ _ _ hp' hq' hp

end DiscreteEntropy.Approximation.Corner
