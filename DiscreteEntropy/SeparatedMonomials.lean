/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.SeparatedEvaluation
import DiscreteEntropy.EntropySeparatedPoints
import Mathlib.Data.Finset.Sort

/-! Order the support by degree and convert logarithmic point separation
to coefficient-independent polynomial evaluation. -/
noncomputable section
open scoped BigOperators
open MvPolynomial
namespace DiscreteEntropy.Approximation.Separated

theorem ordered_support (P : MvPolynomial (Fin 2) ℝ) (D : ℕ)
    (hD : P.totalDegree ≤ D) :
    ∃ e : Fin P.support.card ≃ {m // m ∈ P.support},
      ∀ i j, i < j →
        (e i).val 0+(e i).val 1 < (e j).val 0+(e j).val 1 ∨
        ((e i).val 0+(e i).val 1 = (e j).val 0+(e j).val 1 ∧
          (e i).val 0 < (e j).val 0) := by
  classical
  let key (m : {m // m ∈ P.support}) := (D+1)*(m.val 0+m.val 1)+m.val 0
  have hbound (m : {m // m ∈ P.support}) : m.val 0+m.val 1 ≤ D :=
    (support_plane_degree P m.property).trans hD
  have horder (m q : {m // m ∈ P.support}) (h : key m < key q) :
      m.val 0+m.val 1 < q.val 0+q.val 1 ∨
      (m.val 0+m.val 1 = q.val 0+q.val 1 ∧ m.val 0 < q.val 0) := by
    have hm := hbound m
    have hq := hbound q
    dsimp [key] at h
    rcases lt_trichotomy (m.val 0+m.val 1) (q.val 0+q.val 1) with hd | hd | hd
    · exact Or.inl hd
    · right
      constructor
      · exact hd
      · nlinarith only [h,hd]
    · exfalso
      nlinarith only [h,hd,hm,hq]
  have hinj : Function.Injective key := by
    intro m q he
    have hm := hbound m
    have hq := hbound q
    have hdeg : m.val 0+m.val 1 = q.val 0+q.val 1 := by
      dsimp [key] at he
      nlinarith only [he,hm,hq]
    have h0 : m.val 0 = q.val 0 := by
      dsimp [key] at he
      nlinarith only [he,hdeg]
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h0
    · change m.val 1 = q.val 1
      omega
  let T : Finset ℕ := Finset.univ.image key
  have hcard : T.card = P.support.card := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  let f : Fin P.support.card ↪o ℕ := T.orderEmbOfFin hcard
  have hex (i : Fin P.support.card) : ∃ q : {m // m ∈ P.support}, key q = f i := by
    have hi : f i ∈ T := T.orderEmbOfFin_mem hcard i
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hi
    exact ⟨q,hq⟩
  choose u hu using hex
  have huinj : Function.Injective u := by
    intro i j hij
    apply f.injective
    rw [← hu i,← hu j,hij]
  have husurj : Function.Surjective u := by
    intro q
    have hm : key q ∈ T := Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩
    have hrange : Set.range f = (T : Set ℕ) := T.range_orderEmbOfFin hcard
    have hmem : key q ∈ Set.range f := by rw [hrange]; exact hm
    obtain ⟨i,hi⟩ := hmem
    exact ⟨i,hinj ((hu i).trans hi)⟩
  let e := Equiv.ofBijective u ⟨huinj,husurj⟩
  refine ⟨e,?_⟩
  intro i j hij
  apply horder
  change key (u i) < key (u j)
  rw [hu i,hu j]
  exact f.strictMono hij

def monomial (z : Fin 2 → ℝ) (m : Fin 2 →₀ ℕ) : ℝ := z 0^m 0*z 1^m 1

theorem log_monomial (z : Fin 2 → ℝ) (hx : 0 < z 0) (hy : 0 < z 1)
    (m : Fin 2 →₀ ℕ) :
    Real.log (monomial z m) = -((m 0+m 1 : ℕ) : ℝ)*height z+(m 1 : ℝ)*tilt z := by
  rw [monomial,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  dsimp [height,tilt]
  rw [Real.log_div hy.ne' hx.ne']
  push_cast
  ring

theorem exponent_separation (D a b c d : ℕ) (hab : a+b ≤ D) (hcd : c+d ≤ D)
    (hord : a+b < c+d ∨ (a+b = c+d ∧ a < c))
    (A B g : ℝ) (hg : 0 ≤ g) (hB : g ≤ B) (hA : g ≤ A-(D : ℝ)*B) :
    g ≤ ((c : ℝ)+d-a-b)*A+((b : ℝ)-d)*B := by
  have hB0 : 0 ≤ B := hg.trans hB
  have hA0 : 0 ≤ A := by
    have hh := mul_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D) hB0
    linarith only [hg,hA,hh]
  rcases hord with h | ⟨h,hac⟩
  · have hdiff : (1 : ℝ) ≤ (c : ℝ)+d-a-b := by
      have hh : (a : ℝ)+b+1 ≤ (c : ℝ)+d := by
        exact_mod_cast (show a+b+1 ≤ c+d by omega)
      linarith only [hh]
    have hbd : -(D : ℝ) ≤ (b : ℝ)-d := by
      have hd : (d : ℝ) ≤ D := by exact_mod_cast (show d ≤ D by omega)
      have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      linarith only [hd,hb]
    have hpa := mul_le_mul_of_nonneg_right hdiff hA0
    have hpb := mul_le_mul_of_nonneg_right hbd hB0
    nlinarith only [hpa,hpb,hA]
  · have hdeg : (a : ℝ)+b = (c : ℝ)+d := by exact_mod_cast h
    have hbd : (1 : ℝ) ≤ (b : ℝ)-d := by
      have hh : (d : ℝ)+1 ≤ b := by exact_mod_cast (show d+1 ≤ b by omega)
      linarith only [hh]
    have hpb := mul_le_mul_of_nonneg_right hbd hB0
    have hzero : (c : ℝ)+d-a-b = 0 := by linarith only [hdeg]
    rw [hzero,zero_mul,zero_add]
    exact hB.trans (by simpa only [one_mul] using hpb)

theorem monomial_cross_ratio (D : ℕ) (z w : Fin 2 → ℝ)
    (hzx : 0 < z 0) (hzy : 0 < z 1) (hwx : 0 < w 0) (hwy : 0 < w 1)
    (g : ℝ) (hg : 0 ≤ g)
    (hB : g ≤ tilt w-tilt z)
    (hA : g ≤ height w-height z-(D : ℝ)*(tilt w-tilt z))
    (m q : Fin 2 →₀ ℕ) (hm : m 0+m 1 ≤ D) (hq : q 0+q 1 ≤ D)
    (hord : m 0+m 1 < q 0+q 1 ∨ (m 0+m 1 = q 0+q 1 ∧ m 0 < q 0)) :
    Real.exp g*monomial z m*monomial w q ≤ monomial z q*monomial w m := by
  have hpz (p : Fin 2 →₀ ℕ) : 0 < monomial z p := by unfold monomial; positivity
  have hpw (p : Fin 2 →₀ ℕ) : 0 < monomial w p := by unfold monomial; positivity
  have hh := exponent_separation D (m 0) (m 1) (q 0) (q 1) hm hq hord
    (height w-height z) (tilt w-tilt z) g hg hB hA
  apply (Real.log_le_log_iff (mul_pos (mul_pos (Real.exp_pos g) (hpz m)) (hpw q))
    (mul_pos (hpz q) (hpw m))).mp
  rw [Real.log_mul (mul_ne_zero (Real.exp_ne_zero g) (hpz m).ne') (hpw q).ne',
    Real.log_mul (Real.exp_ne_zero g) (hpz m).ne',
    Real.log_mul (hpz q).ne' (hpw m).ne',Real.log_exp,
    log_monomial z hzx hzy m,log_monomial w hwx hwy q,
    log_monomial z hzx hzy q,log_monomial w hwx hwy m]
  push_cast
  nlinarith only [hh]

end DiscreteEntropy.Approximation.Separated
