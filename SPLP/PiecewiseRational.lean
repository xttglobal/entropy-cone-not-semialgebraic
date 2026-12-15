/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialSignDomain

/-! Finite rational covers for parameter functions. The denominators are
nonzero on their pieces; inverse at zero gets its own explicit piece. -/
namespace SPLP.RealElimination
noncomputable section
open Set MvPolynomial
open scoped Classical
variable {ι : Type*}

def PiecewiseRational (C : PolynomialSignDomain ι) (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (S : I → Set (ι → ℝ))
    (p q : I → MvPolynomial ι ℝ),
    (∀ i, C.holds (S i)) ∧ (∀ x, ∃ i, x ∈ S i) ∧
    ∀ i x, x ∈ S i → eval x (q i) ≠ 0 ∧ f x = eval x (p i) / eval x (q i)

namespace PiecewiseRational
variable {C : PolynomialSignDomain ι} {f g : (ι → ℝ) → ℝ}

theorem polynomial (C : PolynomialSignDomain ι) (p : MvPolynomial ι ℝ) :
    PiecewiseRational C (fun x => eval x p) := by
  refine ⟨Unit, inferInstance, fun _ => Set.univ, fun _ => p, fun _ => 1,
    fun _ => C.univ, fun _ => ⟨(), Set.mem_univ _⟩, ?_⟩
  intro i x hx
  simp

theorem const (C : PolynomialSignDomain ι) (c : ℝ) : PiecewiseRational C (fun _ => c) := by
  simpa using polynomial C (MvPolynomial.C c)

theorem congr (hf : PiecewiseRational C f) (h : ∀ x, f x = g x) : PiecewiseRational C g := by
  exact funext h ▸ hf

theorem add (hf : PiecewiseRational C f) (hg : PiecewiseRational C g) :
    PiecewiseRational C (fun x => f x + g x) := by
  obtain ⟨I, hI, S, p, q, hS, coverS, hF⟩ := hf
  obtain ⟨J, hJ, T, r, s, hT, coverT, hG⟩ := hg
  letI := hI
  letI := hJ
  refine ⟨I × J, inferInstance, fun ij => S ij.1 ∩ T ij.2,
    fun ij => p ij.1 * s ij.2 + q ij.1 * r ij.2, fun ij => q ij.1 * s ij.2,
    fun ij => C.inter (hS ij.1) (hT ij.2), ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := coverS x
    obtain ⟨j, hj⟩ := coverT x
    exact ⟨(i, j), hi, hj⟩
  · rintro ⟨i, j⟩ x ⟨hi, hj⟩
    obtain ⟨hqi, hfi⟩ := hF i x hi
    obtain ⟨hsj, hgj⟩ := hG j x hj
    simp only [eval_mul, eval_add]
    exact ⟨mul_ne_zero hqi hsj, by rw [hfi, hgj]; exact div_add_div _ _ hqi hsj⟩

theorem mul (hf : PiecewiseRational C f) (hg : PiecewiseRational C g) :
    PiecewiseRational C (fun x => f x * g x) := by
  obtain ⟨I, hI, S, p, q, hS, coverS, hF⟩ := hf
  obtain ⟨J, hJ, T, r, s, hT, coverT, hG⟩ := hg
  letI := hI
  letI := hJ
  refine ⟨I × J, inferInstance, fun ij => S ij.1 ∩ T ij.2,
    fun ij => p ij.1 * r ij.2, fun ij => q ij.1 * s ij.2,
    fun ij => C.inter (hS ij.1) (hT ij.2), ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := coverS x
    obtain ⟨j, hj⟩ := coverT x
    exact ⟨(i, j), hi, hj⟩
  · rintro ⟨i, j⟩ x ⟨hi, hj⟩
    obtain ⟨hqi, hfi⟩ := hF i x hi
    obtain ⟨hsj, hgj⟩ := hG j x hj
    simp only [eval_mul]
    exact ⟨mul_ne_zero hqi hsj, by rw [hfi, hgj]; exact div_mul_div_comm _ _ _ _⟩

theorem neg (hf : PiecewiseRational C f) : PiecewiseRational C (fun x => -f x) := by
  simpa using (const C (-1)).mul hf

theorem sub (hf : PiecewiseRational C f) (hg : PiecewiseRational C g) :
    PiecewiseRational C (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem inv (hf : PiecewiseRational C f) : PiecewiseRational C (fun x => (f x)⁻¹) := by
  obtain ⟨I, hI, S, p, q, hS, coverS, hF⟩ := hf
  letI := hI
  refine ⟨I ⊕ I, inferInstance,
    Sum.elim (fun i => S i ∩ {x | eval x (p i) = 0})
      (fun i => S i ∩ {x | eval x (p i) ≠ 0}),
    Sum.elim (fun _ => 0) q, Sum.elim (fun _ => 1) p, ?_, ?_, ?_⟩
  · intro k
    cases k with
    | inl i => exact C.inter (hS i) (C.zero (p i))
    | inr i => exact C.inter (hS i) (C.nonzero (p i))
  · intro x
    obtain ⟨i, hi⟩ := coverS x
    by_cases hz : eval x (p i) = 0
    · exact ⟨Sum.inl i, hi, hz⟩
    · exact ⟨Sum.inr i, hi, hz⟩
  · intro k x hk
    cases k with
    | inl i =>
      obtain ⟨hi, hz⟩ := hk
      obtain ⟨hq, hf⟩ := hF i x hi
      change eval x (1 : MvPolynomial ι ℝ) ≠ 0 ∧
        (f x)⁻¹ = eval x (0 : MvPolynomial ι ℝ) / eval x 1
      simp only [map_one, map_zero]
      exact ⟨one_ne_zero, by rw [hf, hz]; simp⟩
    | inr i =>
      obtain ⟨hi, hz⟩ := hk
      obtain ⟨hq, hf⟩ := hF i x hi
      change eval x (p i) ≠ 0 ∧ (f x)⁻¹ = eval x (q i) / eval x (p i)
      exact ⟨hz, by rw [hf, inv_div]⟩

theorem div (hf : PiecewiseRational C f) (hg : PiecewiseRational C g) :
    PiecewiseRational C (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

/-- Branch on a finite-Boolean polynomial sign set, without projecting a graph. -/
theorem ite (S : Set (ι → ℝ)) (hS : C.holds S)
    (hf : PiecewiseRational C f) (hg : PiecewiseRational C g) :
    PiecewiseRational C (fun x => if x ∈ S then f x else g x) := by
  obtain ⟨I, hI, A, p, q, hA, coverA, hF⟩ := hf
  obtain ⟨J, hJ, B, r, s, hB, coverB, hG⟩ := hg
  letI := hI
  letI := hJ
  refine ⟨I ⊕ J, inferInstance,
    Sum.elim (fun i => A i ∩ S) (fun j => B j ∩ Sᶜ),
    Sum.elim p r, Sum.elim q s, ?_, ?_, ?_⟩
  · intro k
    cases k with
    | inl i => exact C.inter (hA i) hS
    | inr j => exact C.inter (hB j) (C.compl hS)
  · intro x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ := coverA x
      exact ⟨Sum.inl i, hi, hx⟩
    · obtain ⟨j, hj⟩ := coverB x
      exact ⟨Sum.inr j, hj, hx⟩
  · intro k x hk
    cases k with
    | inl i =>
      obtain ⟨hi, hx⟩ := hk
      simpa only [Sum.elim_inl, if_pos hx] using hF i x hi
    | inr j =>
      obtain ⟨hj, hx⟩ := hk
      simpa only [Sum.elim_inr, if_neg hx] using hG j x hj

theorem pow (hf : PiecewiseRational C f) (n : ℕ) :
    PiecewiseRational C (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using const C 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem sum {κ : Type*} (s : Finset κ) (a : κ → (ι → ℝ) → ℝ)
    (ha : ∀ i ∈ s, PiecewiseRational C (a i)) :
    PiecewiseRational C (fun x => ∑ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using const C 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (ha i (by simp)).add (ih (fun j hj => ha j (by simp [hj])))

theorem prod {κ : Type*} (s : Finset κ) (a : κ → (ι → ℝ) → ℝ)
    (ha : ∀ i ∈ s, PiecewiseRational C (a i)) :
    PiecewiseRational C (fun x => ∏ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using const C 1
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (ha i (by simp)).mul (ih (fun j hj => ha j (by simp [hj])))

end PiecewiseRational
end
end SPLP.RealElimination
