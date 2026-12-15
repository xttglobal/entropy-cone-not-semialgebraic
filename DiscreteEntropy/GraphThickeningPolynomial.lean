/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.PolynomialSublevelThickening
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Basic

/-! Four strict polynomial inequalities thicken the graph of a linear map
over a compact polynomial sublevel. Their frontier has degree at most d+6. -/
noncomputable section
open Set Metric MvPolynomial
open scoped BigOperators
namespace DiscreteEntropy.ProjectionBoundary

def strictRegion {n : ℕ} {I : Type*} (A : I → MvPolynomial (Fin n) ℝ) :
    Set (Fin n → ℝ) := {x | ∀ i, eval x (A i) < 0}

theorem strictRegion_open {n : ℕ} {I : Type*} [Finite I]
    (A : I → MvPolynomial (Fin n) ℝ) : IsOpen (strictRegion A) := by
  simp only [strictRegion, setOf_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt (A i).continuous_eval continuous_const)

theorem strictRegion_frontier_zero {n : ℕ} {I : Type*} [Fintype I]
    (A : I → MvPolynomial (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : x ∈ frontier (strictRegion A)) : eval x (∏ i, A i) = 0 := by
  classical
  have hle (i : I) : eval x (A i) ≤ 0 :=
    closure_minimal (fun y hy => (hy i).le)
      (isClosed_le (A i).continuous_eval continuous_const) hx.1
  by_contra hn
  have hnon : ∀ i, eval x (A i) ≠ 0 := by
    simpa only [map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left] using hn
  have hm : x ∈ strictRegion A := fun i => lt_of_le_of_ne (hle i) (hnon i)
  exact hx.2 (by simpa only [(strictRegion_open A).interior_eq] using hm)

theorem strictRegion_product_ne_zero {n : ℕ} {I : Type*} [Fintype I]
    (A : I → MvPolynomial (Fin n) ℝ) (hne : (strictRegion A).Nonempty) :
    (∏ i, A i) ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := hne
  intro h
  have hn : ∏ i, eval x (A i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => ne_of_lt (hx i))
  apply hn
  simp only [← map_prod, h, map_zero]

def ambientHead (v : Fin 17 → ℝ) : Fin 15 → ℝ := fun i => v (i.castAdd 2)
def ambientTail (v : Fin 17 → ℝ) : Fin 2 → ℝ := fun j => v (j.natAdd 15)
def graphPack (w : Fin 15 → ℝ) (z : Fin 2 → ℝ) : Fin 17 → ℝ := Fin.append w z
def matrixImage (A : Fin 2 → Fin 15 → ℝ) (w : Fin 15 → ℝ) : Fin 2 → ℝ :=
  fun j => ∑ i, A j i * w i

@[simp] theorem ambientHead_pack (w : Fin 15 → ℝ) (z : Fin 2 → ℝ) :
    ambientHead (graphPack w z) = w := by ext i; simp [ambientHead, graphPack]
@[simp] theorem ambientTail_pack (w : Fin 15 → ℝ) (z : Fin 2 → ℝ) :
    ambientTail (graphPack w z) = z := by ext i; simp [ambientTail, graphPack]
@[simp] theorem graphPack_head_tail (v : Fin 17 → ℝ) :
    graphPack (ambientHead v) (ambientTail v) = v := Fin.append_castAdd_natAdd

theorem continuous_ambientHead : Continuous ambientHead :=
  continuous_pi (fun i => continuous_apply (i.castAdd 2))
theorem continuous_ambientTail : Continuous ambientTail :=
  continuous_pi (fun i => continuous_apply (i.natAdd 15))
theorem continuous_matrixImage (A : Fin 2 → Fin 15 → ℝ) : Continuous (matrixImage A) := by
  unfold matrixImage
  fun_prop
theorem continuous_graphPack :
    Continuous (fun p : (Fin 15 → ℝ) × (Fin 2 → ℝ) => graphPack p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (m := 15) (n := 2) (fun j => ?_) (fun j => ?_) i
  · simpa only [graphPack, Fin.append_left, Function.comp_def] using (continuous_apply j).comp continuous_fst
  · simpa only [graphPack, Fin.append_right, Function.comp_def] using (continuous_apply j).comp continuous_snd

def graphRow (A : Fin 2 → Fin 15 → ℝ) (j : Fin 2) : MvPolynomial (Fin 17) ℝ :=
  X (j.natAdd 15) - ∑ i, C (A j i) * X (i.castAdd 2)
def quadraticCut : MvPolynomial (Fin 17) ℝ := ∑ i : Fin 15, X (i.castAdd 2) ^ 2

theorem eval_graphRow (A : Fin 2 → Fin 15 → ℝ) (j : Fin 2) (v : Fin 17 → ℝ) :
    eval v (graphRow A j) = ambientTail v j - matrixImage A (ambientHead v) j := by
  simp [graphRow, ambientTail, matrixImage, ambientHead]
theorem eval_quadraticCut (v : Fin 17 → ℝ) :
    eval v quadraticCut = squareSum (ambientHead v) := by
  simp [quadraticCut, squareSum, ambientHead]

theorem graphRow_degree (A : Fin 2 → Fin 15 → ℝ) (j : Fin 2) :
    (graphRow A j).totalDegree ≤ 1 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · simp
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp)
theorem quadraticCut_degree : quadraticCut.totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro i _
  simp

def graphAtoms (A : Fin 2 → Fin 15 → ℝ) (P : MvPolynomial (Fin 15) ℝ)
    (r δ : ℝ) : Fin 4 → MvPolynomial (Fin 17) ℝ :=
  ![rename (Fin.castAdd 2) P - C δ, quadraticCut - C r,
    graphRow A 0 ^ 2 - C (δ ^ 2), graphRow A 1 ^ 2 - C (δ ^ 2)]

theorem graphAtoms_region (A : Fin 2 → Fin 15 → ℝ) (P : MvPolynomial (Fin 15) ℝ)
    (r δ : ℝ) (hδ : 0 < δ) (v : Fin 17 → ℝ) :
    v ∈ strictRegion (graphAtoms A P r δ) ↔
      eval (ambientHead v) P < δ ∧ squareSum (ambientHead v) < r ∧
        dist (ambientTail v) (matrixImage A (ambientHead v)) < δ := by
  have hsq (a : ℝ) : a ^ 2 < δ ^ 2 ↔ |a| < δ := by
    rw [← sq_abs a]
    exact sq_lt_sq₀ (abs_nonneg a) hδ.le
  have hren : eval v (rename (Fin.castAdd 2) P) = eval (ambientHead v) P := by
    rw [eval_rename]
    rfl
  simp [strictRegion, Fin.forall_fin_succ, graphAtoms,
    eval_quadraticCut, eval_graphRow, hsq, dist_pi_lt_iff hδ, Real.dist_eq,
    hren]

theorem graphAtoms_product_degree (A : Fin 2 → Fin 15 → ℝ)
    (P : MvPolynomial (Fin 15) ℝ) (r δ : ℝ) :
    (∏ i, graphAtoms A P r δ i).totalDegree ≤ P.totalDegree + 6 := by
  have h0 : (graphAtoms A P r δ 0).totalDegree ≤ P.totalDegree :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_rename_le (Fin.castAdd 2) P) (by simp))
  have h1 : (graphAtoms A P r δ 1).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le quadraticCut_degree (by simp))
  have hrow (j : Fin 2) : (graphRow A j ^ 2 - C (δ ^ 2)).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le
      ((totalDegree_pow _ _).trans (by nlinarith [graphRow_degree A j]))
      (by simp only [totalDegree_C]; omega))
  change (quadraticCut - C r).totalDegree ≤ 2 at h1
  apply (totalDegree_finsetProd _ _).trans
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
    graphAtoms, Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.add_zero] at h0 h1 ⊢
  have hr0 := hrow 0
  have hr1 := hrow 1
  omega

end DiscreteEntropy.ProjectionBoundary
