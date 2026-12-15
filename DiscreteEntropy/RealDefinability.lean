/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.PaperGeometry
import Mathlib.ModelTheory.Definability

/-! Genuine first-order definability in arbitrary expansions of the ordered
real field. Only the addition, multiplication and order symbols are required;
all parameters are real, and every formula uses only finitely many of them. -/
noncomputable section
open scoped Classical BigOperators
open Set FirstOrder FirstOrder.Language
namespace DiscreteEntropy.RealDefinability

/-- The named field operations have their actual real interpretations.
Every expansion of the ordered real field has this data. -/
class RealFieldExpansion (L : Language) [L.Structure ℝ] where
  addSymbol : L.Functions 2
  mulSymbol : L.Functions 2
  leSymbol : L.Relations 2
  add_realize : ∀ v : Fin 2 → ℝ, Structure.funMap addSymbol v = v 0 + v 1
  mul_realize : ∀ v : Fin 2 → ℝ, Structure.funMap mulSymbol v = v 0 * v 1
  le_realize : ∀ v : Fin 2 → ℝ, Structure.RelMap leSymbol v ↔ v 0 ≤ v 1

abbrev DSet (L : Language) [L.Structure ℝ] {α : Type*} (S : Set (α → ℝ)) :=
  (univ : Set ℝ).Definable L S
abbrev DFun (L : Language) [L.Structure ℝ] {α : Type*} (f : (α → ℝ) → ℝ) :=
  (univ : Set ℝ).DefinableFun L f
abbrev DMap (L : Language) [L.Structure ℝ] {α β : Type*}
    (F : (α → ℝ) → (β → ℝ)) := (univ : Set ℝ).DefinableMap L F

variable {L : Language} [L.Structure ℝ]
variable {α β : Type*}

theorem var (i : α) : DFun L (fun x : α → ℝ => x i) := DefinableFun.proj L

theorem const (c : ℝ) : DFun L (fun _ : α → ℝ => c) :=
  L.definableFun_const α (mem_univ c)

theorem pair {f g : (α → ℝ) → ℝ} (hf : DFun L f) (hg : DFun L g) :
    DMap L (fun x => ![f x, g x]) := by
  intro i
  fin_cases i
  · exact hf
  · exact hg

variable [RealFieldExpansion L]

theorem add {f g : (α → ℝ) → ℝ} (hf : DFun L f) (hg : DFun L g) :
    DFun L (fun x => f x + g x) := by
  have h : DFun L (fun v : Fin 2 → ℝ => v 0+v 1) := by
    have he : Structure.funMap (RealFieldExpansion.addSymbol (L := L)) =
        (fun v : Fin 2 → ℝ => v 0+v 1) := funext RealFieldExpansion.add_realize
    rw [← he]
    exact (DefinableFun.fun_symbol (M := ℝ) (RealFieldExpansion.addSymbol (L := L))).of_empty
  exact DefinableFun.comp (pair hf hg) h

theorem mul {f g : (α → ℝ) → ℝ} (hf : DFun L f) (hg : DFun L g) :
    DFun L (fun x => f x * g x) := by
  have h : DFun L (fun v : Fin 2 → ℝ => v 0*v 1) := by
    have he : Structure.funMap (RealFieldExpansion.mulSymbol (L := L)) =
        (fun v : Fin 2 → ℝ => v 0*v 1) := funext RealFieldExpansion.mul_realize
    rw [← he]
    exact (DefinableFun.fun_symbol (M := ℝ) (RealFieldExpansion.mulSymbol (L := L))).of_empty
  exact DefinableFun.comp (pair hf hg) h

theorem le {f g : (α → ℝ) → ℝ} (hf : DFun L f) (hg : DFun L g) :
    DSet L {x | f x ≤ g x} := by
  have h : (∅ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 0 ≤ v 1} := by
    rw [empty_definable_iff]
    refine ⟨(RealFieldExpansion.leSymbol (L := L)).formula Term.var, ?_⟩
    ext v
    simp [Formula.realize_rel, RealFieldExpansion.le_realize]
  exact (h.mono (empty_subset univ)).preimage_map (pair hf hg)

theorem lt {f g : (α → ℝ) → ℝ} (hf : DFun L f) (hg : DFun L g) :
    DSet L {x | f x < g x} := by
  simpa only [compl_setOf, not_le] using (le hg hf).compl

theorem sum {κ : Type*} (s : Finset κ) {f : κ → (α → ℝ) → ℝ}
    (hf : ∀ i ∈ s, DFun L (f i)) : DFun L (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (L := L) (α := α) 0)
  | @insert i s hi ih =>
    simpa [Finset.sum_insert, hi] using
      add (hf i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem linear {n : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] ℝ) : DFun L A := by
  have he (x : Fin n → ℝ) : A x = ∑ i, A (Pi.single i 1) * x i := by
    have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
      ext i
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    simp [mul_comm]
  have h := sum (L := L) Finset.univ
    (fun i _ => mul (const (A (Pi.single i 1))) (var i))
  simpa only [← he] using h

theorem linearMap {n m : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) : DMap L A :=
  fun i => linear ((LinearMap.proj i).comp A)

omit [RealFieldExpansion L] in
theorem image {α β : Type*} [Finite α] [Finite β]
    {F : (α → ℝ) → (β → ℝ)} (hF : DMap L F)
    {S : Set (α → ℝ)} (hS : DSet L S) : DSet L (F '' S) := by
  have hg : DSet L {w : β ⊕ α → ℝ | ∀ i, F (w ∘ Sum.inr) i = w (Sum.inl i)} := by
    rw [setOf_forall]
    apply definable_iInter_of_finite
    intro i
    exact (DefinableFun.comp (fun j => var (Sum.inr j)) (hF i)).setOf_eq (var (Sum.inl i))
  have h := ((hS.preimage_comp Sum.inr).inter hg).exists_of_finite
  convert h using 1
  ext x
  simp only [mem_image, mem_setOf_eq, mem_inter_iff, mem_preimage,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  simp only [funext_iff]

theorem image_linear {n m : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    {S : Set (Fin n → ℝ)} (hS : DSet L S) : DSet L (A '' S) :=
  image (linearMap A) hS

theorem cube {n : ℕ} (a : Fin n → ℝ) (r : ℝ) : DSet L (PaperGeometry.cube a r) := by
  have h : DSet L (⋂ i : Fin n, {x : Fin n → ℝ | a i-r ≤ x i ∧ x i ≤ a i+r}) :=
    definable_iInter_of_finite (fun i => (le (const _) (var i)).inter (le (var i) (const _)))
  convert h using 1
  ext x
  simp only [PaperGeometry.cube, mem_Icc, Pi.le_def, mem_iInter, mem_setOf_eq]
  exact forall_and.symm

end DiscreteEntropy.RealDefinability
