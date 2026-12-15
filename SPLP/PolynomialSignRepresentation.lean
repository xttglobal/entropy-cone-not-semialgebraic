/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialSignDomain
import Mathlib.Data.Sign.Basic

namespace SPLP.RealElimination
open Set MvPolynomial
open scoped Classical

/-- A finite sign presentation, with arbitrary real polynomial coefficients
and an arbitrary predicate on the finite sign vector. -/
def HasSignRepresentation {ι : Type*} (S : Set (ι → ℝ)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (p : κ → MvPolynomial ι ℝ)
    (Φ : (κ → SignType) → Prop),
    ∀ x, x ∈ S ↔ Φ (fun i => SignType.sign (eval x (p i)))

namespace HasSignRepresentation
variable {ι : Type*} {S T : Set (ι → ℝ)}

theorem zero (p : MvPolynomial ι ℝ) :
    HasSignRepresentation {x | eval x p = 0} := by
  refine ⟨Unit, inferInstance, fun _ => p, fun s => s () = 0, ?_⟩
  intro x
  exact (sign_eq_zero_iff (a := eval x p)).symm

theorem positive (p : MvPolynomial ι ℝ) :
    HasSignRepresentation {x | 0 < eval x p} := by
  refine ⟨Unit, inferInstance, fun _ => p, fun s => s () = 1, ?_⟩
  intro x
  exact (sign_eq_one_iff (a := eval x p)).symm

theorem union (hS : HasSignRepresentation S) (hT : HasSignRepresentation T) :
    HasSignRepresentation (S ∪ T) := by
  obtain ⟨κ, hκ, p, Φ, hp⟩ := hS
  obtain ⟨κ', hκ', q, Ψ, hq⟩ := hT
  letI := hκ
  letI := hκ'
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim p q,
    fun s => Φ (fun i => s (.inl i)) ∨ Ψ (fun j => s (.inr j)), ?_⟩
  intro x
  exact (hp x).or (hq x)

theorem inter (hS : HasSignRepresentation S) (hT : HasSignRepresentation T) :
    HasSignRepresentation (S ∩ T) := by
  obtain ⟨κ, hκ, p, Φ, hp⟩ := hS
  obtain ⟨κ', hκ', q, Ψ, hq⟩ := hT
  letI := hκ
  letI := hκ'
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim p q,
    fun s => Φ (fun i => s (.inl i)) ∧ Ψ (fun j => s (.inr j)), ?_⟩
  intro x
  exact (hp x).and (hq x)

theorem compl (hS : HasSignRepresentation S) : HasSignRepresentation Sᶜ := by
  obtain ⟨κ, hκ, p, Φ, hp⟩ := hS
  exact ⟨κ, hκ, p, fun s => ¬Φ s, fun x => not_congr (hp x)⟩

end HasSignRepresentation
end SPLP.RealElimination
