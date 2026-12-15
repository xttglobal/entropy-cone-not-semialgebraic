/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.PolynomialSpecializationSyntax

namespace Entropy

/-- A finite atom family and an executable Boolean predicate on its signs. -/
structure PolynomialAtomPresentation (σ : Type) where
  count : ℕ
  atoms : Fin count → IntegerPolynomialSyntax σ
  accept : (Fin count → SignType) → Bool

namespace PolynomialAtomPresentation
variable {σ : Type}

noncomputable def realize (p : PolynomialAtomPresentation σ) (x : σ → ℝ) : Bool :=
  p.accept (fun i => SignType.sign ((p.atoms i).eval x))

def truth (b : Bool) : PolynomialAtomPresentation σ :=
  ⟨0, (fun i => Fin.elim0 i), fun _ => b⟩

def atom (p : IntegerPolynomialSyntax σ) (f : SignType → Bool) : PolynomialAtomPresentation σ :=
  ⟨1, fun _ => p, fun s => f (s 0)⟩

def negate (p : PolynomialAtomPresentation σ) : PolynomialAtomPresentation σ :=
  ⟨p.count, p.atoms, fun s => !(p.accept s)⟩

def combine (op : Bool → Bool → Bool) (p q : PolynomialAtomPresentation σ) :
    PolynomialAtomPresentation σ :=
  ⟨p.count + q.count, Fin.addCases p.atoms q.atoms,
    fun s => op (p.accept (fun i => s (i.castAdd q.count)))
      (q.accept (fun i => s (i.natAdd p.count)))⟩

theorem truth_correct (b : Bool) (x : σ → ℝ) : realize (truth b) x = b := rfl

theorem atom_correct (p : IntegerPolynomialSyntax σ) (f : SignType → Bool) (x : σ → ℝ) :
    realize (atom p f) x = f (SignType.sign (p.eval x)) := rfl

theorem negate_correct (p : PolynomialAtomPresentation σ) (x : σ → ℝ) :
    realize (negate p) x = !(realize p x) := rfl

theorem combine_correct (op : Bool → Bool → Bool) (p q : PolynomialAtomPresentation σ)
    (x : σ → ℝ) : realize (combine op p q) x = op (realize p x) (realize q x) := by
  simp only [combine, realize, Fin.addCases_left, Fin.addCases_right]

end PolynomialAtomPresentation

namespace PolynomialBooleanSyntax
variable {σ : Type}

def presentation : PolynomialBooleanSyntax σ → PolynomialAtomPresentation σ
  | .truth b => .truth b
  | .zero p => .atom p (fun s => decide (s = 0))
  | .positive p => .atom p (fun s => decide (s = 1))
  | .and p q => .combine Bool.and (presentation p) (presentation q)
  | .or p q => .combine Bool.or (presentation p) (presentation q)
  | .not p => .negate (presentation p)

theorem presentation_correct (p : PolynomialBooleanSyntax σ) (x : σ → ℝ) :
    (presentation p).realize x = p.eval x := by
  induction p with
  | truth b => rfl
  | zero p => simp [presentation, PolynomialAtomPresentation.atom_correct, eval, sign_eq_zero_iff]
  | positive p => simp [presentation, PolynomialAtomPresentation.atom_correct, eval, sign_eq_one_iff]
  | and p q hp hq => simp only [presentation, PolynomialAtomPresentation.combine_correct, eval, hp, hq]
  | or p q hp hq => simp only [presentation, PolynomialAtomPresentation.combine_correct, eval, hp, hq]
  | not p hp => simp only [presentation, PolynomialAtomPresentation.negate_correct, eval, hp]

/-- Eliminate one existential real variable from arbitrary integer-polynomial
Boolean syntax, leaving integer-polynomial Boolean syntax in the parameters. -/
def eliminateExists (p : PolynomialBooleanSyntax (Option σ)) : PolynomialBooleanSyntax σ :=
  PolynomialProgram.eliminateSigns
    (fun i => ((presentation p).atoms i).specialize) (presentation p).accept

theorem eliminateExists_correct (p : PolynomialBooleanSyntax (Option σ)) (x : σ → ℝ) :
    (eliminateExists p).eval x = true ↔ ∃ y : ℝ, p.eval (fun i => Option.elim i y x) = true := by
  rw [eliminateExists, PolynomialProgram.eliminateSigns_correct]
  simp only [IntegerPolynomialSyntax.specialize_correct]
  change (∃ y : ℝ, (presentation p).realize (fun i => Option.elim i y x) = true) ↔ _
  simp only [presentation_correct]

theorem not_true_correct (p : PolynomialBooleanSyntax σ) (x : σ → ℝ) :
    (PolynomialBooleanSyntax.not p).eval x = true ↔ ¬p.eval x = true := by
  cases h : p.eval x <;> simp [eval, h]

def eliminateForall (p : PolynomialBooleanSyntax (Option σ)) : PolynomialBooleanSyntax σ :=
  .not (eliminateExists (.not p))

theorem eliminateForall_correct (p : PolynomialBooleanSyntax (Option σ)) (x : σ → ℝ) :
    (eliminateForall p).eval x = true ↔ ∀ y : ℝ, p.eval (fun i => Option.elim i y x) = true := by
  simp only [eliminateForall, not_true_correct, eliminateExists_correct, not_exists, not_not]

end PolynomialBooleanSyntax
end Entropy
