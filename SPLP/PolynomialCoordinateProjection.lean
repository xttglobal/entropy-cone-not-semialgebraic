/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SPLP.PolynomialSignRepresentation
import SPLP.RationalSignFeasibility
import Mathlib.Data.Fin.Tuple.Basic

namespace SPLP.RealElimination
noncomputable section
open Set Polynomial
open scoped Classical

/-- Substitute the parameters as constants and the last coordinate as X. -/
def specializeLast {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ)
    (x : Fin n → ℝ) : ℝ[X] :=
  MvPolynomial.eval₂ Polynomial.C
    (Fin.snoc (fun i => Polynomial.C (x i)) Polynomial.X) p

theorem specializeLast_eval {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℝ)
    (x : Fin n → ℝ) (y : ℝ) :
    (specializeLast p x).eval y = MvPolynomial.eval (Fin.snoc x y) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [specializeLast]
  | add p q hp hq => simpa only [specializeLast, MvPolynomial.eval₂_add,
      Polynomial.eval_add, MvPolynomial.eval_add] using congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    have hi : Polynomial.eval y (Fin.snoc (α := fun _ : Fin (n+1) => ℝ[X])
        (fun j => Polynomial.C (x j)) Polynomial.X i) =
        Fin.snoc (α := fun _ : Fin (n+1) => ℝ) x y i := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp
    simpa only [specializeLast, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      Polynomial.eval_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      congrArg₂ (· * ·) hp hi

theorem rational_specializeLast {n : ℕ} (C : PolynomialSignDomain (Fin n))
    (p : MvPolynomial (Fin (n+1)) ℝ) :
    RationalPolynomial C (fun x => specializeLast p x) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [specializeLast, MvPolynomial.eval₂_C] using
      RationalPolynomial.const C (Polynomial.C r)
  | add p q hp hq => simpa only [specializeLast, MvPolynomial.eval₂_add] using hp.add hq
  | mul_X p i hp =>
    have hi : RationalPolynomial C
        (fun x => Fin.snoc (α := fun _ : Fin (n+1) => ℝ[X])
          (fun j => Polynomial.C (x j)) Polynomial.X i) := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using RationalPolynomial.const C Polynomial.X
      · simpa only [Fin.snoc_castSucc, MvPolynomial.eval_X] using
          RationalPolynomial.C_poly (PiecewiseRational.polynomial C (MvPolynomial.X j))
    simpa only [specializeLast, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.mul hi

/-- Projection of an actual finite polynomial sign presentation. The target
domain requires only polynomial atoms and finite Boolean closure. -/
theorem signRepresentation_project {n : ℕ} (C : PolynomialSignDomain (Fin n))
    {S : Set (Fin (n+1) → ℝ)} (hS : HasSignRepresentation S) :
    C.holds ((fun z i => z (Fin.castSucc i)) '' S) := by
  obtain ⟨κ, hκ, p, Φ, hp⟩ := hS
  letI := hκ
  have h := rational_sign_feasibility (fun i => specializeLast (p i))
    (fun i => rational_specializeLast C (p i)) Φ
  have he : ((fun z i => z (Fin.castSucc i)) '' S) =
      {x | ∃ y : ℝ, Φ (fun i => SignType.sign ((specializeLast (p i) x).eval y))} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z (Fin.last n), ?_⟩
      simpa only [specializeLast_eval, ← Fin.init_def, Fin.snoc_init_self] using (hp z).mp hz
    · rintro ⟨y, hy⟩
      refine ⟨Fin.snoc x y, (hp _).mpr ?_, ?_⟩
      · simpa only [specializeLast_eval] using hy
      · exact funext (fun i => Fin.snoc_castSucc _ _ i)
  exact he.symm ▸ h

end
end SPLP.RealElimination
