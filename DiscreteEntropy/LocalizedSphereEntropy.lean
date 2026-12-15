/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.LocalizedSphereIncidence
import Foundations.Entropy.FiniteInequalities

/-! Exact palette scores and endpoint bounds for localized sphere colors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.LocalizedSphere
open Foundations.Entropy Foundations.Entropy.FiniteLaw RSPalette RSUniform GMMCone

variable {d m b : ℕ} (R : Finset (Fin d → ℕ))
  (hR : R ⊆ Behrend.box d m) [NeZero b] [Nonempty {r // r ∈ R}]

theorem edge_entropy : entropy (flat (Edge R b)) =
    (d : ℝ)*Real.log (b : ℝ)+Real.log (R.card : ℝ) := by
  rw [flat_prod,entropy_prod,flat_entropy,flat_entropy]
  simp [Color,Real.log_pow]

theorem color_entropy : entropy (map (Prod.fst : Edge R b → Color d b) (flat (Edge R b))) =
    (d : ℝ)*Real.log (b : ℝ) := by
  rw [flat_prod]
  change entropy (fst (prod (flat (Color d b)) (flat {r // r ∈ R}))) = _
  rw [fst_prod,flat_entropy]
  simp [Color,Real.log_pow]

theorem endpoint_entropy (f : Edge R b → Endpoint d m b) :
    entropy (map f (flat (Edge R b))) ≤ (d : ℝ)*Real.log ((m+b : ℕ) : ℝ) := by
  have hh := entropy_le_log_card (map f (flat (Edge R b))) Finset.univ (Finset.subset_univ _)
  simpa [Endpoint,Fintype.card_fun,Real.log_pow] using hh

theorem scores (hf : ThreeAPFree (R : Set (Fin d → ℕ))) :
    let p := RSPalette.law (incidence R hR hf) (flat (Edge R b))
    let h := encode15 (entropyProfile p)
    (∀ i, Stability.errorAt i h =
      (if i.val<2 then entropy (map (x R hR) (flat (Edge R b)))
       else entropy (map (y R hR) (flat (Edge R b))))-Real.log (R.card : ℝ)) ∧
    deficit h = 2*(d : ℝ)*Real.log (b : ℝ)+3*Real.log (R.card : ℝ)-
      2*entropy (map (x R hR) (flat (Edge R b)))-
      2*entropy (map (y R hR) (flat (Edge R b))) ∧
    principal h = (b : ℝ)^d*Real.log 2-(d : ℝ)*Real.log (b : ℝ) := by
  dsimp only
  let I := incidence (b := b) R hR hf
  let p := RSPalette.law I (flat (Edge R b))
  have he := profile_eq_expected I (flat (Edge R b))
  generalize entropyProfile (RSPalette.law I (flat (Edge R b))) {2}=a at he
  generalize entropyProfile (RSPalette.law I (flat (Edge R b))) {3}=c at he
  have hzero := entropyProfile_empty p
  have hz : entropy (map I.z (flat (Edge R b)))=(d : ℝ)*Real.log (b : ℝ) := color_entropy R
  have hm := edge_entropy (b := b) R
  have hp : padEntropy (Color d b)=(b : ℝ)^d*Real.log 2 := by
    simp [padEntropy,Mask,Bit,Color,Real.log_pow]
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;>
      change conditionalMutualInformation _ _ _ (encode15 (entropyProfile p)) = _
    all_goals
      simp only [conditionalMutualInformation,_root_.add_apply,_root_.sub_apply,
        entropyCoordinate_apply,decode15_encode15 hzero]
      dsimp only [p]
      simp only [he]
      simp +decide [expected,hm,I,incidence,color_entropy]
      ring
  · have hd := (functionals I (flat (Edge R b))).1
    rw [hz,hm] at hd
    convert hd using 1
    dsimp [I,incidence]
    ring
  · change mutualInformation {0} {1} (encode15 (entropyProfile p)) = _
    simp only [mutualInformation,_root_.add_apply,_root_.sub_apply,
      entropyCoordinate_apply,decode15_encode15 hzero]
    dsimp only [p]
    simp only [he]
    simp +decide [expected,hz,hp]

theorem error_upper (hf : ThreeAPFree (R : Set (Fin d → ℕ))) (i : Fin 4) :
    Stability.errorAt i (encode15 (entropyProfile
      (RSPalette.law (incidence R hR hf) (flat (Edge R b))))) ≤
      (d : ℝ)*Real.log ((m+b : ℕ) : ℝ)-Real.log (R.card : ℝ) := by
  rw [(scores (b := b) R hR hf).1 i]
  split <;> exact sub_le_sub_right (endpoint_entropy R _) _

theorem deficit_lower (hf : ThreeAPFree (R : Set (Fin d → ℕ))) :
    2*(d : ℝ)*Real.log (b : ℝ)+3*Real.log (R.card : ℝ)-
      4*(d : ℝ)*Real.log ((m+b : ℕ) : ℝ) ≤
    deficit (encode15 (entropyProfile
      (RSPalette.law (incidence R hR hf) (flat (Edge R b))))) := by
  rw [(scores (b := b) R hR hf).2.1]
  have hx := endpoint_entropy R (x R hR : Edge R b → Endpoint d m b)
  have hy := endpoint_entropy R (y R hR : Edge R b → Endpoint d m b)
  linarith only [hx,hy]

end DiscreteEntropy.LocalizedSphere
