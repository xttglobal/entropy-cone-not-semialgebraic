/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSUniversalStabilityLower

/-! Direct entropy notation and sign conventions used by the standalone paper.
These definitions expose the actual marginal entropies instead of assuming
that the manuscript's scores agree with the coordinate functionals. -/
noncomputable section
set_option autoImplicit false
namespace DiscreteEntropy.RSPaperStatements
open Foundations.Entropy Foundations.Entropy.FiniteLaw

variable {α : Variable → Type}

def H (p : FiniteLaw ((i : Variable) → α i)) (s : Coordinate) : ℝ :=
  entropyProfile p s

theorem H_eq (p : FiniteLaw ((i : Variable) → α i)) (s : Coordinate) :
    H p s=entropy (marginal p s) := rfl

def delta (p : FiniteLaw ((i : Variable) → α i)) : ℝ :=
  (H p {0}+H p {1}-H p {0,1})-
  (H p {0,2}+H p {1,2}-H p {2}-H p {0,1,2})-
  (H p {0,3}+H p {1,3}-H p {3}-H p {0,1,3})-
  (H p {2}+H p {3}-H p {2,3})

def error (p : FiniteLaw ((i : Variable) → α i)) : ℝ :=
  (H p {1,2}+H p {0,1}-H p {1}-H p {0,1,2})+
  (H p {0,2}+H p {0,1}-H p {0}-H p {0,1,2})+
  (H p {1,3}+H p {0,1}-H p {1}-H p {0,1,3})+
  (H p {0,3}+H p {0,1}-H p {0}-H p {0,1,3})

theorem scores (p : FiniteLaw ((i : Variable) → α i)) :
    delta p=deficit (encode15 (entropyProfile p)) ∧
    error p=penaltyA (encode15 (entropyProfile p))+penaltyB (encode15 (entropyProfile p)) := by
  have hzero := entropyProfile_empty p
  constructor <;>
    simp only [delta,error,deficit,penaltyA,penaltyB,mutualInformation,
      conditionalMutualInformation,_root_.add_apply,_root_.sub_apply,
      entropyCoordinate_apply,decode15_encode15 hzero] <;>
    simp +decide [H]
  simp only [show ({2,1} : Coordinate)={1,2} by decide,
    show ({2,0} : Coordinate)={0,2} by decide,
    show ({1,0} : Coordinate)={0,1} by decide,
    show ({3,1} : Coordinate)={1,3} by decide,
    show ({3,0} : Coordinate)={0,3} by decide,
    show ({2,0,1} : Coordinate)={0,1,2} by decide,
    show ({3,0,1} : Coordinate)={0,1,3} by decide]
  ring

theorem manuscript_main (K : ℝ) (hK : 0≤K) :
    ∃ p : FiniteLaw NatTuple, K*error p<delta p := by
  have hn := RSUniversalStabilityLower.universal_lower K hK
  change ¬∀ p : FiniteLaw NatTuple,
    0≤penaltyFunctional K K (encode15 (entropyProfile p)) at hn
  push Not at hn
  obtain ⟨p,hp⟩ := hn
  refine ⟨p,?_⟩
  rw [penaltyFunctional_apply] at hp
  rw [(scores p).1,(scores p).2]
  nlinarith

def gmmIngleton (p : FiniteLaw ((i : Variable) → α i)) : ℝ := -delta p

theorem gmm_problem18 (K : ℝ) (hK : 0≤K) :
    ∃ p : FiniteLaw NatTuple, gmmIngleton p+K*error p<0 := by
  obtain ⟨p,hp⟩ := manuscript_main K hK
  exact ⟨p,by dsimp [gmmIngleton]; linarith⟩

theorem mask_entropy (Z : Type) [Fintype Z] :
    RSPalette.padEntropy Z=(Fintype.card Z : ℝ)*Real.log 2 := by
  simp [RSPalette.padEntropy,RSPalette.Mask,RSPalette.Bit,
    Nat.cast_pow,Real.log_pow]

end DiscreteEntropy.RSPaperStatements
