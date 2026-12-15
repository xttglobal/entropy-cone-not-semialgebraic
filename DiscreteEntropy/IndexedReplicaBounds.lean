/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.IndexedDeficit

/-! Robust conditional-decoder identities on the literal almost-entropic
cone. The information carried by the next copy remains an explicit term;
this module does not assert a uniform higher-order decoding rate. -/
noncomputable section
open scoped Classical
namespace DiscreteEntropy.Indexed
variable {ι : Type*}

/-- The residual identity keeps all recovery and conditional-independence
corrections, so it is valid before taking a face limit. -/
theorem conditional_decoder_residual_identity (x : Profile ι)
    (a b c d q : Coordinate ι) :
    x (b ∪ (c ∪ d ∪ q)) - x (c ∪ d ∪ q) =
      conditionalMutualInfo x a b (c ∪ q) +
      conditionalMutualInfo x a b (d ∪ q) +
      conditionalMutualInfo x b d q - conditionalMutualInfo x a b q -
      conditionalMutualInfo x b d (c ∪ q) -
      conditionalMutualInfo x c d (a ∪ q) +
      (x (b ∪ (a ∪ c ∪ d ∪ q)) - x (a ∪ c ∪ d ∪ q)) +
      conditionalMutualInfo x c d (a ∪ b ∪ q) := by
  simp only [conditionalMutualInfo,
    Finset.union_left_comm, Finset.union_comm]
  ring

/-- Conditioning can increase I(A:B|C) only by the displayed Markov defect. -/
theorem conditionalMutualInfo_conditioning_le_add_defect {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c q : Coordinate ι) :
    conditionalMutualInfo x a b (c ∪ q) ≤
      conditionalMutualInfo x a b c + conditionalMutualInfo x a q (b ∪ c) := by
  have hn := almostEntropic_conditionalMutualInfo_nonneg hx a q c
  simp only [conditionalMutualInfo,
    Finset.union_left_comm, Finset.union_comm] at *
  linarith

/-- A robust one-step residual bound. All errors are explicit, and every
inequality is applied to a genuine almost-entropic joint profile. -/
theorem conditional_decoder_residual_le_with_errors {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d q : Coordinate ι) :
    x (b ∪ (c ∪ d ∪ q)) - x (c ∪ d ∪ q) ≤
      conditionalMutualInfo x a b c + conditionalMutualInfo x a b d +
      conditionalMutualInfo x b d q +
      conditionalMutualInfo x a q (b ∪ c) +
      conditionalMutualInfo x a q (b ∪ d) +
      (x (b ∪ (a ∪ c ∪ d)) - x (a ∪ c ∪ d)) +
      (x (d ∪ (a ∪ b)) - x (a ∪ b)) := by
  have hid := conditional_decoder_residual_identity x a b c d q
  have hp := conditionalMutualInfo_conditioning_le_add_defect hx a b c q
  have hr := conditionalMutualInfo_conditioning_le_add_defect hx a b d q
  have hn1 := almostEntropic_conditionalMutualInfo_nonneg hx a b q
  have hn2 := almostEntropic_conditionalMutualInfo_nonneg hx b d (c ∪ q)
  have hn3 := almostEntropic_conditionalMutualInfo_nonneg hx c d (a ∪ q)
  have he1 := conditionalEntropy_conditioning_union_le hx b q (a ∪ c ∪ d)
  have he2 := conditionalMutualInfo_le_conditionalEntropy hx d c (a ∪ b ∪ q)
  rw [conditionalMutualInfo_comm x d c] at he2
  have he3 := conditionalEntropy_conditioning_union_le hx d q (a ∪ b)
  simp only [Finset.union_left_comm, Finset.union_comm] at *
  linarith

/-- On the recovery face, a genuine copy with the two indicated Markov
relations has residual at most p+r plus its remaining information gain. -/
theorem conditional_decoder_residual_le_of_recovery {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d q : Coordinate ι)
    (hB : x (b ∪ (a ∪ c ∪ d)) - x (a ∪ c ∪ d) = 0)
    (hD : x (d ∪ (a ∪ b)) - x (a ∪ b) = 0)
    (hQC : conditionalMutualInfo x a q (b ∪ c) = 0)
    (hQD : conditionalMutualInfo x a q (b ∪ d) = 0) :
    x (b ∪ (c ∪ d ∪ q)) - x (c ∪ d ∪ q) ≤
      conditionalMutualInfo x a b c + conditionalMutualInfo x a b d +
      conditionalMutualInfo x b d q := by
  simpa only [hB, hD, hQC, hQD, add_zero] using
    conditional_decoder_residual_le_with_errors hx a b c d q

end DiscreteEntropy.Indexed
