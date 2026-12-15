/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSPaperStatements
import DiscreteEntropy.GMMConeUpper

/-! The main theorem with a strictly positive error: for every `K ≥ 0` there is a
finite law with `0 < error p` and `K * error p < delta p`. A law with zero error
has nonpositive Ingleton deficit, so the error of the law in `manuscript_main` is
positive. -/
noncomputable section
set_option autoImplicit false
namespace DiscreteEntropy.RSPaperStatements
open Foundations.Entropy Foundations.Entropy.FiniteLaw

theorem manuscript_main_pos (K : ℝ) (hK : 0 ≤ K) :
    ∃ p : FiniteLaw NatTuple, 0 < error p ∧ K*error p < delta p := by
  obtain ⟨p,hp⟩ := manuscript_main K hK
  refine ⟨p,?_,hp⟩
  have hmem : encode15 (entropyProfile p) ∈ AlmostEntropicCone :=
    subset_closure ⟨entropyProfile p,entropyProfile_mem_entropic p,rfl⟩
  have hA := penaltyA_nonneg hmem
  have hB := penaltyB_nonneg hmem
  obtain ⟨hd,he⟩ := scores p
  have h0 : 0 ≤ error p := by rw [he]; linarith
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : GMMCone.error (encode15 (entropyProfile p)) = 0 := by
      simp only [GMMCone.error, ContinuousLinearMap.add_apply]
      linarith
    have hn := GMMCone.deficit_nonpos_of_error_zero hmem hz
    rw [← h, mul_zero, hd] at hp
    linarith

end DiscreteEntropy.RSPaperStatements
