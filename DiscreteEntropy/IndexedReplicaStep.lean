/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.IndexedCopyMarkov
import DiscreteEntropy.IndexedReplicaBounds

/-! An actual one-replica entropy bound and its two-sample telescope.
The final extension is supplied by the proved AE conditional-copy theorem.
No arbitrary-depth exchangeability or private tightening is assumed. -/
noncomputable section
open scoped Classical
namespace DiscreteEntropy.Indexed
variable {ι : Type*}
local instance : DecidableEq (Option ι) := Classical.decEq _

/-- Entropy chain rule for adding an observed coordinate set. -/
theorem conditionalMutualInfo_chain_union (x : Profile ι)
    (a b c u : Coordinate ι) :
    conditionalMutualInfo x a (b ∪ c) u =
      conditionalMutualInfo x a b u + conditionalMutualInfo x a c (b ∪ u) := by
  simp only [conditionalMutualInfo, Finset.union_left_comm, Finset.union_comm]
  ring

/-- Enlarging the observed second argument increases its mutual information. -/
theorem conditionalMutualInfo_mono_right {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a s : Coordinate ι)
    {t u : Coordinate ι} (htu : t ⊆ u) :
    conditionalMutualInfo x a t s ≤ conditionalMutualInfo x a u s := by
  have hc := conditionalMutualInfo_chain_union x a t u s
  rw [Finset.union_eq_right.mpr htu] at hc
  have hn := almostEntropic_conditionalMutualInfo_nonneg hx a u (t ∪ s)
  linarith

/-- Conditioning on a subset of the observed second argument decreases CMI. -/
theorem conditionalMutualInfo_conditioning_subset_le {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a u s : Coordinate ι)
    {w : Coordinate ι} (hwu : w ⊆ u) :
    conditionalMutualInfo x a u (s ∪ w) ≤ conditionalMutualInfo x a u s := by
  have hc := conditionalMutualInfo_chain_union x a w u s
  rw [Finset.union_eq_right.mpr hwu, Finset.union_comm w s] at hc
  have hn := almostEntropic_conditionalMutualInfo_nonneg hx a w s
  linarith

/-- A whole-source Markov relation controls every smaller observation even
when conditioning on additional source coordinates. -/
theorem conditionalMutualInfo_observation_conditioning_subset_le {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a u s : Coordinate ι)
    {t w : Coordinate ι} (htu : t ⊆ u) (hwu : w ⊆ u) :
    conditionalMutualInfo x a t (s ∪ w) ≤ conditionalMutualInfo x a u s :=
  (conditionalMutualInfo_mono_right hx a (s ∪ w) htu).trans
    (conditionalMutualInfo_conditioning_subset_le hx a u s hwu)

/-- Retaining the negative conditional-information correction sharpens the
residual information term from I(B:D|Q) to I(C:D|Q). -/
theorem conditional_decoder_residual_le_output_information_with_errors {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d q : Coordinate ι) :
    x (b ∪ (c ∪ d ∪ q)) - x (c ∪ d ∪ q) ≤
      conditionalMutualInfo x a b c + conditionalMutualInfo x a b d +
      conditionalMutualInfo x c d q +
      conditionalMutualInfo x a q (b ∪ c) +
      conditionalMutualInfo x a q (b ∪ d) +
      (x (b ∪ (a ∪ c ∪ d)) - x (a ∪ c ∪ d)) +
      (x (d ∪ (a ∪ b)) - x (a ∪ b)) := by
  have hid := conditional_decoder_residual_identity x a b c d q
  have hswap : conditionalMutualInfo x b d q - conditionalMutualInfo x b d (c ∪ q) =
      conditionalMutualInfo x c d q - conditionalMutualInfo x c d (b ∪ q) := by
    simp only [conditionalMutualInfo, Finset.union_left_comm, Finset.union_comm]
    ring
  have hp := conditionalMutualInfo_conditioning_le_add_defect hx a b c q
  have hr := conditionalMutualInfo_conditioning_le_add_defect hx a b d q
  have hn1 := almostEntropic_conditionalMutualInfo_nonneg hx a b q
  have hn2 := almostEntropic_conditionalMutualInfo_nonneg hx c d (b ∪ q)
  have hn3 := almostEntropic_conditionalMutualInfo_nonneg hx c d (a ∪ q)
  have he1 := conditionalEntropy_conditioning_union_le hx b q (a ∪ c ∪ d)
  have he2 := conditionalMutualInfo_le_conditionalEntropy hx d c (a ∪ b ∪ q)
  rw [conditionalMutualInfo_comm x d c] at he2
  have he3 := conditionalEntropy_conditioning_union_le hx d q (a ∪ b)
  simp only [Finset.union_left_comm, Finset.union_comm] at *
  linarith

/-- The zero-error specialization is a genuine Shannon consequence. -/
theorem conditional_decoder_residual_le_output_information {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d q : Coordinate ι)
    (hB : x (b ∪ (a ∪ c ∪ d)) - x (a ∪ c ∪ d) = 0)
    (hD : x (d ∪ (a ∪ b)) - x (a ∪ b) = 0)
    (hQC : conditionalMutualInfo x a q (b ∪ c) = 0)
    (hQD : conditionalMutualInfo x a q (b ∪ d) = 0) :
    x (b ∪ (c ∪ d ∪ q)) - x (c ∪ d ∪ q) ≤
      conditionalMutualInfo x a b c + conditionalMutualInfo x a b d +
      conditionalMutualInfo x c d q := by
  simpa only [hB, hD, hQC, hQD, add_zero] using
    conditional_decoder_residual_le_output_information_with_errors hx a b c d q

/-- Two equally informative sample marginals have an exact information
budget. This needs only equality of the displayed entropy marginals,
not an arbitrary-depth exchangeability premise. -/
theorem two_sample_information_sum_le {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (c d q : Coordinate ι)
    (hsame : conditionalMutualInfo x c q ∅ = conditionalMutualInfo x c d ∅) :
    conditionalMutualInfo x c d ∅ + conditionalMutualInfo x c d q ≤ x c := by
  have hc := conditionalMutualInfo_chain_union x c q d ∅
  rw [Finset.union_empty, hsame] at hc
  have hi := conditionalMutualInfo_le_conditionalEntropy hx c (q ∪ d) ∅
  rw [Finset.union_empty, almostEntropic_empty hx] at hi
  linarith

/-- The k=1 residual bound follows by averaging the two information gains,
with residual monotonicity supplying the original-sample bound. -/
theorem one_sample_decoder_bound {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d q : Coordinate ι)
    (hB : x (b ∪ (a ∪ c ∪ d)) - x (a ∪ c ∪ d) = 0)
    (hD : x (d ∪ (a ∪ b)) - x (a ∪ b) = 0)
    (hQC : conditionalMutualInfo x a q (b ∪ c) = 0)
    (hQD : conditionalMutualInfo x a q (b ∪ d) = 0)
    (hsame : conditionalMutualInfo x c q ∅ = conditionalMutualInfo x c d ∅) :
    x (b ∪ (c ∪ d ∪ q)) - x (c ∪ d ∪ q) ≤
      conditionalMutualInfo x a b c + conditionalMutualInfo x a b d + x c / 2 := by
  have hi1 := conditional_decoder_residual_le_output_information hx a b c d q
    hB hD hQC hQD
  have hzero : ∀ t : Coordinate ι, conditionalMutualInfo x a ∅ t = 0 := by
    intro t
    simp only [conditionalMutualInfo, Finset.empty_union, Finset.union_empty]
    ring
  have hi0 := conditional_decoder_residual_le_output_information hx a b c d ∅
    hB hD (hzero _) (hzero _)
  have hm := conditionalEntropy_conditioning_union_le hx b q (c ∪ d)
  have hsum := two_sample_information_sum_le hx c d q hsame
  simp only [Finset.union_empty, Finset.union_left_comm, Finset.union_comm] at *
  linarith

/-- All conditional mutual informations commute with coordinate projection. -/
theorem conditionalMutualInfo_project {κ : Type*} (f : κ → ι)
    (x : Profile ι) (a b c : Coordinate κ) :
    conditionalMutualInfo (project f x) a b c =
      conditionalMutualInfo x (a.image f) (b.image f) (c.image f) := by
  simp only [conditionalMutualInfo, project, Finset.image_union]

/-- The copy relation retains every original conditional-information quantity. -/
theorem CopyProfileRelation.old_conditionalMutualInfo [Fintype ι]
    {v u : Coordinate ι} {x : Profile ι} {y : Profile (Option ι)}
    (h : CopyProfileRelation v u x y) (a b c : Coordinate ι) :
    conditionalMutualInfo y (a.image some) (b.image some) (c.image some) =
      conditionalMutualInfo x a b c := by
  rw [← conditionalMutualInfo_project, h.project]

/-- The copied marginal has exactly the original information with every
conditioning subtuple. -/
theorem CopyProfileRelation.copy_original_information_eq [Fintype ι]
    {v u s : Coordinate ι} {x : Profile ι} {y : Profile (Option ι)}
    (h : CopyProfileRelation v u x y) (hs : s ⊆ u) :
    conditionalMutualInfo y (s.image some) {none} ∅ =
      conditionalMutualInfo x s v ∅ := by
  have he := h.1 ∅
  simp only [Finset.image_empty] at he
  simp only [conditionalMutualInfo, Finset.union_empty, Finset.union_singleton]
  rw [h.1, h.copy_entropy, he, h.2.1 s hs]
  rw [Finset.union_comm v s]

/-- The whole-source copy Markov relation implies the local Markov relations
needed by the residual theorem, even after further source conditioning. -/
theorem CopyProfileRelation.local_markov_of_original_ci [Fintype ι]
    {v b c : Coordinate ι} {x : Profile ι} {y : Profile (Option ι)}
    (h : CopyProfileRelation v (b ∪ c) x y) (hy : y ∈ AlmostEntropic (Option ι))
    (hci : conditionalMutualInfo x c v b = 0) (a w : Coordinate ι) :
    conditionalMutualInfo y (a.image some) {none} ((b ∪ w).image some) = 0 := by
  have hm := h.conditional_independence_of_original_ci hci
  have hi := conditionalMutualInfo_observation_conditioning_subset_le hy {none}
    ((Finset.univ : Coordinate ι).image some) (b.image some)
    (Finset.image_subset_image (Finset.subset_univ a))
    (Finset.image_subset_image (Finset.subset_univ w))
  rw [hm] at hi
  have hn := almostEntropic_conditionalMutualInfo_nonneg hy {none} (a.image some)
    (b.image some ∪ w.image some)
  have hz : conditionalMutualInfo y {none} (a.image some)
      (b.image some ∪ w.image some) = 0 := by linarith
  rw [conditionalMutualInfo_comm]
  simpa only [Finset.image_union] using hz

/-- The actual one-copy relation proves the k=1 decoder estimate.
There is no free-standing assumed replica model in this statement. -/
theorem CopyProfileRelation.one_replica_residual_le [Fintype ι]
    {x : Profile ι} {y : Profile (Option ι)} (a b c d : Coordinate ι)
    (h : CopyProfileRelation d (b ∪ c) x y) (hy : y ∈ AlmostEntropic (Option ι))
    (hB : x (b ∪ (a ∪ c ∪ d)) - x (a ∪ c ∪ d) = 0)
    (hD : x (d ∪ (a ∪ b)) - x (a ∪ b) = 0)
    (hci : conditionalMutualInfo x c d b = 0) :
    y (b.image some ∪ (c.image some ∪ d.image some ∪ {none})) -
        y (c.image some ∪ d.image some ∪ {none}) ≤
      conditionalMutualInfo x a b c + conditionalMutualInfo x a b d + x c / 2 := by
  have hBy : y (b.image some ∪ (a.image some ∪ c.image some ∪ d.image some)) -
      y (a.image some ∪ c.image some ∪ d.image some) = 0 := by
    simpa only [← Finset.image_union, h.1] using hB
  have hDy : y (d.image some ∪ (a.image some ∪ b.image some)) -
      y (a.image some ∪ b.image some) = 0 := by
    simpa only [← Finset.image_union, h.1] using hD
  have hQC := h.local_markov_of_original_ci hy hci a c
  have hQD := h.local_markov_of_original_ci hy hci a d
  have hs : conditionalMutualInfo y (c.image some) {none} ∅ =
      conditionalMutualInfo y (c.image some) (d.image some) ∅ := by
    rw [h.copy_original_information_eq Finset.subset_union_right]
    have he := h.old_conditionalMutualInfo c d ∅
    simpa only [Finset.image_empty] using he.symm
  have hi := one_sample_decoder_bound hy (a.image some) (b.image some)
    (c.image some) (d.image some) {none} hBy hDy
    (by simpa only [Finset.image_union] using hQC)
    (by simpa only [Finset.image_union] using hQD) hs
  simpa only [h.old_conditionalMutualInfo, h.1] using hi

/-- A genuine almost-entropic replica exists with full original profile and
copied-bc rows preserved and residual at most p+r+H(C)/2. Only k=1 is
asserted: no general exchangeability or private tightening is inferred. -/
theorem almostEntropic_one_replica_residual_le [Fintype ι]
    {x : Profile ι} (hx : x ∈ AlmostEntropic ι) (a b c d : Coordinate ι)
    (hB : x (b ∪ (a ∪ c ∪ d)) - x (a ∪ c ∪ d) = 0)
    (hD : x (d ∪ (a ∪ b)) - x (a ∪ b) = 0)
    (hci : conditionalMutualInfo x c d b = 0) :
    ∃ y ∈ AlmostEntropic (Option ι), CopyProfileRelation d (b ∪ c) x y ∧
      y (b.image some ∪ (c.image some ∪ d.image some ∪ {none})) -
          y (c.image some ∪ d.image some ∪ {none}) ≤
        conditionalMutualInfo x a b c + conditionalMutualInfo x a b d + x c / 2 := by
  obtain ⟨y, hy, hcopy⟩ := almostEntropic_conditional_copy hx d (b ∪ c)
  exact ⟨y, hy, hcopy, hcopy.one_replica_residual_le a b c d hy hB hD hci⟩

end DiscreteEntropy.Indexed
