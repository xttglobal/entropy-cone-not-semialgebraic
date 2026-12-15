/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.IndexedCopyClosure
import DiscreteEntropy.IndexedDeficit

/-! Conditional copies retain the larger conditioning marginal while their
Markov defect over a smaller conditioning set is exactly the original CMI.
All extension-existence statements concern the literal almost-entropic cone. -/
noncomputable section
open scoped Classical
namespace DiscreteEntropy.Indexed
variable {ι : Type*}
local instance : DecidableEq (Option ι) := Classical.decEq _

/-- When a copy is made over u, conditioning instead on s ⊆ u leaves
exactly the original information between the copied tuple and u given s. -/
theorem CopyProfileRelation.markov_defect [Fintype ι]
    {v u s : Coordinate ι} {x : Profile ι} {y : Profile (Option ι)}
    (h : CopyProfileRelation v u x y) (hs : s ⊆ u) :
    conditionalMutualInfo y {none} ((Finset.univ : Coordinate ι).image some)
      (s.image some) = conditionalMutualInfo x v u s := by
  have hsub : s.image some ⊆ (Finset.univ : Coordinate ι).image some :=
    Finset.image_subset_image (Finset.subset_univ s)
  have hu : insert none ((Finset.univ : Coordinate ι).image some) =
      (Finset.univ : Coordinate (Option ι)) := by
    ext i
    cases i <;> simp
  have hu2 : (Finset.univ : Coordinate (Option ι)) ∪ s.image some = Finset.univ :=
    Finset.union_eq_left.mpr (Finset.subset_univ _)
  simp only [conditionalMutualInfo, Finset.singleton_union,
    Finset.union_eq_left.mpr hsub, hu, hu2]
  rw [h.2.1 s hs, h.1, h.1, h.2.2]
  rw [Finset.union_eq_left.mpr hs,
    Finset.union_eq_left.mpr (hs.trans Finset.subset_union_right)]
  ring

/-- Copying v over b ∪ c preserves that joint marginal, and its dependence
on the whole source given b is exactly I(c:v|b). -/
theorem CopyProfileRelation.markov_defect_union [Fintype ι]
    {v b c : Coordinate ι} {x : Profile ι} {y : Profile (Option ι)}
    (h : CopyProfileRelation v (b ∪ c) x y) :
    conditionalMutualInfo y {none} ((Finset.univ : Coordinate ι).image some)
      (b.image some) = conditionalMutualInfo x c v b := by
  rw [h.markov_defect Finset.subset_union_left]
  simp only [conditionalMutualInfo, Finset.union_left_comm, Finset.union_comm,
    Finset.union_left_idem]
  ring

/-- The extra raw entropy is H(v|b) minus the same original Markov defect.
Equivalently it is H(v|bc), as already given by the full copy relation. -/
theorem CopyProfileRelation.added_entropy_markov_defect [Fintype ι]
    {v b c : Coordinate ι} {x : Profile ι} {y : Profile (Option ι)}
    (h : CopyProfileRelation v (b ∪ c) x y) :
    y Finset.univ - y ((Finset.univ : Coordinate ι).image some) =
      x (v ∪ b) - x b - conditionalMutualInfo x c v b := by
  rw [h.added_entropy]
  simp only [conditionalMutualInfo, Finset.union_left_comm, Finset.union_comm]
  ring

/-- Original conditional independence upgrades the copy's Markov relation
from bc to b, without sacrificing any copied-bc marginal rows. -/
theorem CopyProfileRelation.conditional_independence_of_original_ci [Fintype ι]
    {v b c : Coordinate ι} {x : Profile ι} {y : Profile (Option ι)}
    (h : CopyProfileRelation v (b ∪ c) x y)
    (hci : conditionalMutualInfo x c v b = 0) :
    conditionalMutualInfo y {none} ((Finset.univ : Coordinate ι).image some)
      (b.image some) = 0 := by
  rw [h.markov_defect_union, hci]

/-- Under the original CI, the raw total entropy increment equals H(v|b). -/
theorem CopyProfileRelation.total_of_original_ci [Fintype ι]
    {v b c : Coordinate ι} {x : Profile ι} {y : Profile (Option ι)}
    (h : CopyProfileRelation v (b ∪ c) x y)
    (hci : conditionalMutualInfo x c v b = 0) :
    y Finset.univ = x Finset.univ + x (v ∪ b) - x b := by
  have hi := h.added_entropy_markov_defect
  rw [hci, h.1] at hi
  linarith

/-- The exact defect formula also holds for the concrete finite conditional-copy
law, before taking any closure or imposing an original CI. -/
theorem finiteCopyProfile_markov_defect [Fintype ι]
    (p : Foundations.Entropy.FiniteLaw (NatTuple ι)) (v b c : Coordinate ι) :
    conditionalMutualInfo (finiteCopyProfile p v (b ∪ c)) {none}
      ((Finset.univ : Coordinate ι).image some) (b.image some) =
      conditionalMutualInfo (entropyProfile p) c v b := by
  have hcopy : CopyProfileRelation v (b ∪ c) (entropyProfile p)
      (finiteCopyProfile p v (b ∪ c)) :=
    ⟨finiteCopyProfile_old p v (b ∪ c),
      finiteCopyProfile_copied_marginal p v (b ∪ c), finiteCopyProfile_total p v (b ∪ c)⟩
  exact hcopy.markov_defect_union

/-- Actual AE existence with the exact robust Markov defect and all copied
conditioning-subtuple marginal rows, valid off the original CI face too. -/
theorem almostEntropic_conditional_copy_markov_defect [Fintype ι]
    {x : Profile ι} (hx : x ∈ AlmostEntropic ι) (v b c : Coordinate ι) :
    ∃ y ∈ AlmostEntropic (Option ι), CopyProfileRelation v (b ∪ c) x y ∧
      conditionalMutualInfo y {none} ((Finset.univ : Coordinate ι).image some)
        (b.image some) = conditionalMutualInfo x c v b := by
  obtain ⟨y, hy, hcopy⟩ := almostEntropic_conditional_copy hx v (b ∪ c)
  exact ⟨y, hy, hcopy, hcopy.markov_defect_union⟩

/-- Actual conditional-copy existence on the original CI face, obtained
from unrestricted finite approximants copied over bc and a bounded limit.
This does not require finite laws satisfying that CI to be dense in its face. -/
theorem almostEntropic_conditional_copy_of_ci [Fintype ι]
    {x : Profile ι} (hx : x ∈ AlmostEntropic ι) (v b c : Coordinate ι)
    (hci : conditionalMutualInfo x c v b = 0) :
    ∃ y ∈ AlmostEntropic (Option ι), CopyProfileRelation v (b ∪ c) x y ∧
      conditionalMutualInfo y {none} ((Finset.univ : Coordinate ι).image some)
        (b.image some) = 0 ∧
      y Finset.univ = x Finset.univ + x (v ∪ b) - x b := by
  obtain ⟨y, hy, hcopy⟩ := almostEntropic_conditional_copy hx v (b ∪ c)
  exact ⟨y, hy, hcopy, hcopy.conditional_independence_of_original_ci hci,
    hcopy.total_of_original_ci hci⟩

end DiscreteEntropy.Indexed
