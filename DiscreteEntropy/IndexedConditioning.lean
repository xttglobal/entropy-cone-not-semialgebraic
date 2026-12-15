/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.IndexedCone

/-! Conditioning and retained-coordinate projection preserve the actual generic
almost-entropic closure. Finite conditioned laws are averaged with their actual
probabilities, using the cone operations proved from products and common tags. -/
noncomputable section
open scoped BigOperators Classical
namespace DiscreteEntropy.Indexed
open Foundations.Entropy
open Foundations.Entropy.FiniteLaw
variable {ι : Type*}

/-- Closure under finite sums is derived from actual independent products. -/
theorem almostEntropic_finset_sum {β : Type*} (s : Finset β) (f : β → Profile ι)
    (hf : ∀ b ∈ s, f b ∈ AlmostEntropic ι) :
    (∑ b ∈ s, f b) ∈ AlmostEntropic ι := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero_mem_almostEntropic (ι := ι))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact almostEntropic_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- One exact identity simultaneously accounts for every conditioned marginal. -/
theorem conditioned_entropyProfile_eq_weighted_sum {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (u : Coordinate ι) :
    conditioned (entropyProfile p) u =
      ∑ y ∈ (snd (conditioningJoint p u)).support.attach,
        (snd (conditioningJoint p u)).mass y •
          entropyProfile (conditional (conditioningJoint p u) y y.property) := by
  funext s
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    conditioned_entropyProfile_eq_sum p u s

/-- Finite-law conditioning produces an actual almost-entropic profile, even
when the averaging probabilities are arbitrary reals. -/
theorem conditioned_entropyProfile_mem_almostEntropic {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (u : Coordinate ι) :
    conditioned (entropyProfile p) u ∈ AlmostEntropic ι := by
  rw [conditioned_entropyProfile_eq_weighted_sum]
  apply almostEntropic_finset_sum
  intro y hy
  exact almostEntropic_real_smul
    (entropic_subset_almostEntropic (conditional_entropyProfile_mem_entropic p u y))
    ((snd (conditioningJoint p u)).mass_nonneg y)

/-- Conditioning preserves the literal topological closure of actual joint
laws. This theorem does not replace that closure by a Shannon cone. -/
theorem almostEntropic_conditioned {x : Profile ι} (hx : x ∈ AlmostEntropic ι)
    (u : Coordinate ι) : conditioned x u ∈ AlmostEntropic ι := by
  have hs : Entropic ι ⊆ (fun y : Profile ι => conditioned y u) ⁻¹' AlmostEntropic ι := by
    rintro y ⟨p, rfl⟩
    exact conditioned_entropyProfile_mem_almostEntropic p u
  exact (closure_minimal hs
    (isClosed_almostEntropic.preimage (continuous_conditioned u))) hx

/-- Condition any actual five/six-variable extension on an auxiliary tuple,
then retain four coordinates in the original formal model. -/
theorem almostEntropic_conditioned_project_four (f : Fin 4 → ι)
    {x : Profile ι} (hx : x ∈ AlmostEntropic ι) (u : Coordinate ι) :
    (fun s : DiscreteEntropy.Coordinate => x (s.image f ∪ u) - x u) ∈
      DiscreteEntropy.AlmostEntropic := by
  change project f (conditioned x u) ∈ AlmostEntropic (Fin 4)
  exact almostEntropic_project f (almostEntropic_conditioned hx u)

/-- The four-variable development can use the same conditioning result. -/
theorem almostEntropic_conditioned_four {x : DiscreteEntropy.Profile}
    (hx : x ∈ DiscreteEntropy.AlmostEntropic) (u : DiscreteEntropy.Coordinate) :
    (fun s : DiscreteEntropy.Coordinate => x (s ∪ u) - x u) ∈
      DiscreteEntropy.AlmostEntropic := by
  have he : (fun s : DiscreteEntropy.Coordinate => x (s ∪ u) - x u) =
      conditioned x u := by
    funext s
    unfold conditioned
    apply congrArg (fun v : Coordinate (Fin 4) => x v - x u)
    ext i
    simp only [Finset.mem_union]
  rw [he]
  exact almostEntropic_conditioned hx u

end DiscreteEntropy.Indexed
