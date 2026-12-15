/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.DefinableGrowth
import DiscreteEntropy.IndexedConditioning

/-! Actual independent-source and common-source profiles appearing in the
local corollary. Natural-valued finite laws cover arbitrary finite alphabets. -/
noncomputable section
open scoped Classical BigOperators
open Set Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace DiscreteEntropy.LocalExamples

def independentProfile (w : Fin 4 → ℝ) : Profile := fun s => ∑ i ∈ s, w i

theorem independent_vanish (w : Fin 4 → ℝ) :
    GMMCone.error (encode15 (independentProfile w)) = 0 ∧
      deficit (encode15 (independentProfile w)) = 0 := by
  have he : independentProfile w ∅ = 0 := by simp [independentProfile]
  constructor <;>
    simp only [GMMCone.error, deficit, penaltyA, penaltyB, mutualInformation,
      conditionalMutualInformation, _root_.add_apply, _root_.sub_apply,
      entropyCoordinate_apply, decode15_encode15 he] <;>
    simp (disch := decide) only [independentProfile, Finset.singleton_union,
      Finset.insert_union, Finset.sum_insert, Finset.sum_singleton] <;> ring

def isolatedLaw (p : FiniteLaw ℕ) (i : Fin 4) : FiniteLaw NatTuple :=
  map (fun u j => if j = i then u else 0) p

theorem isolated_entropy (p : FiniteLaw ℕ) (i : Fin 4) (s : Coordinate) :
    entropyProfile (isolatedLaw p i) s = if i ∈ s then entropy p else 0 := by
  simp only [entropyProfile, marginal, isolatedLaw, map_comp, Function.comp_def]
  by_cases hi : i ∈ s
  · rw [if_pos hi]
    apply entropy_map_of_injective
    intro u v h
    have he := congrFun h ⟨i, hi⟩
    simpa using he
  · rw [if_neg hi]
    have he : (fun (u : ℕ) (j : s) => if j.val = i then u else 0) =
        (fun _ => fun _ => 0) := by
      funext u j
      have hj : j.val ≠ i := fun hj => hi (hj ▸ j.property)
      simp [hj]
    rw [he, entropy_map_const]

theorem independent_mem (p : Fin 4 → FiniteLaw ℕ) :
    encode15 (independentProfile (fun i => entropy (p i))) ∈ AlmostEntropicCone := by
  have hsum := Indexed.almostEntropic_finset_sum Finset.univ
    (fun i : Fin 4 => Indexed.entropyProfile (isolatedLaw (p i) i))
    (fun i _ => Indexed.entropic_subset_almostEntropic
      (Indexed.entropyProfile_mem_entropic (isolatedLaw (p i) i)))
  have he : (∑ i : Fin 4, Indexed.entropyProfile (isolatedLaw (p i) i)) =
      independentProfile (fun i => entropy (p i)) := by
    ext s
    simp [Indexed.entropyProfile_fin4_eq, Finset.sum_apply,
      isolated_entropy, independentProfile]
  rw [he] at hsum
  exact AllOrders.encode_mem hsum

theorem common_vanish (c : ℝ) :
    GMMCone.error (fun _ : Fin 15 => c) = 0 ∧ deficit (fun _ : Fin 15 => c) = 0 := by
  constructor <;>
    norm_num [GMMCone.error, deficit, penaltyA, penaltyB, mutualInformation,
      conditionalMutualInformation, entropyCoordinate, entropyCoordinate_apply,
      decode15, extend15]

theorem common_mem {α : Type*} (p : FiniteLaw α) :
    (fun _ : Fin 15 => entropy p) ∈ AlmostEntropicCone := by
  let q : FiniteLaw (Fin 4 → α) := map (fun u _ => u) p
  have he : encode15 (entropyProfile q) = fun _ : Fin 15 => entropy p := by
    ext i
    let s := coordinate15Equiv.symm i
    have hs : s.val.Nonempty := s.property
    obtain ⟨j, hj⟩ := hs
    simp only [encode15, entropyProfile, marginal, q, map_comp, Function.comp_def]
    apply entropy_map_of_injective
    intro u v huv
    exact congrFun huv (⟨j, hj⟩ : s.val)
  rw [← he]
  exact subset_closure ⟨entropyProfile q, entropyProfile_mem_entropic q, rfl⟩

theorem independent_local (p : Fin 4 → FiniteLaw ℕ) {O : Set (Fin 15 → ℝ)}
    (hO : IsOpen O) (ha : encode15 (independentProfile (fun i => entropy (p i))) ∈ O) :
    ¬ Entropy.IsSemialgebraic (AlmostEntropicCone ∩ O) :=
  GMMCone.local_not_semialgebraic (independent_mem p)
    (independent_vanish _).1 (independent_vanish _).2 hO ha

theorem common_local {α : Type*} (p : FiniteLaw α) {O : Set (Fin 15 → ℝ)}
    (hO : IsOpen O) (ha : (fun _ : Fin 15 => entropy p) ∈ O) :
    ¬ Entropy.IsSemialgebraic (AlmostEntropicCone ∩ O) :=
  GMMCone.local_not_semialgebraic (common_mem p)
    (common_vanish _).1 (common_vanish _).2 hO ha

end DiscreteEntropy.LocalExamples
