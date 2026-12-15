/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.Model

/-! Shannon inequalities for the actual discrete entropy-vector model. -/
noncomputable section
open scoped BigOperators Classical

namespace DiscreteEntropy
open Foundations.Entropy
open Foundations.Entropy.FiniteLaw

/-- Two observables determining one another have the same entropy. -/
theorem entropy_map_eq_of_mutual_factorization {Ω A B : Type*}
    (p : FiniteLaw Ω) (f : Ω → A) (g : Ω → B) (F : A → B) (G : B → A)
    (hF : F ∘ f = g) (hG : G ∘ g = f) :
    entropy (map f p) = entropy (map g p) := by
  have heF : map F (map f p) = map g p := by rw [map_comp, hF]
  have heG : map G (map g p) = map f p := by rw [map_comp, hG]
  apply le_antisymm
  · rw [← heG]
    exact entropy_map_le _ _
  · rw [← heF]
    exact entropy_map_le _ _

/-- Jointly observing two overlapping subtuples is exactly observing their union. -/
theorem entropy_joint_restrictions {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) (s t : Coordinate) :
    entropy (map (fun x => ((fun i : s => x i.val), (fun i : t => x i.val))) p) =
      entropyProfile p (s ∪ t) := by
  let split : ((i : (s ∪ t : Coordinate)) → α i.val) →
      (((i : s) → α i.val) × ((i : t) → α i.val)) :=
    fun x => ((fun i => x ⟨i.val, Finset.mem_union_left _ i.property⟩),
      (fun i => x ⟨i.val, Finset.mem_union_right _ i.property⟩))
  let glue : (((i : s) → α i.val) × ((i : t) → α i.val)) →
      ((i : (s ∪ t : Coordinate)) → α i.val) := fun x i =>
    if hi : i.val ∈ s then x.1 ⟨i.val, hi⟩
    else x.2 ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi⟩
  change entropy _ = entropy (map
    (fun (x : (i : Variable) → α i) (i : (s ∪ t : Coordinate)) => x i.val) p)
  symm
  apply entropy_map_eq_of_mutual_factorization p _ _ split glue
  · rfl
  · funext x i
    simp only [Function.comp_apply, glue]
    split_ifs <;> rfl

theorem entropy_joint_restrictions_of_subset {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) {s t : Coordinate} (hts : t ⊆ s) :
    entropy (map (fun x => ((fun i : s => x i.val), (fun i : t => x i.val))) p) =
      entropyProfile p s := by
  rw [entropy_joint_restrictions, Finset.union_eq_left.mpr hts]

/-- Submodularity is proved from the same joint law, with actual intersection marginals. -/
theorem entropyProfile_submodularity {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) (s t : Coordinate) :
    entropyProfile p (s ∪ t) + entropyProfile p (s ∩ t) ≤
      entropyProfile p s + entropyProfile p t := by
  let q := map (fun x => (((fun i : s => x i.val), (fun i : t => x i.val)),
      (fun i : (s ∩ t : Coordinate) => x i.val))) p
  let addIntersection : (((i : s) → α i.val) × ((i : t) → α i.val)) →
      ((((i : s) → α i.val) × ((i : t) → α i.val)) × ((i : (s ∩ t : Coordinate)) → α i.val)) :=
    fun x => (x, fun i => x.1 ⟨i.val, (Finset.mem_inter.mp i.property).1⟩)
  have hinj : Function.Injective addIntersection := by
    intro a b h
    exact congrArg Prod.fst h
  have hq : entropy q = entropyProfile p (s ∪ t) := by
    have he : q = map addIntersection
        (map (fun x => ((fun i : s => x i.val), (fun i : t => x i.val))) p) := by
      simp [q, addIntersection, Function.comp_def]
    rw [he, entropy_map_of_injective _ _ hinj, entropy_joint_restrictions]
  have hz : entropy (snd q) = entropyProfile p (s ∩ t) := by
    simp [q, snd, entropyProfile, marginal, Function.comp_def]
  have hs : entropy (mapFirst Prod.fst q) = entropyProfile p s := by
    simp only [q, mapFirst, map_comp, Function.comp_def]
    exact entropy_joint_restrictions_of_subset p Finset.inter_subset_left
  have ht : entropy (mapFirst Prod.snd q) = entropyProfile p t := by
    simp only [q, mapFirst, map_comp, Function.comp_def]
    exact entropy_joint_restrictions_of_subset p Finset.inter_subset_right
  have h := Foundations.Entropy.submodularity q
  rwa [hq, hz, hs, ht] at h

theorem almostEntropic_submodularity {x : Profile} (hx : x ∈ AlmostEntropic)
    (s t : Coordinate) : x (s ∪ t) + x (s ∩ t) ≤ x s + x t := by
  have hc : Continuous (fun x : Profile => x s + x t - (x (s ∪ t) + x (s ∩ t))) :=
    ((continuous_apply s).add (continuous_apply t)).sub
      ((continuous_apply (s ∪ t)).add (continuous_apply (s ∩ t)))
  have h : 0 ≤ x s + x t - (x (s ∪ t) + x (s ∩ t)) :=
    (valid_on_almostEntropic_iff _ hc).mpr (by
      rintro y ⟨p, rfl⟩
      exact sub_nonneg.mpr (entropyProfile_submodularity p s t)) x hx
  exact sub_nonneg.mp h

/-- The usual entropy-coordinate formula I(X_s;X_t | X_u). -/
def conditionalMutualInfo (x : Profile) (s t u : Coordinate) : ℝ :=
  x (s ∪ u) + x (t ∪ u) - x u - x (s ∪ t ∪ u)

theorem almostEntropic_conditionalMutualInfo_nonneg {x : Profile}
    (hx : x ∈ AlmostEntropic) (s t u : Coordinate) :
    0 ≤ conditionalMutualInfo x s t u := by
  have hsub := almostEntropic_submodularity hx (s ∪ u) (t ∪ u)
  have hmono : x u ≤ x ((s ∪ u) ∩ (t ∪ u)) :=
    almostEntropic_mono hx (by
      intro i hi
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ hi, Finset.mem_union_right _ hi⟩)
  have he : (s ∪ u) ∪ (t ∪ u) = s ∪ t ∪ u := by
    ext i
    simp only [Finset.mem_union]
    tauto
  rw [he] at hsub
  unfold conditionalMutualInfo
  linarith

theorem entropyProfile_conditionalMutualInfo_nonneg {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) (s t u : Coordinate) :
    0 ≤ conditionalMutualInfo (entropyProfile p) s t u :=
  almostEntropic_conditionalMutualInfo_nonneg
    (entropic_subset_almostEntropic (entropyProfile_mem_entropic p)) s t u

theorem almostEntropic_conditionalEntropy_nonneg {x : Profile}
    (hx : x ∈ AlmostEntropic) (s u : Coordinate) : 0 ≤ x (s ∪ u) - x u :=
  sub_nonneg.mpr (almostEntropic_mono hx Finset.subset_union_right)

end DiscreteEntropy
