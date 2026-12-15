/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-! A vertical critical point lies over every frontier point of the projection
of a relatively compact open set whose frontier is a zero set. This is a
calculus/topology statement, with no semialgebraicity premise. -/
noncomputable section
open Set Filter Topology
namespace DiscreteEntropy.ProjectionBoundary

/-- A differentiable function vanishing at the frontier of a nonempty bounded
open subset of the line has a critical point inside that set. -/
theorem exists_vertical_critical_on_open {S : Set ℝ} (hS : IsOpen S)
    (hc : IsCompact (closure S)) (hne : S.Nonempty)
    {f g : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ y ∈ S, HasDerivAt f (g y) y)
    (hz : ∀ y ∈ frontier S, f y = 0) :
    ∃ y ∈ S, g y = 0 := by
  by_cases hn : ∃ y ∈ S, f y ≠ 0
  · obtain ⟨a, ha, hfa⟩ := hn
    obtain ⟨b, hb, hmax⟩ := hc.exists_isMaxOn hne.closure (hf.pow 2).continuousOn
    have hp : 0 < f b ^ 2 := (sq_pos_of_ne_zero hfa).trans_le (hmax (subset_closure ha))
    have hbS : b ∈ S := by
      by_contra hbS
      have hbz := hz b (by rw [hS.frontier_eq]; exact ⟨hb, hbS⟩)
      simp [hbz] at hp
    have hm : IsLocalMax (fun y => f y ^ 2) b :=
      hmax.isLocalMax (mem_of_superset (hS.mem_nhds hbS) subset_closure)
    have he := hm.hasDerivAt_eq_zero ((hd b hbS).pow 2)
    refine ⟨b, hbS, ?_⟩
    have hfb : f b ≠ 0 := by intro h; simp [h] at hp
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      mul_eq_zero, OfNat.ofNat_ne_zero, hfb, false_or] using he
  · push Not at hn
    obtain ⟨a, ha⟩ := hne
    have he : f =ᶠ[𝓝 a] (fun _ => (0 : ℝ)) := by
      filter_upwards [hS.mem_nhds ha] with y hy using hn y hy
    exact ⟨a, ha, (hd a ha).unique ((hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq he)⟩

/-- The critical locus already projects onto the entire open set's projection.
The slice can be disconnected or have an identically zero defining function. -/
theorem projection_subset_vertical_critical {X : Type*} [TopologicalSpace X]
    [T2Space X] {O : Set (X × ℝ)} (hO : IsOpen O)
    (hc : IsCompact (closure O)) {f g : X × ℝ → ℝ}
    (hf : Continuous f)
    (hd : ∀ z ∈ O, HasDerivAt (fun y => f (z.1, y)) (g z) z.2)
    (hz : ∀ z ∈ frontier O, f z = 0) :
    Prod.fst '' O ⊆ Prod.fst '' (O ∩ {z | g z = 0}) := by
  rintro x ⟨⟨x, y⟩, hxy, rfl⟩
  let S : Set ℝ := (fun t => (x, t)) ⁻¹' O
  have hi : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
  have hSo : IsOpen S := hO.preimage hi
  have hSb : Bornology.IsBounded S :=
    (hc.image continuous_snd).isBounded.subset (by
      intro t ht
      exact ⟨(x, t), subset_closure ht, rfl⟩)
  obtain ⟨t, ht, hgt⟩ := exists_vertical_critical_on_open hSo hSb.isCompact_closure
    ⟨y, hxy⟩ (hf.comp hi) (fun t ht => hd (x, t) ht)
    (fun t ht => hz (x, t) (hi.frontier_preimage_subset O ht))
  exact ⟨(x, t), ⟨ht, hgt⟩, rfl⟩

/-- Every boundary point of the projection of a relatively compact open set
has a boundary lift at which the vertical derivative vanishes. -/
theorem frontier_projection_has_vertical_critical {X : Type*}
    [TopologicalSpace X] [T2Space X] {O : Set (X × ℝ)} (hO : IsOpen O)
    (hc : IsCompact (closure O)) {f g : X × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ z ∈ O, HasDerivAt (fun y => f (z.1, y)) (g z) z.2)
    (hz : ∀ z ∈ frontier O, f z = 0)
    {x : X} (hx : x ∈ frontier (Prod.fst '' O)) :
    ∃ y : ℝ, (x, y) ∈ frontier O ∧ f (x, y) = 0 ∧ g (x, y) = 0 := by
  let K := closure O ∩ {z | g z = 0}
  have hK : IsCompact K := hc.inter_right (isClosed_eq hg continuous_const)
  have hi : Prod.fst '' O ⊆ Prod.fst '' K :=
    (projection_subset_vertical_critical hO hc hf hd hz).trans
      (image_mono (inter_subset_inter_left _ subset_closure))
  have hcl : closure (Prod.fst '' O) ⊆ Prod.fst '' K :=
    closure_minimal hi (hK.image continuous_fst).isClosed
  obtain ⟨⟨u, y⟩, hzy, he⟩ := hcl hx.1
  change u = x at he
  subst u
  have ho : IsOpen (Prod.fst '' O) := isOpenMap_fst O hO
  have hxn : x ∉ Prod.fst '' O := by
    simpa only [ho.interior_eq] using hx.2
  have hfront : (x, y) ∈ frontier O := by
    rw [hO.frontier_eq]
    exact ⟨hzy.1, fun h => hxn ⟨(x, y), h, rfl⟩⟩
  exact ⟨y, hfront, hz _ hfront, hzy.2⟩

end DiscreteEntropy.ProjectionBoundary
