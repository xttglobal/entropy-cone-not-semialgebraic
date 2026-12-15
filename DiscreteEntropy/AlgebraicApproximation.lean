/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.AlmostEntropicNotSemialgebraic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-! Hausdorff approximation obstructions for compact families of frontier
equations. The entropy application uses the actual compact cone projection. -/
noncomputable section
open Set Filter Topology Metric
namespace DiscreteEntropy.Approximation

abbrev Plane := Fin 2 → ℝ

theorem projection_frontier_not_algebraic
    (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
    ∃ z ∈ frontier GMMCone.projection, MvPolynomial.eval z P ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨n, C, _, hb⟩ := polynomial_root_linear_bound P hP
  obtain ⟨K, δ, hδ, hu⟩ := GMMCone.power_upper n
  obtain ⟨z, hz, hx, hsmall, hxy, _, hlarge⟩ :=
    GMMCone.steep_projection (C * (1 + K)) δ hδ
  obtain ⟨w, hw, hf, hzero, hzw⟩ :=
    IsCompact.exists_vertical_fibre_frontier GMMCone.isCompact_projection hz
  have hwx : 0 < w 0 := by rwa [hzero]
  have hwsmall : w 0 < δ := by rwa [hzero]
  have hwxy : w 0 ≤ w 1 := by rw [hzero]; exact hxy.trans hzw
  have hwy := (GMMCone.box_bounds hw).2.2.2
  have he : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
  have hh := hb (w 0) (w 1) K hwx hwxy hwy
    (by rw [he]; exact h w hf) (hu w hw hwx hwsmall hwxy hwy)
  rw [hzero] at hh
  exact (not_lt_of_ge hh) (hlarge.trans_le hzw)

/-- A connected ball meeting a closed set and its complement meets its frontier. -/
theorem exists_frontier_in_ball {A : Set Plane} (hA : IsClosed A)
    {z a b : Plane} {r : ℝ} (ha : a ∈ A) (har : a ∈ ball z r)
    (hb : b ∉ A) (hbr : b ∈ ball z r) :
    ∃ w ∈ ball z r, w ∈ frontier A := by
  by_contra hn
  push Not at hn
  have hsub : ball z r ⊆ interior A ∪ Aᶜ := by
    intro x hx
    by_cases hxA : x ∈ A
    · left
      by_contra hi
      exact hn x hx ((mem_frontier_iff_notMem_interior hxA).2 hi)
    · exact Or.inr hxA
  have hdis : Disjoint (interior A) Aᶜ :=
    disjoint_compl_right.mono_left interior_subset
  rcases IsPreconnected.subset_or_subset isOpen_interior hA.isOpen_compl
    hdis hsub isPreconnected_ball with h | h
  · exact hb (interior_subset (h hbr))
  · exact h har ha

/-- Closeness in both directions, with strict error. -/
def Close (A S : Set Plane) (ε : ℝ) : Prop :=
  (∀ a ∈ A, ∃ s ∈ S, dist a s < ε) ∧
  (∀ s ∈ S, ∃ a ∈ A, dist s a < ε)

theorem close_of_hausdorff_lt {A S : Set Plane} (hA : IsCompact A)
    (hS : IsCompact S) (ha : A.Nonempty) (hs : S.Nonempty) {ε : ℝ}
    (h : hausdorffDist A S < ε) : Close A S ε := by
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded ha hs hA.isBounded hS.isBounded
  exact ⟨fun _ hx => exists_dist_lt_of_hausdorffDist_lt hx h hf,
    fun _ hx => by simpa only [dist_comm] using exists_dist_lt_of_hausdorffDist_lt' hx h hf⟩

theorem Close.mono {A S : Set Plane} {ε δ : ℝ}
    (h : Close A S ε) (he : ε ≤ δ) : Close A S δ :=
  ⟨fun a ha => let ⟨s, hs, hd⟩ := h.1 a ha; ⟨s, hs, hd.trans_le he⟩,
    fun s hs => let ⟨a, ha, hd⟩ := h.2 s hs; ⟨a, ha, hd.trans_le he⟩⟩

variable {E : Type*} [PseudoMetricSpace E]

/-- A nonzero frontier value excludes sufficiently close sets uniformly in
nearby equation parameters. -/
theorem local_gap {S : Set Plane} (hS : IsClosed S)
    {F : E × Plane → ℝ} (hF : Continuous F) {c : E} {z : Plane}
    (hz : z ∈ frontier S) (hn : F (c,z) ≠ 0) :
    ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧ ∀ p : E, dist p c < η →
      ∀ A : Set Plane, IsClosed A → Close A S ε →
        ¬ ∀ w ∈ frontier A, F (p,w) = 0 := by
  have ho : IsOpen {q : E × Plane | F q ≠ 0} :=
    (isClosed_eq hF continuous_const).isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho (c,z) hn
  have hzc : z ∈ closure Sᶜ := by
    rw [frontier_eq_closure_inter_closure] at hz
    exact hz.2
  obtain ⟨b, hb, hzb⟩ := Metric.mem_closure_iff.mp hzc (r/2) (by positivity)
  obtain ⟨d, hd, hdb⟩ := Metric.isOpen_iff.mp hS.isOpen_compl b hb
  refine ⟨r/2, min (r/2) (d/2), by positivity, lt_min (by positivity) (by positivity), ?_⟩
  intro p hp A hA hclose hzero
  have hzS : z ∈ S := hS.closure_eq ▸ frontier_subset_closure hz
  obtain ⟨a, ha, hza⟩ := hclose.2 z hzS
  have hbA : b ∉ A := by
    intro hba
    obtain ⟨s, hs, hbs⟩ := hclose.1 b hba
    have hsd : s ∈ ball b d := by
      rw [mem_ball, dist_comm]
      exact hbs.trans_le ((min_le_right _ _).trans (by linarith))
    exact hdb hsd hs
  have har : a ∈ ball z (r/2) := by
    rw [mem_ball, dist_comm]
    exact hza.trans_le (min_le_left _ _)
  have hbr : b ∈ ball z (r/2) := by
    simpa only [mem_ball, dist_comm] using hzb
  obtain ⟨w, hw, hwf⟩ := exists_frontier_in_ball hA ha har hbA hbr
  have hpw : (p,w) ∈ ball (c,z) r := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (hp.trans (by linarith)) ((mem_ball.mp hw).trans (by linarith))
  exact hball hpw (hzero w hwf)

/-- Compact families of equations unable to vanish on the target frontier
have a positive Hausdorff error floor. -/
theorem compact_family_gap [FirstCountableTopology E]
    {S : Set Plane} (hS : IsCompact S) (hs : S.Nonempty)
    {K : Set E} (hK : IsCompact K) {F : E × Plane → ℝ} (hF : Continuous F)
    (hn : ∀ c ∈ K, ∃ z ∈ frontier S, F (c,z) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Set Plane, IsCompact A → A.Nonempty →
      (∃ c ∈ K, ∀ z ∈ frontier A, F (c,z) = 0) → ε ≤ hausdorffDist A S := by
  by_contra hh
  push Not at hh
  have hex (n : ℕ) := hh (1/((n:ℝ)+1)) (by positivity)
  choose A hA ha hcert hdist using hex
  choose c hc hzero using hcert
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hK.tendsto_subseq hc
  obtain ⟨z, hz, hpz⟩ := hn p hp
  obtain ⟨η, ε, hη, hε, hgap⟩ := local_gap hS.isClosed hF hz hpz
  have hev : ∀ᶠ n in atTop, dist (c (φ n)) p < η :=
    hlim.eventually (ball_mem_nhds p hη)
  have heps : Tendsto (fun n : ℕ => 1/((φ n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hev' : ∀ᶠ n in atTop, 1/((φ n:ℝ)+1) < ε :=
    heps.eventually (gt_mem_nhds hε)
  obtain ⟨n, hn1, hn2⟩ := (hev.and hev').exists
  exact hgap (c (φ n)) hn1 (A (φ n)) (hA (φ n)).isClosed
    ((close_of_hausdorff_lt (hA (φ n)) hS (ha (φ n)) hs (hdist (φ n))).mono hn2.le)
    (hzero (φ n))

end DiscreteEntropy.Approximation
