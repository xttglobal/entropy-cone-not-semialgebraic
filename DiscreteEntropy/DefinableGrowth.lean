/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RealDefinability
import DiscreteEntropy.DefinableGrowthGeometry
import DiscreteEntropy.EntropyConeRepresentations

/-! Explicit first-order definition of the maximizing reciprocal. The exponential
function occurs only in the bound, never in the defining formula. -/
noncomputable section
open scoped Classical
open Set FirstOrder
namespace DiscreteEntropy.Growth
open RealDefinability

variable {L : Language} [L.Structure ℝ] [RealFieldExpansion L]

theorem definable_maximalX {S : Set (Fin 2 → ℝ)} (hS : DSet L S) :
    DSet L {v : Fin 2 → ℝ | MaximalX S (v 0) (v 1)} := by
  have hfeas : DSet L {v : Fin 2 → ℝ |
      ∃ z ∈ S, z 0 = v 1 ∧ v 0*v 1 ≤ z 1} := by
    have hZ : DSet L {w : Fin 2 ⊕ Fin 2 → ℝ | w ∘ Sum.inr ∈ S} :=
      hS.preimage_comp Sum.inr
    have heq := (var (L := L) (Sum.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2)).setOf_eq
      (var (Sum.inl 1))
    have hle := RealDefinability.le (mul (var (L := L) (Sum.inl (0 : Fin 2)))
      (var (Sum.inl (1 : Fin 2)))) (var (Sum.inr (1 : Fin 2)))
    have h := (hZ.inter (heq.inter hle)).exists_of_finite
    simpa only [mem_setOf_eq, mem_inter_iff, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr] using h
  have hmax : DSet L {v : Fin 2 → ℝ |
      ∀ z ∈ S, v 0*z 0 ≤ z 1 → z 0 ≤ v 1} := by
    have hZ : DSet L {w : Fin 2 ⊕ Fin 2 → ℝ | w ∘ Sum.inr ∈ S} :=
      hS.preimage_comp Sum.inr
    have hp := RealDefinability.le (mul (var (L := L) (Sum.inl (0 : Fin 2)))
      (var (Sum.inr (0 : Fin 2)))) (var (Sum.inr (1 : Fin 2)))
    have hq := RealDefinability.le (var (L := L) (Sum.inr (0 : Fin 2) : Fin 2 ⊕ Fin 2))
      (var (Sum.inl 1))
    have h := ((hZ.inter hp).compl.union hq).forall_of_finite
    convert h using 1
    ext v
    simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff,
      Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    apply forall_congr'
    intro z
    tauto
  exact hfeas.inter hmax

theorem definable_growth {S : Set (Fin 2 → ℝ)} (hS : LogarithmicSet S)
    (hd : DSet L S) : DFun L (fun v : Fin 1 → ℝ => growth hS (v 0)) := by
  have hm : DSet L {w : Option (Fin 1) ⊕ Fin 1 → ℝ |
      MaximalX S (w (Sum.inl (some 0))) (w (Sum.inr 0))} :=
    (definable_maximalX hd).preimage_map
      (pair (var (Sum.inl (some 0))) (var (Sum.inr 0)))
  have he := (mul (var (L := L) (Sum.inr (0 : Fin 1) : Option (Fin 1) ⊕ Fin 1))
    (var (Sum.inl none))).setOf_eq_const (mem_univ (1 : ℝ))
  have h := (hm.inter he).exists_of_finite
  change DSet L (Function.tupleGraph (fun v : Fin 1 → ℝ => growth hS (v 0)))
  convert h using 1
  ext v
  change growth hS (v (some 0)) = v none ↔
    ∃ x : Fin 1 → ℝ, MaximalX S (v (some 0)) (x 0) ∧ x 0 * v none = 1
  constructor
  · intro hv
    refine ⟨fun _ => maxX hS (v (some 0)), maxX_spec hS _, ?_⟩
    rw [← hv]
    exact mul_inv_cancel₀ (maxX_pos hS _).ne'
  · rintro ⟨x, hx, hv⟩
    rw [maximalX_iff hS] at hx
    rw [hx] at hv
    change (maxX hS (v (some 0)))⁻¹ = v none
    apply mul_left_cancel₀ (maxX_pos hS _).ne'
    rw [mul_inv_cancel₀ (maxX_pos hS _).ne', hv]

/-- The usual eventual polynomial bound on every unary definable function. -/
def PolynomiallyBounded (L : Language) [L.Structure ℝ] : Prop :=
  ∀ f : ℝ → ℝ, DFun L (fun v : Fin 1 → ℝ => f (v 0)) →
    ∃ N : ℕ, ∃ R : ℝ, ∀ r : ℝ, R ≤ r → |f r| ≤ r^N

theorem not_polynomiallyBounded {S : Set (Fin 2 → ℝ)} (hS : LogarithmicSet S)
    (hd : DSet L S) : ¬ PolynomiallyBounded L := by
  intro hb
  obtain ⟨N, R, hp⟩ := hb (growth hS) (definable_growth hS hd)
  obtain ⟨r, hr, _, hlarge⟩ := exceeds_every_power hS N R
  have hu := hp r hr
  rw [abs_of_pos (growth_pos hS r)] at hu
  exact (not_lt_of_ge hu) hlarge

theorem definable_projection (hC : DSet L AlmostEntropicCone) :
    DSet L GMMCone.projection := by
  have hn : DSet L GMMCone.normalized :=
    hC.inter (((linear GMMCone.total.toLinearMap).setOf_eq_const (mem_univ 1)).inter
      (RealDefinability.le (const 0) (linear deficit.toLinearMap)))
  have hp : DMap L GMMCone.project := by
    intro i
    fin_cases i
    · change DFun L (fun h => GMMCone.error h/4)
      simpa [mul_comm, div_eq_mul_inv] using
        mul (const (L := L) (1/4 : ℝ)) (linear GMMCone.error.toLinearMap)
    · exact linear deficit.toLinearMap
  exact image hp hn

/-- The quantitative, arbitrary-expansion statement printed in the paper. -/
theorem cone_defines_exponential_growth (hC : DSet L AlmostEntropicCone) :
    ∃ F : ℝ → ℝ, DFun L (fun v : Fin 1 → ℝ => F (v 0)) ∧
      (∀ r, 0 < F r) ∧
      ∀ r : ℝ, 1 ≤ r → Real.exp (r/10)/(Real.exp 1+1) ≤ F r :=
  ⟨growth cone_projection, definable_growth cone_projection (definable_projection hC),
    growth_pos cone_projection, fun r _ => exponential_lower cone_projection r⟩

theorem cone_not_definable (hb : PolynomiallyBounded L) :
    ¬ DSet L AlmostEntropicCone :=
  fun hd => not_polynomiallyBounded cone_projection (definable_projection hd) hb

theorem all_orders_not_definable (hb : PolynomiallyBounded L)
    {n : ℕ} (hn : 4 ≤ n) : ¬ DSet L (AllOrders.Cone n) := by
  intro hd
  apply cone_not_definable hb
  rw [← AllOrders.restriction_image hn]
  exact image_linear (AllOrders.restriction hn) hd

theorem definable_dual {n : ℕ} {S : Set (Fin n → ℝ)} (hd : DSet L S) :
    DSet L {c : Fin n → ℝ | ∀ x ∈ S, 0 ≤ c ⬝ᵥ x} := by
  have hS : DSet L {w : Fin n ⊕ Fin n → ℝ | w ∘ Sum.inr ∈ S} := hd.preimage_comp Sum.inr
  have hdot : DFun L (fun w : Fin n ⊕ Fin n → ℝ =>
      (fun i => w (Sum.inl i)) ⬝ᵥ (fun i => w (Sum.inr i))) :=
    RealDefinability.sum Finset.univ
      (fun i _ => mul (var (Sum.inl i)) (var (Sum.inr i)))
  have h := (hS.compl.union (RealDefinability.le (const 0) hdot)).forall_of_finite
  convert h using 1
  ext c
  simp only [mem_setOf_eq, mem_union, mem_compl_iff, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, ← imp_iff_not_or]

theorem dual_not_definable (hb : PolynomiallyBounded L)
    {n : ℕ} (hn : 4 ≤ n) : ¬ DSet L (AllOrders.DualCone n) := by
  intro hd
  apply all_orders_not_definable hb hn
  have h := definable_dual hd
  convert h using 1
  ext x
  simp only [mem_setOf_eq, AllOrders.bipolar, dotProduct_comm]

theorem definable_localProjection {a : Fin 15 → ℝ} {r : ℝ}
    {O : Set (Fin 15 → ℝ)} (hQ : PaperGeometry.cube a r ⊆ O)
    (hd : DSet L (AlmostEntropicCone ∩ O)) : DSet L (GMMCone.localProjection a r) := by
  have hcore : DSet L (GMMCone.localCore a r) := by
    have h := (hd.inter (RealDefinability.cube a r)).inter
      (RealDefinability.le (const 0) (linear deficit.toLinearMap))
    convert h using 1
    ext x
    have hQx : x ∈ PaperGeometry.cube a r → x ∈ O := fun hx => hQ hx
    simp only [GMMCone.localCore, mem_inter_iff, mem_setOf_eq]
    tauto
  have hmap : DMap L (GMMCone.localMap a r) := by
    intro i
    fin_cases i
    · simpa [GMMCone.localMap, GMMCone.project, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        mul (const (L := L) ((GMMCone.localBound a r)⁻¹/4)) (linear GMMCone.error.toLinearMap)
    · simpa [GMMCone.localMap, GMMCone.project] using
        mul (const (L := L) ((GMMCone.localBound a r)⁻¹)) (linear deficit.toLinearMap)
  exact image hmap hcore

theorem local_not_definable (hb : PolynomiallyBounded L)
    {a : Fin 15 → ℝ} (ha : a ∈ AlmostEntropicCone)
    (he : GMMCone.error a = 0) (hd : deficit a = 0) {O : Set (Fin 15 → ℝ)}
    (hO : IsOpen O) (haO : a ∈ O) : ¬ DSet L (AlmostEntropicCone ∩ O) := by
  obtain ⟨r, hr, hQ⟩ := PaperGeometry.exists_cube_subset hO haO
  intro hdef
  exact not_polynomiallyBounded (local_projection ha he hd hr)
    (definable_localProjection hQ hdef) hb

/-- A finite definable extension with a linear projection. -/
def HasDefinableLift (L : Language) [L.Structure ℝ] {d : ℕ}
    (S : Set (Fin d → ℝ)) : Prop :=
  ∃ m : ℕ, ∃ T : Set (Fin m → ℝ), ∃ A : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ),
    DSet L T ∧ S = A '' T

theorem no_definable_lifts (hb : PolynomiallyBounded L) {n : ℕ} (hn : 4 ≤ n) :
    ¬ HasDefinableLift L (AllOrders.Cone n) ∧
    ¬ HasDefinableLift L (AllOrders.DualCone n) := by
  constructor
  · rintro ⟨m, T, A, hT, he⟩
    exact all_orders_not_definable hb hn (he ▸ image_linear A hT)
  · rintro ⟨m, T, A, hT, he⟩
    exact dual_not_definable hb hn (he ▸ image_linear A hT)

/-- The local pieces of the cone have no definable lift either. -/
theorem local_no_definable_lifts (hb : PolynomiallyBounded L)
    {a : Fin 15 → ℝ} (ha : a ∈ AlmostEntropicCone)
    (he : GMMCone.error a = 0) (hd : deficit a = 0) {O : Set (Fin 15 → ℝ)}
    (hO : IsOpen O) (haO : a ∈ O) : ¬ HasDefinableLift L (AlmostEntropicCone ∩ O) := by
  rintro ⟨m, T, A, hT, hAT⟩
  exact local_not_definable hb ha he hd hO haO (hAT ▸ image_linear A hT)

end DiscreteEntropy.Growth
