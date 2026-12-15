/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.IndexedModel
import DiscreteEntropy.Cone

/-! Generic actual almost-entropic cone operations.
Independent products and the finite-law thinning construction prove
cone closure; no Shannon surrogate or extension-existence axiom is used. -/
noncomputable section
open scoped BigOperators Classical Topology
open Filter
namespace DiscreteEntropy.Indexed
open Foundations.Entropy
open Foundations.Entropy.FiniteLaw
variable {ι : Type*}

/-- Independent laws, with the pair of values placed in each variable. -/
def independentJoint {α β : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (q : FiniteLaw ((i : ι) → β i)) :
    FiniteLaw ((i : ι) → α i × β i) :=
  map (fun z i => (z.1 i, z.2 i)) (prod p q)

theorem entropyProfile_independentJoint {α β : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (q : FiniteLaw ((i : ι) → β i)) :
    entropyProfile (independentJoint p q) = entropyProfile p + entropyProfile q := by
  funext s
  let zip : (((i : s) → α i.val) × ((i : s) → β i.val)) →
      ((i : s) → α i.val × β i.val) := fun z i => (z.1 i, z.2 i)
  have hinj : Function.Injective zip := by
    intro a b h
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (congrFun h i)
    · funext i
      exact congrArg Prod.snd (congrFun h i)
  have he : marginal (independentJoint p q) s =
      map zip (prod (marginal p s) (marginal q s)) := by
    rw [marginal, independentJoint, map_comp]
    rw [marginal, marginal, ← map_product, map_comp]
    rfl
  change entropy _ = entropy (marginal p s) + entropy (marginal q s)
  rw [he, entropy_map_of_injective _ _ hinj, entropy_prod]

theorem entropic_add {x y : Profile ι} (hx : x ∈ Entropic ι) (hy : y ∈ Entropic ι) :
    x + y ∈ Entropic ι := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  rw [← entropyProfile_independentJoint]
  exact entropyProfile_mem_entropic _

theorem entropic_nsmul {x : Profile ι} (hx : x ∈ Entropic ι) (n : ℕ) :
    n • x ∈ Entropic ι := by
  induction n with
  | zero => simpa using zero_mem_entropic
  | succ n ih => simpa only [succ_nsmul] using entropic_add ih hx

theorem almostEntropic_add_entropic {x y : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (hy : y ∈ Entropic ι) : x + y ∈ AlmostEntropic ι := by
  have hs : Entropic ι ⊆ (fun z : Profile ι => z + y) ⁻¹' AlmostEntropic ι := by
    intro z hz
    exact entropic_subset_almostEntropic (entropic_add hz hy)
  exact (closure_minimal hs
    (isClosed_almostEntropic.preimage (continuous_id.add continuous_const))) hx

theorem almostEntropic_add {x y : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (hy : y ∈ AlmostEntropic ι) : x + y ∈ AlmostEntropic ι := by
  have hs : Entropic ι ⊆ (fun z : Profile ι => x + z) ⁻¹' AlmostEntropic ι := by
    intro z hz
    exact almostEntropic_add_entropic hx hz
  exact (closure_minimal hs
    (isClosed_almostEntropic.preimage (continuous_const.add continuous_id))) hy

theorem almostEntropic_nsmul {x : Profile ι} (hx : x ∈ AlmostEntropic ι) (n : ℕ) :
    n • x ∈ AlmostEntropic ι := by
  induction n with
  | zero => simpa using zero_mem_almostEntropic
  | succ n ih => simpa only [succ_nsmul] using almostEntropic_add ih hx

theorem almostEntropic_nat_real_smul {x : Profile ι} (hx : x ∈ AlmostEntropic ι) (n : ℕ) :
    (n : ℝ) • x ∈ AlmostEntropic ι := by
  simpa only [Nat.cast_smul_eq_nsmul] using almostEntropic_nsmul hx n

/-- The single tag is shared by all indexed variables. -/
def commonTag {α : ι → Type*} (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (p : FiniteLaw ((i : ι) → α i)) :
    FiniteLaw ((i : ι) → Option (α i)) :=
  map packOption (thin q hq hq1 p)

theorem entropyProfile_commonTag_nonempty {α : ι → Type*}
    (q : ℝ) (hq hq1) (p : FiniteLaw ((i : ι) → α i))
    (s : Coordinate ι) (hs : s.Nonempty) :
    entropyProfile (commonTag q hq hq1 p) s = binaryEntropy q + q * entropyProfile p s := by
  letI : Nonempty s := by obtain ⟨i, hi⟩ := hs; exact ⟨⟨i, hi⟩⟩
  have he : marginal (commonTag q hq hq1 p) s =
      map packOption (thin q hq hq1 (marginal p s)) := by
    unfold marginal commonTag
    rw [← map_thin, map_comp, map_comp]
    apply FiniteLaw.map_congr
    intro z hz
    cases z <;> rfl
  change entropy _ = binaryEntropy q + q * entropy (marginal p s)
  rw [he, entropy_map_of_injective _ _ packOption_injective, entropy_thin]

def dilutedProfile (q : ℝ) (x : Profile ι) : Profile ι := fun s =>
  if s.Nonempty then binaryEntropy q + q * x s else 0

theorem entropyProfile_commonTag {α : ι → Type*} (q : ℝ) (hq hq1)
    (p : FiniteLaw ((i : ι) → α i)) :
    entropyProfile (commonTag q hq hq1 p) = dilutedProfile q (entropyProfile p) := by
  funext s
  by_cases hs : s.Nonempty
  · simpa only [dilutedProfile, if_pos hs] using
      entropyProfile_commonTag_nonempty q hq hq1 p s hs
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he, dilutedProfile]

theorem dilutedProfile_mem_entropic {x : Profile ι} (hx : x ∈ Entropic ι)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : dilutedProfile q x ∈ Entropic ι := by
  obtain ⟨p, rfl⟩ := hx
  rw [← entropyProfile_commonTag q hq hq1 p]
  exact entropyProfile_mem_entropic _

def realScalingSequence (x : Profile ι) (c : ℝ) (N n : ℕ) : Profile ι :=
  dilutedProfile (c / ((n + N + 1 : ℕ) : ℝ)) ((n + N + 1) • x)

theorem tendsto_realScalingSequence (x : Profile ι) (hx0 : x ∅ = 0) (c : ℝ) (N : ℕ) :
    Tendsto (realScalingSequence x c N) atTop (𝓝 (c • x)) := by
  have hQ : Tendsto (fun n : ℕ => c / ((n + N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    exact (tendsto_const_div_atTop_nhds_zero_nat c).comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat N))
  have hB : Tendsto (fun n : ℕ => binaryEntropy (c / ((n + N + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [binaryEntropy_zero, Function.comp_def] using
      (continuous_binaryEntropy.tendsto 0).comp hQ
  apply tendsto_pi_nhds.mpr
  intro s
  by_cases hs : s.Nonempty
  · have he : (fun n => realScalingSequence x c N n s) =
        (fun n => binaryEntropy (c / ((n + N + 1 : ℕ) : ℝ)) + c * x s) := by
      funext n
      have hm : ((n + N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [realScalingSequence, dilutedProfile, if_pos hs, Pi.smul_apply,
        nsmul_eq_mul]
      rw [← mul_assoc, div_mul_cancel₀ _ hm]
    rw [he]
    simpa only [Pi.smul_apply, smul_eq_mul, zero_add] using hB.add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => c * x s) atTop (𝓝 (c * x s)))
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [realScalingSequence, dilutedProfile, Pi.smul_apply,
      smul_eq_mul, he, hx0, mul_zero]
    exact tendsto_const_nhds

/-- Diluted independent copies approximate an arbitrary nonnegative real multiple. -/
theorem entropic_real_smul_mem_almostEntropic {x : Profile ι} (hx : x ∈ Entropic ι)
    {c : ℝ} (hc : 0 ≤ c) : c • x ∈ AlmostEntropic ι := by
  obtain ⟨N, hN⟩ := exists_nat_ge c
  have hmem : ∀ n, realScalingSequence x c N n ∈ AlmostEntropic ι := by
    intro n
    have hm : 0 < ((n + N + 1 : ℕ) : ℝ) := by positivity
    have hbound : c ≤ ((n + N + 1 : ℕ) : ℝ) := by
      apply hN.trans
      exact_mod_cast (show N ≤ n + N + 1 by omega)
    exact entropic_subset_almostEntropic (dilutedProfile_mem_entropic
      (entropic_nsmul hx _) _ (div_nonneg hc hm.le) ((div_le_one hm).mpr hbound))
  exact isClosed_almostEntropic.mem_of_tendsto
    (tendsto_realScalingSequence x
      (almostEntropic_empty (entropic_subset_almostEntropic hx)) c N)
    (Eventually.of_forall hmem)

theorem almostEntropic_real_smul {x : Profile ι} (hx : x ∈ AlmostEntropic ι)
    {c : ℝ} (hc : 0 ≤ c) : c • x ∈ AlmostEntropic ι := by
  have hs : Entropic ι ⊆ (fun y : Profile ι => c • y) ⁻¹' AlmostEntropic ι := by
    intro y hy
    exact entropic_real_smul_mem_almostEntropic hy hc
  have hcont : Continuous (fun y : Profile ι => c • y) := by fun_prop
  exact (closure_minimal hs (isClosed_almostEntropic.preimage hcont)) hx

theorem convex_almostEntropic : Convex ℝ (AlmostEntropic ι) := by
  intro x hx y hy a b ha hb hab
  exact almostEntropic_add (almostEntropic_real_smul hx ha) (almostEntropic_real_smul hy hb)


end DiscreteEntropy.Indexed
