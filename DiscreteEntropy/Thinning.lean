/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.Model

/-! A common Bernoulli tag dilutes every nonempty entropy coordinate. -/
noncomputable section
open scoped BigOperators Classical

namespace DiscreteEntropy
open Foundations.Entropy
open Foundations.Entropy.FiniteLaw

def binaryEntropy (q : ℝ) : ℝ := Real.negMulLog q + Real.negMulLog (1 - q)

@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by simp [binaryEntropy]

theorem continuous_binaryEntropy : Continuous binaryEntropy := by
  unfold binaryEntropy
  fun_prop

def taggedSupport {α : Type*} (p : FiniteLaw α) : Finset (Option α) :=
  insert none (p.support.image some)

theorem sum_taggedSupport {α : Type*} (p : FiniteLaw α) (f : Option α → ℝ) :
    ∑ z ∈ taggedSupport p, f z = f none + ∑ a ∈ p.support, f (some a) := by
  classical
  rw [taggedSupport, Finset.sum_insert (by simp), Finset.sum_image]
  exact fun _ _ _ _ h => Option.some_injective _ h

def taggedWeight {α : Type*} (q : ℝ) (p : FiniteLaw α) : Option α → ℝ
  | none => 1 - q
  | some a => q * p.mass a

def thin {α : Type*} (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) (p : FiniteLaw α) :
    FiniteLaw (Option α) :=
  ofWeights (taggedSupport p) (taggedWeight q p)
    (by intro z; cases z <;> simp only [taggedWeight]
        · exact sub_nonneg.mpr hq1
        · exact mul_nonneg hq (p.mass_nonneg _))
    (by rw [sum_taggedSupport]; simp only [taggedWeight, ← Finset.mul_sum, sum_mass]; ring)
    (by
      intro z hz
      cases z with
      | none => exact False.elim (hz (by simp [taggedSupport]))
      | some a =>
        have ha : a ∉ p.support := by
          intro ha
          exact hz (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
        simp [taggedWeight, (mass_eq_zero _ _).mpr ha])

@[simp] theorem mass_thin_none {α : Type*} (q : ℝ) (hq hq1) (p : FiniteLaw α) :
    (thin q hq hq1 p).mass none = 1 - q := by simp [thin, taggedWeight]

@[simp] theorem mass_thin_some {α : Type*} (q : ℝ) (hq hq1) (p : FiniteLaw α) (a : α) :
    (thin q hq hq1 p).mass (some a) = q * p.mass a := by simp [thin, taggedWeight]

theorem support_thin_subset {α : Type*} (q : ℝ) (hq hq1) (p : FiniteLaw α) :
    (thin q hq hq1 p).support ⊆ taggedSupport p := by
  intro z hz
  by_contra hn
  have hzero : (thin q hq hq1 p).mass z = 0 := by
    cases z with
    | none => exact False.elim (hn (by simp [taggedSupport]))
    | some a =>
      have ha : a ∉ p.support := by
        intro ha
        exact hn (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
      simp [(mass_eq_zero _ _).mpr ha]
  exact ((mass_eq_zero _ _).mp hzero) hz

theorem entropy_thin {α : Type*} (q : ℝ) (hq hq1) (p : FiniteLaw α) :
    entropy (thin q hq hq1 p) = binaryEntropy q + q * entropy p := by
  rw [entropy_eq_sum_of_support_subset _ _ (support_thin_subset q hq hq1 p),
    sum_taggedSupport]
  simp only [mass_thin_none, mass_thin_some, Real.negMulLog_mul,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_mass, one_mul]
  unfold binaryEntropy entropy
  ring

theorem mass_map_thin {α β : Type*} (q : ℝ) (hq hq1) (p : FiniteLaw α)
    (f : Option α → β) (b : β) :
    (map f (thin q hq hq1 p)).mass b =
      ∑ z ∈ taggedSupport p, if f z = b then (thin q hq hq1 p).mass z else 0 := by
  rw [mass_map]
  apply Finset.sum_subset (support_thin_subset q hq hq1 p)
  intro z _ hz
  simp [(mass_eq_zero _ _).mpr hz]

theorem map_thin {α β : Type*} (q : ℝ) (hq hq1) (p : FiniteLaw α) (f : α → β) :
    map (Option.map f) (thin q hq hq1 p) = thin q hq hq1 (map f p) := by
  classical
  apply FiniteLaw.ext_mass
  intro b
  rw [mass_map_thin, sum_taggedSupport]
  cases b with
  | none => simp
  | some b =>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
      if_false, zero_add, mass_thin_some, mass_map]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    split_ifs <;> simp

def packOption {I : Type*} {α : I → Type*}
    (z : Option ((i : I) → α i)) (i : I) : Option (α i) :=
  z.map (fun x => x i)

theorem packOption_injective {I : Type*} [Nonempty I] {α : I → Type*} :
    Function.Injective (packOption (α := α)) := by
  intro a b he
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have h := congrFun he (Classical.choice (inferInstance : Nonempty I))
      simp [packOption] at h
  | some a =>
    cases b with
    | none =>
      have h := congrFun he (Classical.choice (inferInstance : Nonempty I))
      simp [packOption] at h
    | some b =>
      apply congrArg Option.some
      funext i
      exact Option.some.inj (congrFun he i)

/-- The single tag is shared by all four variables. -/
def commonTag {α : Variable → Type*} (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (p : FiniteLaw ((i : Variable) → α i)) :
    FiniteLaw ((i : Variable) → Option (α i)) :=
  map packOption (thin q hq hq1 p)

theorem entropyProfile_commonTag_nonempty {α : Variable → Type*}
    (q : ℝ) (hq hq1) (p : FiniteLaw ((i : Variable) → α i))
    (s : Coordinate) (hs : s.Nonempty) :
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

def dilutedProfile (q : ℝ) (x : Profile) : Profile := fun s =>
  if s.Nonempty then binaryEntropy q + q * x s else 0

theorem entropyProfile_commonTag {α : Variable → Type*} (q : ℝ) (hq hq1)
    (p : FiniteLaw ((i : Variable) → α i)) :
    entropyProfile (commonTag q hq hq1 p) = dilutedProfile q (entropyProfile p) := by
  funext s
  by_cases hs : s.Nonempty
  · simpa only [dilutedProfile, if_pos hs] using
      entropyProfile_commonTag_nonempty q hq hq1 p s hs
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [he, dilutedProfile]

theorem dilutedProfile_mem_entropic {x : Profile} (hx : x ∈ Entropic)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : dilutedProfile q x ∈ Entropic := by
  obtain ⟨p, rfl⟩ := hx
  rw [← entropyProfile_commonTag q hq hq1 p]
  exact entropyProfile_mem_entropic _

theorem continuous_dilutedProfile (q : ℝ) : Continuous (dilutedProfile q) := by
  apply continuous_pi
  intro s
  by_cases hs : s.Nonempty
  · simp only [dilutedProfile, if_pos hs]
    fun_prop
  · simpa only [dilutedProfile, if_neg hs] using
      (continuous_const : Continuous (fun _ : Profile => (0 : ℝ)))

theorem dilutedProfile_mem_almostEntropic {x : Profile} (hx : x ∈ AlmostEntropic)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) : dilutedProfile q x ∈ AlmostEntropic := by
  have hs : Entropic ⊆ dilutedProfile q ⁻¹' AlmostEntropic := by
    intro y hy
    exact entropic_subset_almostEntropic (dilutedProfile_mem_entropic hy q hq hq1)
  exact (closure_minimal hs
    (isClosed_almostEntropic.preimage (continuous_dilutedProfile q))) hx

end DiscreteEntropy
