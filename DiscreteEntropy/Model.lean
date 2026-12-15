/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Foundations.Entropy.ConditionalIdentities

/-! Four discrete random variables with arbitrary real probability weights.

The ambient space has all sixteen subset coordinates. The empty coordinate is
proved to vanish, and restriction to the fifteen nonempty coordinates loses no
information. Almost-entropic means precisely the topological closure of actual
entropy profiles; no cone or Shannon-inequality surrogate enters the definition.
-/
noncomputable section
open scoped BigOperators Classical

namespace DiscreteEntropy
open Foundations.Entropy
open Foundations.Entropy.FiniteLaw

abbrev Variable := Fin 4
abbrev Coordinate := Finset Variable
abbrev Profile := Coordinate → ℝ
abbrev NatTuple := Variable → ℕ
abbrev NonemptyCoordinate := {s : Coordinate // s.Nonempty}
abbrev Profile15 := NonemptyCoordinate → ℝ

/-- The actual joint marginal, with the same joint law for every coordinate. -/
def marginal {α : Variable → Type*} (p : FiniteLaw ((i : Variable) → α i))
    (s : Coordinate) : FiniteLaw ((i : s) → α i.val) :=
  map (fun x i => x i.val) p

def entropyProfile {α : Variable → Type*} (p : FiniteLaw ((i : Variable) → α i)) :
    Profile := fun s => entropy (marginal p s)

def Entropic : Set Profile := {x | ∃ p : FiniteLaw NatTuple, entropyProfile p = x}

def AlmostEntropic : Set Profile := closure Entropic

@[simp] theorem entropyProfile_nonneg {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) (s : Coordinate) :
    0 ≤ entropyProfile p s := entropy_nonneg _

@[simp] theorem entropyProfile_empty {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) : entropyProfile p ∅ = 0 := by
  have hc : (fun x : (i : Variable) → α i => fun i : (∅ : Coordinate) => x i.val) =
      (fun _ => (fun i : (∅ : Coordinate) => False.elim (Finset.notMem_empty _ i.property))) := by
    funext x i
    exact False.elim (Finset.notMem_empty _ i.property)
  simp [entropyProfile, marginal, hc]

@[simp] theorem entropyProfile_dirac {α : Variable → Type*}
    (a : (i : Variable) → α i) : entropyProfile (dirac a) = 0 := by
  funext s
  have he : marginal (dirac a) s = dirac (fun i : s => a i.val) := by
    apply FiniteLaw.ext
    exact PMF.pure_map _ _
  simp [entropyProfile, he]

theorem zero_mem_entropic : (0 : Profile) ∈ Entropic :=
  ⟨dirac (fun _ => 0), entropyProfile_dirac _⟩

theorem entropic_subset_almostEntropic : Entropic ⊆ AlmostEntropic := subset_closure

theorem zero_mem_almostEntropic : (0 : Profile) ∈ AlmostEntropic :=
  entropic_subset_almostEntropic zero_mem_entropic

theorem isClosed_almostEntropic : IsClosed AlmostEntropic := isClosed_closure

/-- Any continuous inequality extends from actual laws to their closure. -/
theorem valid_on_almostEntropic_iff (L : Profile → ℝ) (hL : Continuous L) :
    (∀ x ∈ AlmostEntropic, 0 ≤ L x) ↔ (∀ x ∈ Entropic, 0 ≤ L x) := by
  constructor
  · intro h x hx
    exact h x (entropic_subset_almostEntropic hx)
  · intro h x hx
    exact (closure_minimal h (isClosed_le continuous_const hL)) hx

theorem linear_valid_on_almostEntropic_iff (L : Profile →L[ℝ] ℝ) :
    (∀ x ∈ AlmostEntropic, 0 ≤ L x) ↔ (∀ x ∈ Entropic, 0 ≤ L x) :=
  valid_on_almostEntropic_iff L L.continuous

theorem almostEntropic_nonneg {x : Profile} (hx : x ∈ AlmostEntropic)
    (s : Coordinate) : 0 ≤ x s := by
  apply (valid_on_almostEntropic_iff (fun x => x s) (continuous_apply s)).mpr
    (fun y hy => ?_) x hx
  obtain ⟨p, rfl⟩ := hy
  exact entropyProfile_nonneg p s

theorem almostEntropic_empty {x : Profile} (hx : x ∈ AlmostEntropic) : x ∅ = 0 := by
  have hs : Entropic ⊆ {x : Profile | x ∅ = 0} := by
    rintro x ⟨p, rfl⟩
    exact entropyProfile_empty p
  exact (closure_minimal hs (isClosed_eq (continuous_apply ∅) continuous_const)) hx

/-- Linear functionals with arbitrary real coefficients on the subset coordinates. -/
def linearFunctional (a : Coordinate → ℝ) : Profile →L[ℝ] ℝ :=
  ∑ s : Coordinate, a s • ContinuousLinearMap.proj s

@[simp] theorem linearFunctional_apply (a : Coordinate → ℝ) (x : Profile) :
    linearFunctional a x = ∑ s : Coordinate, a s * x s := by
  simp [linearFunctional]

def restrict15 (x : Profile) : Profile15 := fun s => x s.val

def extend15 (x : Profile15) : Profile := fun s =>
  if h : s.Nonempty then x ⟨s, h⟩ else 0

@[simp] theorem restrict15_extend15 (x : Profile15) : restrict15 (extend15 x) = x := by
  funext s
  simp [restrict15, extend15, s.property]

theorem extend15_restrict15 (x : Profile) (hx : x ∅ = 0) :
    extend15 (restrict15 x) = x := by
  funext s
  by_cases hs : s.Nonempty
  · simp [extend15, restrict15, hs]
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [extend15, he, hx]

theorem extend15_restrict15_almostEntropic {x : Profile} (hx : x ∈ AlmostEntropic) :
    extend15 (restrict15 x) = x := extend15_restrict15 x (almostEntropic_empty hx)

theorem card_coordinate : Fintype.card Coordinate = 16 := by decide
theorem card_nonemptyCoordinate : Fintype.card NonemptyCoordinate = 15 := by decide

/-- Relabelling observed values injectively preserves every marginal entropy. -/
theorem entropyProfile_map_injOn {α β : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) (f : (i : Variable) → α i → β i)
    (hf : ∀ i, Set.InjOn (f i) (p.support.image (fun x => x i) : Set (α i))) :
    entropyProfile (map (fun x i => f i (x i)) p) = entropyProfile p := by
  classical
  funext s
  have hm : marginal (map (fun x i => f i (x i)) p) s =
      map (fun x i => f i.val (x i)) (marginal p s) := by
    simp [marginal, Function.comp_def]
  change entropy _ = entropy _
  rw [hm]
  apply entropy_map_of_injOn
  intro x hx y hy he
  rw [marginal, support_map] at hx hy
  simp only [Finset.mem_coe, Finset.mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  funext i
  apply hf i.val (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  exact congrFun he i

def observedValues {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) (i : Variable) : Finset (α i) :=
  p.support.image (fun x => x i)

/-- Only observed values need labels, so even an infinite ambient alphabet is allowed. -/
def encodeObserved {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) (i : Variable) (a : α i) : ℕ :=
  if ha : a ∈ observedValues p i then
    ((observedValues p i).equivFin ⟨a, ha⟩).val else 0

theorem encodeObserved_injOn {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) (i : Variable) :
    Set.InjOn (encodeObserved p i) (observedValues p i : Set (α i)) := by
  intro a ha b hb he
  simp only [Finset.mem_coe] at ha hb
  simp only [encodeObserved, dif_pos ha, dif_pos hb] at he
  have h := (observedValues p i).equivFin.injective (Fin.ext he)
  exact congrArg Subtype.val h

/-- Every finite-support law over arbitrary alphabets is represented literally
by a finite-support law on natural-valued tuples. No rational approximation is used. -/
theorem entropyProfile_mem_entropic {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) : entropyProfile p ∈ Entropic := by
  refine ⟨map (fun x i => encodeObserved p i (x i)) p, ?_⟩
  exact entropyProfile_map_injOn p (encodeObserved p) (encodeObserved_injOn p)

/-- A joint source and four observables are also covered, with arbitrary alphabets. -/
theorem observableProfile_mem_entropic {Ω : Type*} {α : Variable → Type*}
    (p : FiniteLaw Ω) (X : (i : Variable) → Ω → α i) :
    entropyProfile (map (fun ω i => X i ω) p) ∈ Entropic :=
  entropyProfile_mem_entropic _

theorem entropyProfile_mono {α : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) {s t : Coordinate} (hst : s ⊆ t) :
    entropyProfile p s ≤ entropyProfile p t := by
  let restrict : ((i : t) → α i.val) → ((i : s) → α i.val) :=
    fun x i => x ⟨i.val, hst i.property⟩
  have he : marginal p s = map restrict (marginal p t) := by
    simp [marginal, restrict, Function.comp_def]
  change entropy _ ≤ entropy _
  rw [he]
  exact entropy_map_le _ _

theorem almostEntropic_mono {x : Profile} (hx : x ∈ AlmostEntropic)
    {s t : Coordinate} (hst : s ⊆ t) : x s ≤ x t := by
  have hc : Continuous (fun x : Profile => x t - x s) :=
    (continuous_apply t).sub (continuous_apply s)
  have h : 0 ≤ x t - x s := (valid_on_almostEntropic_iff _ hc).mpr (by
    rintro y ⟨p, rfl⟩
    exact sub_nonneg.mpr (entropyProfile_mono p hst)) x hx
  exact sub_nonneg.mp h

def coordinate15Equiv : NonemptyCoordinate ≃ Fin 15 :=
  Fintype.equivFinOfCardEq card_nonemptyCoordinate

theorem continuous_restrict15 : Continuous restrict15 :=
  continuous_pi fun s => continuous_apply s.val

theorem continuous_extend15 : Continuous extend15 := by
  apply continuous_pi
  intro s
  by_cases hs : s.Nonempty
  · simpa [extend15, hs] using (continuous_apply (⟨s, hs⟩ : NonemptyCoordinate))
  · simpa [extend15, hs] using (continuous_const : Continuous (fun _ : Profile15 => (0 : ℝ)))

def Entropic15 : Set Profile15 := restrict15 '' Entropic
def AlmostEntropic15 : Set Profile15 := closure Entropic15

/-- The sixteen-coordinate model and the usual fifteen-coordinate closure agree. -/
theorem extend15_mem_almostEntropic_iff (x : Profile15) :
    extend15 x ∈ AlmostEntropic ↔ x ∈ AlmostEntropic15 := by
  constructor
  · intro hx
    have h := image_closure_subset_closure_image continuous_restrict15
      (⟨extend15 x, hx, rfl⟩ : restrict15 (extend15 x) ∈ restrict15 '' closure Entropic)
    simpa only [AlmostEntropic15, Entropic15, restrict15_extend15] using h
  · intro hx
    have hs : Entropic15 ⊆ extend15 ⁻¹' AlmostEntropic := by
      rintro y ⟨z, hz, rfl⟩
      have hz' := entropic_subset_almostEntropic hz
      change extend15 (restrict15 z) ∈ AlmostEntropic
      rw [extend15_restrict15_almostEntropic hz']
      exact hz'
    exact (closure_minimal hs (isClosed_almostEntropic.preimage continuous_extend15)) hx

theorem restrict15_mem_almostEntropic_iff {x : Profile} (hx : x ∅ = 0) :
    restrict15 x ∈ AlmostEntropic15 ↔ x ∈ AlmostEntropic := by
  rw [← extend15_mem_almostEntropic_iff, extend15_restrict15 x hx]

end DiscreteEntropy
