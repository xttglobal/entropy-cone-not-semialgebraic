/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.Shannon
import DiscreteEntropy.Cone
import Entropy.SemialgebraicProjectionProof
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial

/-! Literal fifteen-coordinate almost-entropic set and the Ingleton functional.
All coefficients below act on actual entropy profiles, with no Gaussian law
or restricted alphabet in the definition.
-/
namespace DiscreteEntropy
noncomputable section
open scoped BigOperators
open Set Filter Topology Matrix
open Foundations.Entropy

def encode15 (h : Profile) : Fin 15 → ℝ :=
  fun i => h (coordinate15Equiv.symm i).val

def decode15 (h : Fin 15 → ℝ) : Profile :=
  extend15 (fun s => h (coordinate15Equiv s))

def EntropicFin15 : Set (Fin 15 → ℝ) := encode15 '' Entropic

/-- The actual closed four-variable almost-entropic set in R^15. -/
def AlmostEntropicCone : Set (Fin 15 → ℝ) := closure EntropicFin15

theorem continuous_encode15 : Continuous encode15 :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_decode15 : Continuous decode15 :=
  continuous_extend15.comp (continuous_pi fun _ => continuous_apply _)

@[simp] theorem encode15_decode15 (h : Fin 15 → ℝ) : encode15 (decode15 h) = h := by
  funext i
  simp [encode15, decode15, extend15, (coordinate15Equiv.symm i).property]

theorem decode15_encode15 {h : Profile} (hh : h ∅ = 0) : decode15 (encode15 h) = h := by
  have he : (fun s : NonemptyCoordinate => encode15 h (coordinate15Equiv s)) = restrict15 h := by
    funext s
    simp [encode15, restrict15]
  rw [decode15, he, extend15_restrict15 h hh]

theorem decode15_mem_iff (h : Fin 15 → ℝ) :
    decode15 h ∈ AlmostEntropic ↔ h ∈ AlmostEntropicCone := by
  constructor
  · intro hh
    have he := image_closure_subset_closure_image continuous_encode15
      (⟨decode15 h, hh, rfl⟩ : encode15 (decode15 h) ∈ encode15 '' closure Entropic)
    simpa only [encode15_decode15, EntropicFin15, AlmostEntropicCone] using he
  · intro hh
    apply (closure_minimal (s := EntropicFin15)
      (t := decode15 ⁻¹' AlmostEntropic) ?_
      (isClosed_almostEntropic.preimage continuous_decode15)) hh
    rintro x ⟨y, hy, rfl⟩
    have ha := entropic_subset_almostEntropic hy
    change decode15 (encode15 y) ∈ AlmostEntropic
    rw [decode15_encode15 (almostEntropic_empty ha)]
    exact ha

@[simp] theorem decode15_add (x y : Fin 15 → ℝ) :
    decode15 (x + y) = decode15 x + decode15 y := by
  funext s
  by_cases hs : s.Nonempty <;> simp [decode15, extend15, hs]

@[simp] theorem decode15_smul (c : ℝ) (x : Fin 15 → ℝ) :
    decode15 (c • x) = c • decode15 x := by
  funext s
  by_cases hs : s.Nonempty <;> simp [decode15, extend15, hs]

theorem isClosed_almostEntropicCone : IsClosed AlmostEntropicCone := isClosed_closure

theorem almostEntropicCone_add {x y : Fin 15 → ℝ}
    (hx : x ∈ AlmostEntropicCone) (hy : y ∈ AlmostEntropicCone) :
    x + y ∈ AlmostEntropicCone := by
  rw [← decode15_mem_iff, decode15_add]
  exact almostEntropic_add ((decode15_mem_iff x).mpr hx) ((decode15_mem_iff y).mpr hy)

theorem almostEntropicCone_smul {x : Fin 15 → ℝ}
    (hx : x ∈ AlmostEntropicCone) {c : ℝ} (hc : 0 ≤ c) :
    c • x ∈ AlmostEntropicCone := by
  rw [← decode15_mem_iff, decode15_smul]
  exact almostEntropic_real_smul ((decode15_mem_iff x).mpr hx) hc

theorem convex_almostEntropicCone : Convex ℝ AlmostEntropicCone := by
  intro x hx y hy a b ha hb _
  exact almostEntropicCone_add (almostEntropicCone_smul hx ha) (almostEntropicCone_smul hy hb)

theorem valid_on_cone_iff (L : (Fin 15 → ℝ) →L[ℝ] ℝ) :
    (∀ h ∈ AlmostEntropicCone, 0 ≤ L h) ↔
      ∀ p : FiniteLaw NatTuple, 0 ≤ L (encode15 (entropyProfile p)) := by
  constructor
  · intro hh p
    exact hh _ (subset_closure ⟨entropyProfile p, ⟨p, rfl⟩, rfl⟩)
  · intro hh h hm
    apply (closure_minimal (t := {x | 0 ≤ L x}) ?_
      (isClosed_le continuous_const L.continuous)) hm
    rintro x ⟨y, ⟨p, rfl⟩, rfl⟩
    exact hh p

def entropyCoordinate (s : Coordinate) : (Fin 15 → ℝ) →L[ℝ] ℝ :=
  if hs : s.Nonempty then ContinuousLinearMap.proj (coordinate15Equiv ⟨s, hs⟩) else 0

@[simp] theorem entropyCoordinate_apply (s : Coordinate) (h : Fin 15 → ℝ) :
    entropyCoordinate s h = decode15 h s := by
  classical
  by_cases hs : s.Nonempty <;> simp [entropyCoordinate, decode15, extend15, hs]

def mutualInformation (s t : Coordinate) : (Fin 15 → ℝ) →L[ℝ] ℝ :=
  entropyCoordinate s + entropyCoordinate t - entropyCoordinate (s ∪ t)

def conditionalMutualInformation (s t u : Coordinate) : (Fin 15 → ℝ) →L[ℝ] ℝ :=
  entropyCoordinate (s ∪ u) + entropyCoordinate (t ∪ u) - entropyCoordinate u -
    entropyCoordinate (s ∪ t ∪ u)

/-- Variable ordering is X=0, Y=1, A=2, B=3. -/
def deficit : (Fin 15 → ℝ) →L[ℝ] ℝ :=
  mutualInformation {0} {1} - conditionalMutualInformation {0} {1} {2} -
    conditionalMutualInformation {0} {1} {3} - mutualInformation {2} {3}

def penaltyA : (Fin 15 → ℝ) →L[ℝ] ℝ :=
  conditionalMutualInformation {2} {0} {1} + conditionalMutualInformation {2} {1} {0}

def penaltyB : (Fin 15 → ℝ) →L[ℝ] ℝ :=
  conditionalMutualInformation {3} {0} {1} + conditionalMutualInformation {3} {1} {0}

def penaltyFunctional (p q : ℝ) : (Fin 15 → ℝ) →L[ℝ] ℝ :=
  -deficit + p • penaltyA + q • penaltyB

@[simp] theorem penaltyFunctional_apply (p q : ℝ) (h : Fin 15 → ℝ) :
    penaltyFunctional p q h = -deficit h + p * penaltyA h + q * penaltyB h := by
  simp [penaltyFunctional]

/-- Universal finite discrete validity; real probabilities and arbitrary finite supports. -/
def DiscreteValid (p q : ℝ) : Prop :=
  ∀ law : FiniteLaw NatTuple, 0 ≤ penaltyFunctional p q (encode15 (entropyProfile law))

theorem discreteValid_iff (p q : ℝ) :
    DiscreteValid p q ↔ ∀ h ∈ AlmostEntropicCone,
      deficit h ≤ p * penaltyA h + q * penaltyB h := by
  rw [DiscreteValid, ← valid_on_cone_iff]
  simp only [penaltyFunctional_apply]
  constructor <;> intro h x hx <;> have hh := h x hx <;> linarith

theorem discreteValid_arbitrary_alphabet {p q : ℝ} (h : DiscreteValid p q)
    {α : Variable → Type*} (law : FiniteLaw ((i : Variable) → α i)) :
    0 ≤ penaltyFunctional p q (encode15 (entropyProfile law)) := by
  obtain ⟨recoded, he⟩ := entropyProfile_mem_entropic law
  rw [← he]
  exact h recoded

def coefficients {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) : Fin n → ℝ :=
  fun i => L (Pi.single i 1)

theorem coefficients_dot {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (h : Fin n → ℝ) :
    coefficients L ⬝ᵥ h = L h := by
  classical
  have he : h = ∑ i : Fin n, h i • Pi.single i (1 : ℝ) := pi_eq_sum_univ' h
  conv_rhs => rw [he]
  simp [coefficients, dotProduct, mul_comm]

theorem conditionalMutualInformation_nonneg {h : Fin 15 → ℝ}
    (hh : h ∈ AlmostEntropicCone) (s t u : Coordinate) :
    0 ≤ conditionalMutualInformation s t u h := by
  have hd := almostEntropic_conditionalMutualInfo_nonneg ((decode15_mem_iff h).mpr hh) s t u
  simpa [conditionalMutualInfo, conditionalMutualInformation] using hd

theorem penaltyA_nonneg {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone) :
    0 ≤ penaltyA h := by
  exact add_nonneg (conditionalMutualInformation_nonneg hh {2} {0} {1})
    (conditionalMutualInformation_nonneg hh {2} {1} {0})

theorem penaltyB_nonneg {h : Fin 15 → ℝ} (hh : h ∈ AlmostEntropicCone) :
    0 ≤ penaltyB h := by
  exact add_nonneg (conditionalMutualInformation_nonneg hh {3} {0} {1})
    (conditionalMutualInformation_nonneg hh {3} {1} {0})

end
end DiscreteEntropy
