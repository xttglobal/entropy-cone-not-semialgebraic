/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.Thinning
import DiscreteEntropy.Products
import DiscreteEntropy.RSUniformEdges
import DiscreteEntropy.GMMConeUpper
import Mathlib.Topology.Order.IntermediateValue

/-! Exact adjustment of principal mutual information on actual finite laws.
All four variables receive the same independent finite source. -/
noncomputable section
open scoped Classical
open Foundations.Entropy Foundations.Entropy.FiniteLaw
namespace DiscreteEntropy.Stability

/-- The four individual conditional-information errors, in manuscript order. -/
def errorAt (i : Fin 4) : (Fin 15 → ℝ) →L[ℝ] ℝ :=
  ![conditionalMutualInformation {2} {0} {1},
    conditionalMutualInformation {2} {1} {0},
    conditionalMutualInformation {3} {0} {1},
    conditionalMutualInformation {3} {1} {0}] i

/-- Arbitrary nonnegative real entropy is attained by an actual finite law.
No limiting entropy vector or conic scaling is used. -/
theorem exists_entropy (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ (α : Type) (p : FiniteLaw α), entropy p = τ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp τ)
  let p := RSUniform.flat (Fin (n+1))
  have hp : entropy p = Real.log ((n+1 : ℕ) : ℝ) := by
    simp [p,RSUniform.flat_entropy]
  have hlarge : τ ≤ entropy p := by
    rw [hp,← Real.log_exp τ]
    apply Real.log_le_log (Real.exp_pos τ)
    push_cast
    linarith only [hn]
  let f : ℝ → ℝ := fun q => binaryEntropy q+q*entropy p
  have hf : Continuous f := continuous_binaryEntropy.add (continuous_id.mul continuous_const)
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = entropy p := by simp [f,binaryEntropy]
  have hmem : τ ∈ Set.Icc (f 0) (f 1) := by rw [h0,h1]; exact ⟨hτ,hlarge⟩
  obtain ⟨q,hq,heq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hf.continuousOn hmem
  exact ⟨Option (Fin (n+1)),thin q hq.1 hq.2 p,(entropy_thin q hq.1 hq.2 p).trans heq⟩

def commonLaw {α : Type*} (p : FiniteLaw α) : FiniteLaw (Fin 4 → α) :=
  map (fun u _ => u) p

theorem commonLaw_profile {α : Type*} (p : FiniteLaw α) :
    encode15 (entropyProfile (commonLaw p)) = fun _ => entropy p := by
  ext i
  let s := coordinate15Equiv.symm i
  obtain ⟨j,hj⟩ := s.property
  simp only [encode15,entropyProfile,marginal,commonLaw,map_comp,Function.comp_def]
  apply entropy_map_of_injective
  intro u v huv
  exact congrFun huv (⟨j,hj⟩ : s.val)

def sharedPadding {α : Fin 4 → Type*} {β : Type*}
    (p : FiniteLaw ((i : Fin 4) → α i)) (w : FiniteLaw β) :
    FiniteLaw ((i : Fin 4) → α i × β) := independentJoint p (commonLaw w)

theorem sharedPadding_profile {α : Fin 4 → Type*} {β : Type*}
    (p : FiniteLaw ((i : Fin 4) → α i)) (w : FiniteLaw β) :
    encode15 (entropyProfile (sharedPadding p w)) =
      encode15 (entropyProfile p)+(fun _ => entropy w) := by
  rw [sharedPadding,entropyProfile_independentJoint]
  change encode15 (entropyProfile p)+encode15 (entropyProfile (commonLaw w)) = _
  rw [commonLaw_profile]

theorem constant_scores (c : ℝ) :
    (∀ i, errorAt i (fun _ => c) = 0) ∧
    deficit (fun _ => c) = 0 ∧ GMMCone.principal (fun _ => c) = c := by
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;>
      norm_num [errorAt,conditionalMutualInformation,entropyCoordinate,decode15,extend15]
  · norm_num [deficit,mutualInformation,conditionalMutualInformation,
      entropyCoordinate,decode15,extend15]
  · norm_num [GMMCone.principal,mutualInformation,entropyCoordinate,decode15,extend15]

/-- Exact simultaneous score preservation, with the principal increased by H(W). -/
theorem sharedPadding_scores {α : Fin 4 → Type*} {β : Type*}
    (p : FiniteLaw ((i : Fin 4) → α i)) (w : FiniteLaw β) :
    let h := encode15 (entropyProfile p)
    let g := encode15 (entropyProfile (sharedPadding p w))
    (∀ i, errorAt i g = errorAt i h) ∧ deficit g = deficit h ∧
      GMMCone.principal g = GMMCone.principal h+entropy w := by
  dsimp only
  rw [sharedPadding_profile]
  simp [map_add,(constant_scores (entropy w)).1,
    (constant_scores (entropy w)).2.1,(constant_scores (entropy w)).2.2,add_zero]

/-- Every prescribed increase of principal mutual information is attainable
by one actual finite law, preserving all individual errors and the deficit. -/
theorem exists_principal_adjustment {α : Fin 4 → Type}
    (p : FiniteLaw ((i : Fin 4) → α i)) (M : ℝ)
    (hM : GMMCone.principal (encode15 (entropyProfile p)) ≤ M) :
    ∃ (β : Fin 4 → Type) (q : FiniteLaw ((i : Fin 4) → β i)),
      (∀ i, errorAt i (encode15 (entropyProfile q)) =
        errorAt i (encode15 (entropyProfile p))) ∧
      deficit (encode15 (entropyProfile q)) = deficit (encode15 (entropyProfile p)) ∧
      GMMCone.principal (encode15 (entropyProfile q)) = M := by
  obtain ⟨γ,w,hw⟩ := exists_entropy (M-GMMCone.principal (encode15 (entropyProfile p)))
    (sub_nonneg.mpr hM)
  obtain ⟨he,hD,hP⟩ := sharedPadding_scores p w
  refine ⟨fun i => α i × γ,sharedPadding p w,he,hD,?_⟩
  rw [hP,hw]
  ring

end DiscreteEntropy.Stability
