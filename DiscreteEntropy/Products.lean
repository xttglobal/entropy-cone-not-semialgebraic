/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.Model

/-! Independent products prove additivity and natural scaling in the actual
almost-entropic set. Real scaling is not assumed or proved here. -/
noncomputable section
open scoped BigOperators Classical

namespace DiscreteEntropy
open Foundations.Entropy
open Foundations.Entropy.FiniteLaw

theorem map_product {A B C D : Type*} (p : FiniteLaw A) (q : FiniteLaw B)
    (f : A → C) (g : B → D) :
    map (fun z => (f z.1, g z.2)) (prod p q) = prod (map f p) (map g q) := by
  classical
  apply FiniteLaw.ext_mass
  rintro ⟨c, d⟩
  simp only [mass_map, support_prod, Finset.sum_product, mass_prod]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hfa : f a = c <;> by_cases hgb : g b = d <;>
    simp [Prod.mk.injEq, hfa, hgb]

/-- Independent laws, with the pair of values placed in each variable. -/
def independentJoint {α β : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) (q : FiniteLaw ((i : Variable) → β i)) :
    FiniteLaw ((i : Variable) → α i × β i) :=
  map (fun z i => (z.1 i, z.2 i)) (prod p q)

theorem entropyProfile_independentJoint {α β : Variable → Type*}
    (p : FiniteLaw ((i : Variable) → α i)) (q : FiniteLaw ((i : Variable) → β i)) :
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

theorem entropic_add {x y : Profile} (hx : x ∈ Entropic) (hy : y ∈ Entropic) :
    x + y ∈ Entropic := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  rw [← entropyProfile_independentJoint]
  exact entropyProfile_mem_entropic _

theorem entropic_nsmul {x : Profile} (hx : x ∈ Entropic) (n : ℕ) :
    n • x ∈ Entropic := by
  induction n with
  | zero => simpa using zero_mem_entropic
  | succ n ih => simpa only [succ_nsmul] using entropic_add ih hx

theorem almostEntropic_add_entropic {x y : Profile}
    (hx : x ∈ AlmostEntropic) (hy : y ∈ Entropic) : x + y ∈ AlmostEntropic := by
  have hs : Entropic ⊆ (fun z : Profile => z + y) ⁻¹' AlmostEntropic := by
    intro z hz
    exact entropic_subset_almostEntropic (entropic_add hz hy)
  exact (closure_minimal hs
    (isClosed_almostEntropic.preimage (continuous_id.add continuous_const))) hx

theorem almostEntropic_add {x y : Profile}
    (hx : x ∈ AlmostEntropic) (hy : y ∈ AlmostEntropic) : x + y ∈ AlmostEntropic := by
  have hs : Entropic ⊆ (fun z : Profile => x + z) ⁻¹' AlmostEntropic := by
    intro z hz
    exact almostEntropic_add_entropic hx hz
  exact (closure_minimal hs
    (isClosed_almostEntropic.preimage (continuous_const.add continuous_id))) hy

theorem almostEntropic_nsmul {x : Profile} (hx : x ∈ AlmostEntropic) (n : ℕ) :
    n • x ∈ AlmostEntropic := by
  induction n with
  | zero => simpa using zero_mem_almostEntropic
  | succ n ih => simpa only [succ_nsmul] using almostEntropic_add ih hx

theorem almostEntropic_nat_real_smul {x : Profile} (hx : x ∈ AlmostEntropic) (n : ℕ) :
    (n : ℝ) • x ∈ AlmostEntropic := by
  simpa only [Nat.cast_smul_eq_nsmul] using almostEntropic_nsmul hx n

/-- This is an additive submonoid, without a claim about arbitrary real scaling. -/
def entropicAddSubmonoid : AddSubmonoid Profile where
  carrier := Entropic
  zero_mem' := zero_mem_entropic
  add_mem' := entropic_add

def almostEntropicAddSubmonoid : AddSubmonoid Profile where
  carrier := AlmostEntropic
  zero_mem' := zero_mem_almostEntropic
  add_mem' := almostEntropic_add

end DiscreteEntropy
