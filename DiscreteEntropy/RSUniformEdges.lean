/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSCyclicIncidence
import DiscreteEntropy.Products
import Mathlib.Tactic

/-! Literal uniform cyclic edge laws and the four needed source entropies. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical
namespace DiscreteEntropy.RSUniform
open Foundations.Entropy Foundations.Entropy.FiniteLaw RSCyclic

def flat (A : Type) [Fintype A] [Nonempty A] : FiniteLaw A :=
  uniform Finset.univ Finset.univ_nonempty

theorem flat_map {A : Type} [Fintype A] [Nonempty A] (f : A → A)
    (hf : Function.Bijective f) : map f (flat A)=flat A := by
  apply ext_mass
  intro b
  obtain ⟨a,rfl⟩ := hf.2 b
  have hm := mass_map_of_injOn f (flat A) hf.1.injOn
    (show a ∈ (flat A).support by simp [flat])
  simpa [flat] using hm

theorem flat_prod (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    flat (A × B)=prod (flat A) (flat B) := by
  apply ext_mass
  rintro ⟨a,b⟩
  simp [flat,mass_prod,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,mul_comm]

theorem flat_entropy (A : Type) [Fintype A] [Nonempty A] :
    entropy (flat A)=Real.log (Fintype.card A : ℝ) := by simp [flat]

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem map_x (R : Finset G) [Nonempty {r // r ∈ R}] :
    map (x R) (flat (Edge R))=flat G := by
  change fst (flat (G × {r // r ∈ R}))=flat G
  rw [flat_prod,fst_prod]

theorem map_y (R : Finset G) [Nonempty {r // r ∈ R}] :
    map (y R) (flat (Edge R))=flat G := by
  let f : Edge R → Edge R := fun e => (e.1-e.2.val,e.2)
  have hi : Function.Injective f := by
    intro a b h
    have hr := congrArg (fun q : Edge R => q.2) h
    change a.2=b.2 at hr
    have ha : a.1-a.2.val=b.1-b.2.val := congrArg (fun q : Edge R => q.1) h
    rw [hr] at ha
    exact Prod.ext (sub_left_injective ha) hr
  have hm := flat_map f ⟨hi,Finite.surjective_of_injective hi⟩
  calc
    _=map (x R) (map f (flat (Edge R))) := by rw [map_comp]; rfl
    _=map (x R) (flat (Edge R)) := by rw [hm]
    _=_ := map_x R

theorem map_z (R : Finset G) [Nonempty {r // r ∈ R}]
    (hd : Function.Injective (fun a : G => a+a)) :
    map (z R) (flat (Edge R))=flat G := by
  let f : Edge R → Edge R := fun e => (e.1+e.1-e.2.val,e.2)
  have hi : Function.Injective f := by
    intro a b h
    have hr := congrArg (fun q : Edge R => q.2) h
    change a.2=b.2 at hr
    have ha : a.1+a.1-a.2.val=b.1+b.1-b.2.val := congrArg (fun q : Edge R => q.1) h
    rw [hr] at ha
    exact Prod.ext (hd (sub_left_injective ha)) hr
  have hm := flat_map f ⟨hi,Finite.surjective_of_injective hi⟩
  calc
    _=map (x R) (map f (flat (Edge R))) := by rw [map_comp]; rfl
    _=map (x R) (flat (Edge R)) := by rw [hm]
    _=_ := map_x R

theorem edge_entropy (R : Finset G) [Nonempty {r // r ∈ R}] :
    entropy (flat (Edge R))=Real.log (Fintype.card G : ℝ)+Real.log (R.card : ℝ) := by
  rw [flat_prod,entropy_prod,flat_entropy,flat_entropy]
  simp

end DiscreteEntropy.RSUniform
