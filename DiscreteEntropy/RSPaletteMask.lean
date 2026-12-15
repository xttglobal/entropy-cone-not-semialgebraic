/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

/-! Palette observations for the actual RS parity-mask construction.
This module proves finite recovery facts, not universal stability by itself. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000
open scoped BigOperators Classical
namespace DiscreteEntropy.RSPalette

abbrev Bit := ZMod 2
abbrev Mask (Z : Type) := Z → Bit
abbrev Readout (Z : Type) := Mask Z × Bit

variable {Z : Type}

def read (s : Finset Z) (g : Mask Z) : Readout Z :=
  (fun z => if z ∈ s then 0 else g z, ∑ z ∈ s, g z)

theorem read_add (s : Finset Z) (g h : Mask Z) :
    read s (g+h)=read s g+read s h := by
  apply Prod.ext
  · funext z
    by_cases hz : z ∈ s <;> simp [read,hz]
  · simp [read,Finset.sum_add_distrib]

theorem read_single (s : Finset Z) (z : Z) (hz : z ∈ s) :
    read s (Pi.single z (1 : Bit))=(0,1) := by
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ s
    · simp [read,hi]
    · have hne : i ≠ z := fun h => hi (h ▸ hz)
      simp [read,hi,Pi.single_apply,hne]
  · simp [read,Pi.single_apply,Finset.sum_ite_eq',hz]

theorem read_flip (s : Finset Z) (z : Z) (hz : z ∈ s) (g : Mask Z) :
    read s (g+Pi.single z 1)=read s g+(0,1) := by
  rw [read_add,read_single s z hz]

theorem single_injective : Function.Injective (fun z : Z => Pi.single z (1 : Bit)) := by
  intro z t h
  by_contra hne
  have hh := congrFun h z
  simp [hne] at hh

theorem read_joint_injective (s t : Finset Z) (z : Z)
    (hst : s ∩ t={z}) :
    Function.Injective (fun g : Mask Z => (read s g,read t g)) := by
  intro g h hh
  have hs := congrArg Prod.fst hh
  have ht := congrArg Prod.snd hh
  have hout (i : Z) (hi : i ≠ z) : g i=h i := by
    by_cases his : i ∈ s
    · have hit : i ∉ t := by
        intro hit
        have hm : i ∈ s ∩ t := Finset.mem_inter.mpr ⟨his,hit⟩
        rw [hst] at hm
        exact hi (Finset.mem_singleton.mp hm)
      have hv := congrFun (congrArg Prod.fst ht) i
      simpa [read,hit] using hv
    · have hv := congrFun (congrArg Prod.fst hs) i
      simpa [read,his] using hv
  have hz : z ∈ s := by
    have hm : z ∈ s ∩ t := by rw [hst]; simp
    exact (Finset.mem_inter.mp hm).1
  have hp : (∑ i ∈ s, g i)=(∑ i ∈ s, h i) := congrArg Prod.snd hs
  have he : (∑ i ∈ s.erase z, g i)=(∑ i ∈ s.erase z, h i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hout i (Finset.mem_erase.mp hi).1
  have hzv : g z=h z := by
    have hsum : (∑ i ∈ s.erase z, g i)+g z=(∑ i ∈ s.erase z, h i)+h z := by
      rw [Finset.sum_erase_add s g hz,Finset.sum_erase_add s h hz]
      exact hp
    rw [he] at hsum
    exact add_left_cancel hsum
  funext i
  by_cases hi : i=z
  · simpa [hi] using hzv
  · exact hout i hi

end DiscreteEntropy.RSPalette
