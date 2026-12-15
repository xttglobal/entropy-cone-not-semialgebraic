/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSPaletteEntropy
import DiscreteEntropy.FiniteCommonPadding
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-! Localized colors and a large progression-free offset sphere.
All observations below are literal finite random variables. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators
namespace DiscreteEntropy.LocalizedSphere
open Foundations.Entropy Foundations.Entropy.FiniteLaw RSPalette RSUniform

local instance (d b : ℕ) : DecidableEq (Fin d → Fin b) := Classical.decEq _
local instance (d : ℕ) : DecidableEq (Fin d → ℕ) := Classical.decEq _

variable {d m b : ℕ} (R : Finset (Fin d → ℕ))
  (hR : R ⊆ Behrend.box d m)

abbrev Color (d b : ℕ) := Fin d → Fin b
abbrev Endpoint (d m b : ℕ) := Fin d → Fin (m+b)
abbrev Edge (R : Finset (Fin d → ℕ)) (b : ℕ) := Color d b × {r // r ∈ R}

def x (e : Edge R b) : Endpoint d m b := fun i =>
  ⟨(e.1 i).val+e.2.val i, by
    have hr := Behrend.mem_box.mp (hR e.2.property) i
    have hz := (e.1 i).isLt
    omega⟩

def y (e : Edge R b) : Endpoint d m b := fun i =>
  ⟨(e.1 i).val+(m-1-e.2.val i), by
    have hr := Behrend.mem_box.mp (hR e.2.property) i
    have hz := (e.1 i).isLt
    omega⟩

theorem xy_injective : Function.Injective (fun e : Edge R b => (x R hR e,y R hR e)) := by
  intro e f h
  have hx (i : Fin d) := congrArg (fun w => ((w.1 : Endpoint d m b) i).val) h
  have hy (i : Fin d) := congrArg (fun w => ((w.2 : Endpoint d m b) i).val) h
  have hz : e.1=f.1 := by
    funext i
    apply Fin.ext
    have hr := Behrend.mem_box.mp (hR e.2.property) i
    have hs := Behrend.mem_box.mp (hR f.2.property) i
    have hx' := hx i
    have hy' := hy i
    dsimp [x,y] at hx' hy'
    omega
  apply Prod.ext hz
  apply Subtype.ext
  funext i
  have hh := hx i
  dsimp [x] at hh
  rw [hz] at hh
  omega

theorem xz_injective : Function.Injective (fun e : Edge R b => (x R hR e,e.1)) := by
  intro e f h
  have hz : e.1=f.1 := congrArg Prod.snd h
  apply Prod.ext hz
  apply Subtype.ext
  funext i
  have hh := congrArg (fun w => ((w.1 : Endpoint d m b) i).val) h
  dsimp [x] at hh
  rw [hz] at hh
  omega

theorem yz_injective : Function.Injective (fun e : Edge R b => (y R hR e,e.1)) := by
  intro e f h
  have hz : e.1=f.1 := congrArg Prod.snd h
  apply Prod.ext hz
  apply Subtype.ext
  funext i
  have hh := congrArg (fun w => ((w.1 : Endpoint d m b) i).val) h
  have hr := Behrend.mem_box.mp (hR e.2.property) i
  have hs := Behrend.mem_box.mp (hR f.2.property) i
  dsimp [y] at hh
  rw [hz] at hh
  omega

theorem palette_inter (hf : ThreeAPFree (R : Set (Fin d → ℕ))) (e : Edge R b) :
    leftPalette (x R hR) Prod.fst (x R hR e) ∩
      leftPalette (y R hR) Prod.fst (y R hR e) = {e.1} := by
  ext c
  constructor
  · intro hc
    obtain ⟨f,hfmem,hfc⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).1
    obtain ⟨g,hgmem,hgc⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).2
    have hfx := (Finset.mem_filter.mp hfmem).2
    have hgy := (Finset.mem_filter.mp hgmem).2
    have hfg : f.1=g.1 := hfc.trans hgc.symm
    have hap : f.2.val+g.2.val=e.2.val+e.2.val := by
      funext i
      have hx := congrArg (fun w : Endpoint d m b => (w i).val) hfx
      have hy := congrArg (fun w : Endpoint d m b => (w i).val) hgy
      have hr := Behrend.mem_box.mp (hR e.2.property) i
      have hg := Behrend.mem_box.mp (hR g.2.property) i
      dsimp [x,y] at hx hy
      rw [hfg] at hx
      change f.2.val i+g.2.val i=e.2.val i+e.2.val i
      omega
    have hfe := hf f.2.property e.2.property g.2.property hap
    have hce : c=e.1 := by
      rw [← hfc]
      funext i
      apply Fin.ext
      have hx := congrArg (fun w : Endpoint d m b => (w i).val) hfx
      dsimp [x] at hx
      rw [hfe] at hx
      omega
    exact Finset.mem_singleton.mpr hce
  · intro hc
    rw [Finset.mem_singleton.mp hc]
    exact Finset.mem_inter.mpr ⟨own_mem_palette _ _ e,own_mem_palette _ _ e⟩

def incidence (hf : ThreeAPFree (R : Set (Fin d → ℕ))) :
    Incidence (Edge R b) (Endpoint d m b) (Endpoint d m b) (Color d b) where
  x := x R hR
  y := y R hR
  z := Prod.fst
  xy_injective := xy_injective R hR
  xz_injective := xz_injective R hR
  yz_injective := yz_injective R hR
  palette_inter := palette_inter R hR hf

theorem exists_sphere (hd : 0 < d) (hm : 0 < m) :
    ∃ R : Finset (Fin d → ℕ), R ⊆ Behrend.box d m ∧
      ThreeAPFree (R : Set (Fin d → ℕ)) ∧ 0<R.card ∧
      (m : ℝ)^d ≤ (R.card : ℝ)*((d : ℝ)*(m : ℝ)^2) := by
  obtain ⟨k,hk⟩ := Behrend.exists_large_sphere d m
  simp only [Nat.cast_pow,Nat.cast_mul] at hk
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd
  have hmR : (0 : ℝ)< m := by exact_mod_cast hm
  have hp : (m : ℝ)^d ≤ ((Behrend.sphere d m k).card : ℝ)*((d : ℝ)*(m : ℝ)^2) :=
    (div_le_iff₀ (by positivity)).mp hk
  have hc : 0<(Behrend.sphere d m k).card := by
    by_contra hn
    have hz : (Behrend.sphere d m k).card=0 := by omega
    rw [hz,Nat.cast_zero,zero_mul] at hp
    exact (not_le_of_gt (pow_pos hmR d)) hp
  exact ⟨Behrend.sphere d m k,Behrend.sphere_subset_box,
    Behrend.threeAPFree_sphere,hc,hp⟩

end DiscreteEntropy.LocalizedSphere
