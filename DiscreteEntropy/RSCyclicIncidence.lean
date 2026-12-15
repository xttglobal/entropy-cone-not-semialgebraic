/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSPaletteSource
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic

/-! Progression-free cyclic offsets give the exact palette incidence property. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical
namespace DiscreteEntropy.RSCyclic
open RSPalette

variable {G : Type} [AddCommGroup G]

abbrev Edge (R : Finset G) := G × {r // r ∈ R}
def x (R : Finset G) (e : Edge R) : G := e.1
def y (R : Finset G) (e : Edge R) : G := e.1-e.2.val
def z (R : Finset G) (e : Edge R) : G := e.1+e.1-e.2.val

theorem xy_injective (R : Finset G) : Function.Injective (fun e => (x R e,y R e)) := by
  intro e f h
  have hx : e.1=f.1 := congrArg (fun q : G × G => q.1) h
  have hy : e.1-e.2.val=f.1-f.2.val := congrArg (fun q : G × G => q.2) h
  rw [hx] at hy
  apply Prod.ext hx
  exact Subtype.ext (sub_right_injective hy)

theorem xz_injective (R : Finset G) : Function.Injective (fun e => (x R e,z R e)) := by
  intro e f h
  have hx : e.1=f.1 := congrArg (fun q : G × G => q.1) h
  have hz : e.1+e.1-e.2.val=f.1+f.1-f.2.val := congrArg (fun q : G × G => q.2) h
  rw [hx] at hz
  apply Prod.ext hx
  exact Subtype.ext (sub_right_injective hz)

theorem yz_injective (R : Finset G) : Function.Injective (fun e => (y R e,z R e)) := by
  intro e f h
  have hy : e.1-e.2.val=f.1-f.2.val := congrArg (fun q : G × G => q.1) h
  have hz : e.1+e.1-e.2.val=f.1+f.1-f.2.val := congrArg (fun q : G × G => q.2) h
  have hx : e.1=f.1 := by
    have he : e.1+(e.1-e.2.val)=f.1+(f.1-f.2.val) := by simpa only [add_sub_assoc] using hz
    rw [hy] at he
    exact add_right_cancel he
  exact xy_injective R (Prod.ext hx hy)

variable [Fintype G]

theorem palette_inter (R : Finset G) (hf : ThreeAPFree (R : Set G)) (e : Edge R) :
    leftPalette (x R) (z R) (x R e) ∩ leftPalette (y R) (z R) (y R e)={z R e} := by
  ext c
  constructor
  · intro hc
    obtain ⟨f,hfmem,hfc⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).1
    obtain ⟨g,hgmem,hgc⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).2
    have hfx : f.1=e.1 := (Finset.mem_filter.mp hfmem).2
    have hgy : g.1-g.2.val=e.1-e.2.val := (Finset.mem_filter.mp hgmem).2
    have hfg : f.1+f.1-f.2.val=g.1+g.1-g.2.val := hfc.trans hgc.symm
    have hap : f.2.val+g.2.val=e.2.val+e.2.val := by
      rw [hfx] at hfg
      have ht := congrArg (fun q : G => q-(g.1-g.2.val)-(g.1-g.2.val)) hfg
      rw [hgy] at ht
      have hr : e.2.val+e.2.val-f.2.val=g.2.val := by
        calc
          _ = (e.1+e.1-f.2.val)-(e.1-e.2.val)-(e.1-e.2.val) := by abel
          _ = (g.1+g.1-g.2.val)-(g.1-g.2.val)-(g.1-g.2.val) := by simpa only [hgy] using ht
          _ = g.2.val := by abel
      rw [← hr]
      abel
    have hfe : f.2.val=e.2.val := hf f.2.property e.2.property g.2.property hap
    have hce : c=z R e := by
      rw [← hfc]
      change f.1+f.1-f.2.val=e.1+e.1-e.2.val
      rw [hfx,hfe]
    exact Finset.mem_singleton.mpr hce
  · intro hc
    have he : c=z R e := Finset.mem_singleton.mp hc
    rw [he]
    exact Finset.mem_inter.mpr ⟨own_mem_palette _ _ e,own_mem_palette _ _ e⟩

def incidence (R : Finset G) (hf : ThreeAPFree (R : Set G)) : Incidence (Edge R) G G G where
  x := x R
  y := y R
  z := z R
  xy_injective := xy_injective R
  xz_injective := xz_injective R
  yz_injective := yz_injective R
  palette_inter := palette_inter R hf

theorem double_injective (M : ℕ) :
    Function.Injective (fun a : ZMod (2*M+1) => a+a) := by
  have hi : (((M : ZMod (2*M+1))+1)*2)=1 := by
    have hz : ((2*M+1 : ℕ) : ZMod (2*M+1))=0 := ZMod.natCast_self _
    push_cast at hz
    linear_combination hz
  intro a b h
  have hh := congrArg (fun q : ZMod (2*M+1) => ((M : ZMod (2*M+1))+1)*q) h
  simpa only [← two_mul,← mul_assoc,hi,one_mul] using hh

end DiscreteEntropy.RSCyclic
