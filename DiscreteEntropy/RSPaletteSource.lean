/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSPaletteMask

/-! Actual palette-mask observations and their finite recoveries.
The final universal lower theorem requires the subsequent entropy and Behrend modules. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators Classical
namespace DiscreteEntropy.RSPalette
variable {E X Y Z : Type}

def leftPalette [Fintype E] (x : E → X) (z : E → Z) (a : X) : Finset Z :=
  (Finset.univ.filter (fun e => x e=a)).image z

theorem own_mem_palette [Fintype E] (x : E → X) (z : E → Z) (e : E) :
    z e ∈ leftPalette x z (x e) := by
  exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩

structure Incidence (E X Y Z : Type) [Fintype E] where
  x : E → X
  y : E → Y
  z : E → Z
  xy_injective : Function.Injective (fun e => (x e,y e))
  xz_injective : Function.Injective (fun e => (x e,z e))
  yz_injective : Function.Injective (fun e => (y e,z e))
  palette_inter : ∀ e, leftPalette x z (x e) ∩ leftPalette y z (y e)={z e}

def view (f : E → X) (s : X → Finset Z) (w : Mask Z × E) : X × Readout Z :=
  (f w.2,read (s (f w.2)) w.1)

def shifted (z : E → Z) (w : Mask Z × E) : Mask Z :=
  w.1+Pi.single (z w.2) 1

theorem view_from_shifted (f : E → X) (s : X → Finset Z) (z : E → Z)
    (hs : ∀ e, z e ∈ s (f e)) (w : Mask Z × E) :
    view f s w=(f w.2,read (s (f w.2)) (shifted z w)-(0,1)) := by
  apply Prod.ext
  · rfl
  · change read (s (f w.2)) w.1=read (s (f w.2)) (w.1+Pi.single (z w.2) 1)-(0,1)
    rw [read_flip _ _ (hs w.2)]
    abel

theorem unshifted_view_kernel (f : E → X) (s : X → Finset Z)
    (u v : Mask Z × E) :
    (u.1,view f s u)=(v.1,view f s v) ↔ (u.1,f u.2)=(v.1,f v.2) := by
  constructor
  · intro h
    have hg : u.1=v.1 := congrArg (fun q : Mask Z × (X × Readout Z) => q.1) h
    have hf : f u.2=f v.2 := congrArg (fun q : Mask Z × (X × Readout Z) => q.2.1) h
    exact Prod.ext hg hf
  · intro h
    have hg : u.1=v.1 := congrArg (fun q : Mask Z × X => q.1) h
    have hf : f u.2=f v.2 := congrArg Prod.snd h
    apply Prod.ext
    · exact hg
    · simp only [view,hf,hg]

theorem shifted_view_kernel (f : E → X) (s : X → Finset Z) (z : E → Z)
    (hs : ∀ e, z e ∈ s (f e)) (u v : Mask Z × E) :
    (shifted z u,view f s u)=(shifted z v,view f s v) ↔
      (shifted z u,f u.2)=(shifted z v,f v.2) := by
  constructor
  · intro h
    have hg : shifted z u=shifted z v := congrArg (fun q : Mask Z × (X × Readout Z) => q.1) h
    have hf : f u.2=f v.2 := congrArg (fun q : Mask Z × (X × Readout Z) => q.2.1) h
    exact Prod.ext hg hf
  · intro h
    have hg : shifted z u=shifted z v := congrArg Prod.fst h
    have hf : f u.2=f v.2 := congrArg Prod.snd h
    apply Prod.ext
    · exact hg
    · rw [view_from_shifted f s z hs u,view_from_shifted f s z hs v,hf,hg]

theorem principal_pair_kernel (z : E → Z) (u v : Mask Z × E) :
    (u.1,shifted z u)=(v.1,shifted z v) ↔ (u.1,z u.2)=(v.1,z v.2) := by
  constructor
  · intro h
    have hg : u.1=v.1 := congrArg (fun q : Mask Z × Mask Z => q.1) h
    have hd : shifted z u=shifted z v := congrArg Prod.snd h
    have hz : z u.2=z v.2 := by
      apply single_injective
      change u.1+Pi.single (z u.2) 1=v.1+Pi.single (z v.2) 1 at hd
      rw [hg] at hd
      exact add_left_cancel hd
    exact Prod.ext hg hz
  · intro h
    have hg : u.1=v.1 := congrArg (fun q : Mask Z × Z => q.1) h
    have hz : z u.2=z v.2 := congrArg Prod.snd h
    simp only [shifted,hg,hz]

theorem principal_view_injective (f : E → X) (s : X → Finset Z) (z : E → Z)
    (hfz : Function.Injective (fun e => (f e,z e))) :
    Function.Injective (fun w : Mask Z × E => (w.1,(shifted z w,view f s w))) := by
  intro u v h
  have hg : u.1=v.1 := congrArg (fun q : Mask Z × (Mask Z × (X × Readout Z)) => q.1) h
  have hd : shifted z u=shifted z v := congrArg (fun q : Mask Z × (Mask Z × (X × Readout Z)) => q.2.1) h
  have hp : (u.1,shifted z u)=(v.1,shifted z v) :=
    Prod.ext hg hd
  have hz : z u.2=z v.2 := congrArg Prod.snd ((principal_pair_kernel z u v).mp hp)
  have hx : f u.2=f v.2 := congrArg (fun q : Mask Z × (Mask Z × (X × Readout Z)) => q.2.2.1) h
  have he : u.2=v.2 := hfz (Prod.ext hx hz)
  exact Prod.ext hg he

variable [Fintype E]

def auxA (I : Incidence E X Y Z) : Mask Z × E → X × Readout Z :=
  view I.x (leftPalette I.x I.z)

def auxB (I : Incidence E X Y Z) : Mask Z × E → Y × Readout Z :=
  view I.y (leftPalette I.y I.z)

theorem auxiliary_pair_injective (I : Incidence E X Y Z) :
    Function.Injective (fun w : Mask Z × E => (auxA I w,auxB I w)) := by
  rintro ⟨g,e⟩ ⟨h,f⟩ heq
  have hx : I.x e=I.x f := congrArg (fun q => q.1.1) heq
  have hy : I.y e=I.y f := congrArg (fun q => q.2.1) heq
  have hef : e=f := I.xy_injective (Prod.ext hx hy)
  subst f
  apply Prod.ext
  · apply read_joint_injective _ _ _ (I.palette_inter e)
    exact Prod.ext (congrArg (fun q => q.1.2) heq) (congrArg (fun q => q.2.2) heq)
  · rfl

def rawQuartet (I : Incidence E X Y Z) (w : Mask Z × E) :=
  ((w.1,shifted I.z w),(auxA I w,auxB I w))

end DiscreteEntropy.RSPalette
