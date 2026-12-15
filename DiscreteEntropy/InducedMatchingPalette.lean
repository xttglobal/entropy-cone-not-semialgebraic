/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSPaletteEntropy
import DiscreteEntropy.RSUniformEdges
import DiscreteEntropy.FiniteCommonPadding
import Foundations.Entropy.FiniteInequalities

/-! Palette-parity laws on an ARBITRARY finite edge-coloured bipartite graph whose colour
classes are induced matchings. The exact scores and the size bounds hold for every such
graph. No graph family is constructed in this module. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.InducedMatching
open Foundations.Entropy Foundations.Entropy.FiniteLaw RSPalette RSUniform GMMCone

/-- A simple bipartite graph with edge type `E`, left vertices `L`, right vertices `R`,
and an edge colouring `z : E → C` in which every colour class is an induced matching.
`xz_injective` and `yz_injective` say each colour class is a matching; `induced` says that
an edge joining the left end of a `c`-edge to the right end of a `c`-edge has colour `c`. -/
structure Family (E L R C : Type) [Fintype E] where
  x : E → L
  y : E → R
  z : E → C
  xy_injective : Function.Injective (fun e => (x e,y e))
  xz_injective : Function.Injective (fun e => (x e,z e))
  yz_injective : Function.Injective (fun e => (y e,z e))
  induced : ∀ e f g : E, x f=x e → y g=y e → z f=z g → z e=z f

variable {E L R C : Type} [Fintype E]

/-- The two colour palettes of an edge meet exactly in its own colour. -/
theorem palette_inter (F : Family E L R C) (e : E) :
    leftPalette F.x F.z (F.x e) ∩ leftPalette F.y F.z (F.y e)={F.z e} := by
  ext c
  constructor
  · intro hc
    obtain ⟨f,hfmem,hfc⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).1
    obtain ⟨g,hgmem,hgc⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hc).2
    have hfx : F.x f=F.x e := (Finset.mem_filter.mp hfmem).2
    have hgy : F.y g=F.y e := (Finset.mem_filter.mp hgmem).2
    have hze := F.induced e f g hfx hgy (hfc.trans hgc.symm)
    apply Finset.mem_singleton.mpr
    rw [← hfc,hze]
  · intro hc
    rw [Finset.mem_singleton.mp hc]
    exact Finset.mem_inter.mpr ⟨own_mem_palette _ _ e,own_mem_palette _ _ e⟩

/-- Every induced-matching colouring is a palette incidence structure. -/
def incidence (F : Family E L R C) : Incidence E L R C where
  x := F.x
  y := F.y
  z := F.z
  xy_injective := F.xy_injective
  xz_injective := F.xz_injective
  yz_injective := F.yz_injective
  palette_inter := palette_inter F

theorem card_edges_le [Fintype L] [Fintype R] (F : Family E L R C) :
    Fintype.card E ≤ Fintype.card L*Fintype.card R := by
  have hh := Fintype.card_le_of_injective _ F.xy_injective
  simpa [Fintype.card_prod] using hh

variable [Fintype C] [Nonempty E]

theorem pad_entropy : padEntropy C=(Fintype.card C : ℝ)*Real.log 2 := by
  simp [padEntropy,Mask,Bit,Real.log_pow]

/-- Exact four errors, deficit and principal information of the uniform-edge palette law. -/
theorem scores (F : Family E L R C) :
    let p := RSPalette.law (incidence F) (flat E)
    let h := encode15 (entropyProfile p)
    (∀ i, Stability.errorAt i h =
      (if i.val<2 then entropy (map F.x (flat E)) else entropy (map F.y (flat E)))
        +entropy (map F.z (flat E))-Real.log (Fintype.card E : ℝ)) ∧
    deficit h = 3*Real.log (Fintype.card E : ℝ)-entropy (map F.z (flat E))-
      2*entropy (map F.x (flat E))-2*entropy (map F.y (flat E)) ∧
    principal h = (Fintype.card C : ℝ)*Real.log 2-entropy (map F.z (flat E)) := by
  dsimp only
  let I := incidence F
  have he := profile_eq_expected I (flat E)
  generalize entropyProfile (RSPalette.law I (flat E)) {2}=a at he
  generalize entropyProfile (RSPalette.law I (flat E)) {3}=c at he
  have hzero := entropyProfile_empty (RSPalette.law I (flat E))
  have hm : entropy (flat E)=Real.log (Fintype.card E : ℝ) := flat_entropy E
  have hp := pad_entropy (C := C)
  have hIx : I.x=F.x := rfl
  have hIy : I.y=F.y := rfl
  have hIz : I.z=F.z := rfl
  rw [hIx,hIy,hIz,hm,hp] at he
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;>
      change conditionalMutualInformation _ _ _
        (encode15 (entropyProfile (RSPalette.law I (flat E)))) = _
    all_goals
      simp only [conditionalMutualInformation,_root_.add_apply,_root_.sub_apply,
        entropyCoordinate_apply,decode15_encode15 hzero]
      simp only [he]
      simp +decide [expected]
      ring
  · have hd := (functionals I (flat E)).1
    rw [hm,hIx,hIy,hIz] at hd
    exact hd
  · change mutualInformation {0} {1} (encode15 (entropyProfile (RSPalette.law I (flat E)))) = _
    simp only [mutualInformation,_root_.add_apply,_root_.sub_apply,
      entropyCoordinate_apply,decode15_encode15 hzero]
    simp only [he]
    simp +decide [expected]

theorem observation_entropy_le {V : Type} [Fintype V] (f : E → V) :
    entropy (map f (flat E)) ≤ Real.log (Fintype.card V : ℝ) := by
  have hh := entropy_le_log_card (map f (flat E)) Finset.univ (Finset.subset_univ _)
  simpa [Finset.card_univ] using hh

/-- Each error is at most log(side) + log(colours) - log(edges). -/
theorem error_le [Fintype L] [Fintype R] (F : Family E L R C) (i : Fin 4) :
    Stability.errorAt i (encode15 (entropyProfile (RSPalette.law (incidence F) (flat E)))) ≤
      max (Real.log (Fintype.card L : ℝ)) (Real.log (Fintype.card R : ℝ))
        +Real.log (Fintype.card C : ℝ)-Real.log (Fintype.card E : ℝ) := by
  rw [(scores F).1 i]
  have hz := observation_entropy_le F.z
  have hx := observation_entropy_le F.x
  have hy := observation_entropy_le F.y
  have hl := le_max_left (Real.log (Fintype.card L : ℝ)) (Real.log (Fintype.card R : ℝ))
  have hr := le_max_right (Real.log (Fintype.card L : ℝ)) (Real.log (Fintype.card R : ℝ))
  split <;> linarith

/-- The deficit is at least 3 log(edges) - log(colours) - 2 log(left) - 2 log(right). -/
theorem deficit_ge [Fintype L] [Fintype R] (F : Family E L R C) :
    3*Real.log (Fintype.card E : ℝ)-Real.log (Fintype.card C : ℝ)-
      2*Real.log (Fintype.card L : ℝ)-2*Real.log (Fintype.card R : ℝ) ≤
    deficit (encode15 (entropyProfile (RSPalette.law (incidence F) (flat E)))) := by
  rw [(scores F).2.1]
  have hz := observation_entropy_le F.z
  have hx := observation_entropy_le F.x
  have hy := observation_entropy_le F.y
  linarith

/-- The principal information is at most the mask entropy, colours times log 2. -/
theorem principal_le (F : Family E L R C) :
    principal (encode15 (entropyProfile (RSPalette.law (incidence F) (flat E)))) ≤
      (Fintype.card C : ℝ)*Real.log 2 := by
  rw [(scores F).2.2]
  linarith [entropy_nonneg (map F.z (flat E))]

end DiscreteEntropy.InducedMatching
