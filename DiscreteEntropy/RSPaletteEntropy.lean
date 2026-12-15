/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSPaletteSource
import DiscreteEntropy.Products
import DiscreteEntropy.Information
import Mathlib.Tactic

/-! Needed entropy rows of ONE actual palette-parity source. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped BigOperators Classical
namespace DiscreteEntropy.RSPalette
open Foundations.Entropy Foundations.Entropy.FiniteLaw

variable {E X Y Z : Type} [Fintype E] [Fintype Z]

def maskLaw : FiniteLaw (Mask Z) := uniform Finset.univ Finset.univ_nonempty

def seed (p : FiniteLaw E) : FiniteLaw (Mask Z × E) := prod maskLaw p

abbrev Alphabet (X Y Z : Type) : Fin 4 → Type := ![Mask Z,Mask Z,X × Readout Z,Y × Readout Z]

def tuple (I : Incidence E X Y Z) (w : Mask Z × E) : (i : Fin 4) → Alphabet X Y Z i :=
  Fin.cases w.1 (Fin.cases (shifted I.z w) (Fin.cases (auxA I w)
    (Fin.cases (auxB I w) (fun i => Fin.elim0 i))))

def law (I : Incidence E X Y Z) (p : FiniteLaw E) := map (tuple I) (seed p)

private theorem mass_map_injective {A B : Type} (p : FiniteLaw A) (f : A → B)
    (hf : Function.Injective f) (a : A) : (map f p).mass (f a)=p.mass a := by
  by_cases ha : a ∈ p.support
  · exact mass_map_of_injOn f p hf.injOn ha
  · rw [mass_map,(p.mass_eq_zero a).mpr ha]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : f b ≠ f a := fun h => ha (hf h ▸ hb)
    simp [hn]

private theorem entropy_map_le_kernel {A B C : Type} (p : FiniteLaw A)
    (f : A → B) (g : A → C) (hk : ∀ a b, g a=g b → f a=f b) :
    entropy (map f p) ≤ entropy (map g p) := by
  obtain ⟨w,_⟩ := p.support_nonempty
  let h : C → B := fun c => if hc : ∃ a, g a=c then f hc.choose else f w
  have he (a : A) : h (g a)=f a := by
    simp only [h,dif_pos (show ∃ b, g b=g a from ⟨a,rfl⟩)]
    exact hk _ _ (Exists.choose_spec (show ∃ b, g b=g a from ⟨a,rfl⟩))
  have hm : map h (map g p)=map f p := by
    rw [map_comp]
    congr 1
    funext a
    exact he a
  rw [← hm]
  exact entropy_map_le h (map g p)

theorem entropy_map_eq_kernel {A B C : Type} (p : FiniteLaw A)
    (f : A → B) (g : A → C) (hk : ∀ a b, f a=f b ↔ g a=g b) :
    entropy (map f p)=entropy (map g p) :=
  le_antisymm (entropy_map_le_kernel p f g (fun a b h => (hk a b).mpr h))
    (entropy_map_le_kernel p g f (fun a b h => (hk a b).mp h))

omit [Fintype E] in
theorem translate_seed (p : FiniteLaw E) (f : E → Mask Z) :
    map (fun w : Mask Z × E => (w.1+f w.2,w.2)) (seed p)=seed p := by
  let shift : Mask Z × E → Mask Z × E := fun w => (w.1+f w.2,w.2)
  have hi : Function.Injective shift := by
    intro u v h
    have hn := congrArg Prod.snd h
    have hg := congrArg Prod.fst h
    dsimp [shift] at hn hg
    rw [hn] at hg
    exact Prod.ext (add_right_cancel hg) hn
  apply ext_mass
  rintro ⟨g,e⟩
  have hm := mass_map_injective (seed p) shift hi (g-f e,e)
  have he : shift (g-f e,e)=(g,e) := by simp [shift]
  rw [he] at hm
  simpa only [seed,mass_prod,maskLaw,mass_uniform,Finset.mem_univ,if_true,Finset.card_univ] using hm

omit [Fintype E] in
theorem shifted_observation (p : FiniteLaw E) (z : E → Z) :
    map (shifted z) (seed p)=maskLaw := by
  calc
    _=map Prod.fst (map (fun w : Mask Z × E => (shifted z w,w.2)) (seed p)) := by
      rw [map_comp]; rfl
    _=map Prod.fst (seed p) := by rw [show map (fun w : Mask Z × E => (shifted z w,w.2))
        (seed p)=seed p by exact translate_seed p (fun e => Pi.single (z e) 1)]
    _=_ := fst_prod _ _

def padEntropy (Z : Type) [Fintype Z] : ℝ := Real.log (Fintype.card (Mask Z) : ℝ)

omit [Fintype E] in
theorem entropy_plain_pair (p : FiniteLaw E) (f : E → X) :
    entropy (map (fun w : Mask Z × E => (w.1,f w.2)) (seed p))=
      padEntropy Z+entropy (map f p) := by
  have hm : map (fun w : Mask Z × E => (w.1,f w.2)) (seed p)=
      prod maskLaw (map f p) := by
    simpa [seed] using
      map_product (maskLaw (Z := Z)) p id f
  rw [hm,entropy_prod]
  simp [maskLaw,padEntropy]

omit [Fintype E] in
theorem entropy_shifted_pair (p : FiniteLaw E) (f : E → X) (z : E → Z) :
    entropy (map (fun w : Mask Z × E => (shifted z w,f w.2)) (seed p))=
      padEntropy Z+entropy (map f p) := by
  have hm : map (fun w : Mask Z × E => (shifted z w,f w.2)) (seed p)=
      map (fun w : Mask Z × E => (w.1,f w.2)) (seed p) := by
    calc
      _=map (fun w : Mask Z × E => (w.1,f w.2))
          (map (fun w : Mask Z × E => (shifted z w,w.2)) (seed p)) := by
            rw [map_comp]; rfl
      _=_ := by rw [show map (fun w : Mask Z × E => (shifted z w,w.2))
          (seed p)=seed p by
            exact translate_seed p (fun e => Pi.single (z e) 1)]
  rw [hm,entropy_plain_pair]

def row (I : Incidence E X Y Z) (s : Coordinate) (w : Mask Z × E) :
    (i : s) → Alphabet X Y Z i.val := fun i => tuple I w i.val

theorem profile_row (I : Incidence E X Y Z) (p : FiniteLaw E) (s : Coordinate) :
    entropyProfile (law I p) s=entropy (map (row I s) (seed p)) := by
  simp only [law,entropyProfile,marginal,map_comp,Function.comp_def]
  rfl

omit [Fintype Z] in
theorem row_eq_iff (I : Incidence E X Y Z) (s : Coordinate) (u v : Mask Z × E) :
    row I s u=row I s v ↔
      (0 ∈ s → u.1=v.1) ∧ (1 ∈ s → shifted I.z u=shifted I.z v) ∧
      (2 ∈ s → auxA I u=auxA I v) ∧ (3 ∈ s → auxB I u=auxB I v) := by
  constructor
  · intro h
    exact ⟨fun hi => congrFun h ⟨0,hi⟩,fun hi => congrFun h ⟨1,hi⟩,
      fun hi => congrFun h ⟨2,hi⟩,fun hi => congrFun h ⟨3,hi⟩⟩
  · rintro ⟨h0,h1,h2,h3⟩
    funext i
    rcases i with ⟨i,hi⟩
    fin_cases i
    · exact h0 hi
    · exact h1 hi
    · exact h2 hi
    · exact h3 hi

theorem entropy_row_eq {T : Type} (I : Incidence E X Y Z) (p : FiniteLaw E)
    (s : Coordinate) (f : Mask Z × E → T)
    (hk : ∀ u v, row I s u=row I s v ↔ f u=f v) :
    entropyProfile (law I p) s=entropy (map f (seed p)) := by
  rw [profile_row]
  exact entropy_map_eq_kernel _ _ _ hk

theorem profile_singletons (I : Incidence E X Y Z) (p : FiniteLaw E) :
    entropyProfile (law I p) {0}=padEntropy Z ∧
    entropyProfile (law I p) {1}=padEntropy Z := by
  constructor
  · rw [entropy_row_eq I p {0} Prod.fst (by intro u v; rw [row_eq_iff]; simp)]
    change entropy (fst (prod maskLaw p))=padEntropy Z
    rw [fst_prod]
    simp [maskLaw,padEntropy]
  · rw [entropy_row_eq I p {1} (shifted I.z) (by intro u v; rw [row_eq_iff]; simp)]
    have hm : map (shifted I.z) (seed p)=maskLaw :=
      shifted_observation p I.z
    rw [hm]
    simp [maskLaw,padEntropy]

theorem profile_principal_pair (I : Incidence E X Y Z) (p : FiniteLaw E) :
    entropyProfile (law I p) {0,1}=padEntropy Z+entropy (map I.z p) := by
  rw [entropy_row_eq I p {0,1} (fun w : Mask Z × E => (w.1,I.z w.2)) ?_]
  · exact entropy_plain_pair p I.z
  · intro u v
    have hk : row I {0,1} u=row I {0,1} v ↔ (u.1,shifted I.z u)=(v.1,shifted I.z v) := by
      rw [row_eq_iff]
      simp [Prod.mk.injEq]
    exact hk.trans (principal_pair_kernel I.z u v)

theorem profile_cross_02 (I : Incidence E X Y Z) (p : FiniteLaw E) :
    entropyProfile (law I p) {0,2}=padEntropy Z+entropy (map I.x p) := by
  rw [entropy_row_eq I p {0,2} (fun w : Mask Z × E => (w.1,I.x w.2)) ?_]
  · exact entropy_plain_pair p I.x
  · intro u v
    have hk : row I {0,2} u=row I {0,2} v ↔ (u.1,auxA I u)=(v.1,auxA I v) := by
      rw [row_eq_iff]
      simp [Prod.mk.injEq]
    exact hk.trans (unshifted_view_kernel I.x (leftPalette I.x I.z) u v)

theorem profile_cross_12 (I : Incidence E X Y Z) (p : FiniteLaw E) :
    entropyProfile (law I p) {1,2}=padEntropy Z+entropy (map I.x p) := by
  rw [entropy_row_eq I p {1,2} (fun w : Mask Z × E => (shifted I.z w,I.x w.2)) ?_]
  · exact entropy_shifted_pair p I.x I.z
  · intro u v
    have hk : row I {1,2} u=row I {1,2} v ↔ (shifted I.z u,auxA I u)=(shifted I.z v,auxA I v) := by
      rw [row_eq_iff]
      simp [Prod.mk.injEq]
    exact hk.trans (shifted_view_kernel I.x (leftPalette I.x I.z) I.z
      (own_mem_palette I.x I.z) u v)

theorem profile_cross_03 (I : Incidence E X Y Z) (p : FiniteLaw E) :
    entropyProfile (law I p) {0,3}=padEntropy Z+entropy (map I.y p) := by
  rw [entropy_row_eq I p {0,3} (fun w : Mask Z × E => (w.1,I.y w.2)) ?_]
  · exact entropy_plain_pair p I.y
  · intro u v
    have hk : row I {0,3} u=row I {0,3} v ↔ (u.1,auxB I u)=(v.1,auxB I v) := by
      rw [row_eq_iff]
      simp [Prod.mk.injEq]
    exact hk.trans (unshifted_view_kernel I.y (leftPalette I.y I.z) u v)

theorem profile_cross_13 (I : Incidence E X Y Z) (p : FiniteLaw E) :
    entropyProfile (law I p) {1,3}=padEntropy Z+entropy (map I.y p) := by
  rw [entropy_row_eq I p {1,3} (fun w : Mask Z × E => (shifted I.z w,I.y w.2)) ?_]
  · exact entropy_shifted_pair p I.y I.z
  · intro u v
    have hk : row I {1,3} u=row I {1,3} v ↔ (shifted I.z u,auxB I u)=(shifted I.z v,auxB I v) := by
      rw [row_eq_iff]
      simp [Prod.mk.injEq]
    exact hk.trans (shifted_view_kernel I.y (leftPalette I.y I.z) I.z
      (own_mem_palette I.y I.z) u v)

omit [Fintype Z] in
theorem row_injective (I : Incidence E X Y Z) (s : Coordinate)
    (hs : (2 ∈ s ∧ 3 ∈ s) ∨ (0 ∈ s ∧ 1 ∈ s ∧ (2 ∈ s ∨ 3 ∈ s))) :
    Function.Injective (row I s) := by
  intro u v h
  have hr := (row_eq_iff I s u v).mp h
  rcases hs with hAB | ⟨hC,hD,hA|hB⟩
  · exact auxiliary_pair_injective I (Prod.ext (hr.2.2.1 hAB.1) (hr.2.2.2 hAB.2))
  · exact principal_view_injective I.x (leftPalette I.x I.z) I.z I.xz_injective
      (Prod.ext (hr.1 hC) (Prod.ext (hr.2.1 hD) (hr.2.2.1 hA)))
  · exact principal_view_injective I.y (leftPalette I.y I.z) I.z I.yz_injective
      (Prod.ext (hr.1 hC) (Prod.ext (hr.2.1 hD) (hr.2.2.2 hB)))

theorem profile_full_row (I : Incidence E X Y Z) (p : FiniteLaw E) (s : Coordinate)
    (hs : (2 ∈ s ∧ 3 ∈ s) ∨ (0 ∈ s ∧ 1 ∈ s ∧ (2 ∈ s ∨ 3 ∈ s))) :
    entropyProfile (law I p) s=padEntropy Z+entropy p := by
  rw [profile_row,entropy_map_of_injective _ _ (row_injective I s hs)]
  simp [seed,maskLaw,entropy_prod,padEntropy]

def expected (T hX hY hZ hM a b : ℝ) (s : Coordinate) : ℝ :=
  if s=∅ then 0 else if s={0} ∨ s={1} then T else
  if s={2} then a else if s={3} then b else
  if s={0,1} then T+hZ else if s={0,2} ∨ s={1,2} then T+hX else
  if s={0,3} ∨ s={1,3} then T+hY else T+hM

theorem profile_eq_expected (I : Incidence E X Y Z) (p : FiniteLaw E) :
    entropyProfile (law I p)=expected (padEntropy Z) (entropy (map I.x p))
      (entropy (map I.y p)) (entropy (map I.z p)) (entropy p)
      (entropyProfile (law I p) {2}) (entropyProfile (law I p) {3}) := by
  obtain ⟨h0,h1⟩ := profile_singletons I p
  have h01 := profile_principal_pair I p
  have h02 := profile_cross_02 I p
  have h03 := profile_cross_03 I p
  have h12 := profile_cross_12 I p
  have h13 := profile_cross_13 I p
  have h23 := profile_full_row I p {2,3} (by decide)
  have h012 := profile_full_row I p {0,1,2} (by decide)
  have h013 := profile_full_row I p {0,1,3} (by decide)
  have h023 := profile_full_row I p {0,2,3} (by decide)
  have h123 := profile_full_row I p {1,2,3} (by decide)
  have hall := profile_full_row I p Finset.univ (by decide)
  have hfull : entropyProfile (law I p) {0,1,2,3}=padEntropy Z+entropy p := by
    have hs : (Finset.univ : Coordinate)={0,1,2,3} := by decide
    simpa only [hs] using hall
  have he := entropyProfile_empty (law I p)
  funext s
  have hc : s=∅ ∨ s={0} ∨ s={1} ∨ s={2} ∨ s={3} ∨
      s={0,1} ∨ s={0,2} ∨ s={0,3} ∨ s={1,2} ∨ s={1,3} ∨ s={2,3} ∨
      s={0,1,2} ∨ s={0,1,3} ∨ s={0,2,3} ∨ s={1,2,3} ∨ s={0,1,2,3} := by
    fin_cases s <;> decide
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all +decide [expected]

theorem functionals (I : Incidence E X Y Z) (p : FiniteLaw E) :
    deficit (encode15 (entropyProfile (law I p)))=
      3*entropy p-entropy (map I.z p)-2*entropy (map I.x p)-2*entropy (map I.y p) ∧
    penaltyA (encode15 (entropyProfile (law I p)))+
      penaltyB (encode15 (entropyProfile (law I p)))=
      2*entropy (map I.x p)+2*entropy (map I.y p)-4*entropy p+4*entropy (map I.z p) := by
  have he := profile_eq_expected I p
  generalize entropyProfile (law I p) {2}=a at he
  generalize entropyProfile (law I p) {3}=b at he
  have hzero := entropyProfile_empty (law I p)
  constructor <;>
    simp only [deficit,penaltyA,penaltyB,mutualInformation,conditionalMutualInformation,
      _root_.add_apply,_root_.sub_apply,entropyCoordinate_apply,decode15_encode15 hzero] <;>
    simp only [he] <;> simp +decide [expected] <;> ring

end DiscreteEntropy.RSPalette
