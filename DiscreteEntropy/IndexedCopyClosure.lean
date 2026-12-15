/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.IndexedCopy

/-! Conditional copies in the literal almost-entropic closure. Finite witnesses
come from actual copied joint laws; compactness uses their proven entropy bound. -/
noncomputable section
open scoped BigOperators Classical Topology
open Filter
namespace DiscreteEntropy.Indexed
variable {ι : Type*}
local instance : DecidableEq (Option ι) := Classical.decEq _
open Foundations.Entropy
open Foundations.Entropy.FiniteLaw

private def copyTuple {V : Type*} [Zero V] (w : NatTuple ι × V) : Option ι → ℕ × V
  | none => (0, w.2)
  | some i => (w.1 i, 0)

/-- The old observations in the appended tuple are exactly the old marginal. -/
private theorem entropyProfile_copyTuple_old {V : Type*} [Zero V]
    (r : FiniteLaw (NatTuple ι × V)) (s : Coordinate ι) :
    entropyProfile (map copyTuple r) (s.image some) = entropyProfile (fst r) s := by
  let f : NatTuple ι × V → ((j : s.image some) → ℕ × V) :=
    fun w j => copyTuple w j.val
  let g : NatTuple ι × V → ((i : s) → ℕ) := fun w i => w.1 i.val
  let F : ((j : s.image some) → ℕ × V) → ((i : s) → ℕ) :=
    fun x i => (x ⟨some i.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩).1
  let G : ((i : s) → ℕ) → ((j : s.image some) → ℕ × V) := fun x j =>
    match j.val with
    | none => (0, 0)
    | some i => if hi : i ∈ s then (x ⟨i, hi⟩, 0) else (0, 0)
  have hF : F ∘ f = g := rfl
  have hG : G ∘ g = f := by
    funext w j
    rcases j with ⟨j, hj⟩
    cases j with
    | none => simp at hj
    | some i =>
      have hi : i ∈ s := by simpa using hj
      simp [G, g, f, copyTuple, hi]
  change entropy (map _ (map copyTuple r)) = entropy (map _ (map Prod.fst r))
  rw [map_comp, map_comp]
  exact DiscreteEntropy.entropy_map_eq_of_mutual_factorization r f g F G hF hG

/-- Adding the copy coordinate to an old observed subset is exactly jointly
observing the copied value and that old subset. -/
private theorem entropyProfile_copyTuple_insert {V : Type*} [Zero V]
    (r : FiniteLaw (NatTuple ι × V)) (s : Coordinate ι) :
    entropyProfile (map copyTuple r) (insert none (s.image some)) =
      entropy (joint r Prod.snd (fun w (i : s) => w.1 i.val)) := by
  let c := insert none (s.image some)
  let f : NatTuple ι × V → ((j : c) → ℕ × V) := fun w j => copyTuple w j.val
  let g : NatTuple ι × V → V × ((i : s) → ℕ) := fun w => (w.2, fun i => w.1 i.val)
  let F : ((j : c) → ℕ × V) → V × ((i : s) → ℕ) := fun x =>
    ((x ⟨none, Finset.mem_insert_self _ _⟩).2,
      fun i => (x ⟨some i.val, Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩)⟩).1)
  let G : V × ((i : s) → ℕ) → ((j : c) → ℕ × V) := fun x j =>
    match j.val with
    | none => (0, x.1)
    | some i => if hi : i ∈ s then (x.2 ⟨i, hi⟩, 0) else (0, 0)
  have hF : F ∘ f = g := rfl
  have hG : G ∘ g = f := by
    funext w j
    rcases j with ⟨j, hj⟩
    cases j with
    | none => rfl
    | some i =>
      have hi : i ∈ s := by simpa [c] using hj
      simp [G, g, f, copyTuple, hi]
  change entropy (map _ (map copyTuple r)) = entropy (map g r)
  rw [map_comp]
  exact DiscreteEntropy.entropy_map_eq_of_mutual_factorization r f g F G hF hG

private theorem entropyProfile_univ [Fintype ι] (p : FiniteLaw (NatTuple ι)) :
    entropyProfile p Finset.univ = entropy p := by
  apply entropy_map_of_injective
  intro a b he
  funext i
  exact congrFun he ⟨i, Finset.mem_univ _⟩

private theorem entropyProfile_copyTuple_univ [Fintype ι] {V : Type*} [Zero V]
    (r : FiniteLaw (NatTuple ι × V)) :
    entropyProfile (map copyTuple r) Finset.univ = entropy r := by
  have hu : (Finset.univ : Coordinate (Option ι)) =
      insert none ((Finset.univ : Coordinate ι).image some) := by
    ext i
    cases i <;> simp
  rw [hu, entropyProfile_copyTuple_insert]
  apply entropy_map_of_injective
  intro a b he
  apply Prod.ext
  · funext i
    exact congrFun (congrArg Prod.snd he) ⟨i, Finset.mem_univ _⟩
  · exact congrArg Prod.fst he

private theorem conditionalCopy_subtuple_marginal (p : FiniteLaw (NatTuple ι))
    (v u s : Coordinate ι) (hs : s ⊆ u) :
    joint (conditionalCopy p (fun x (i : v) => x i.val) (fun x (i : u) => x i.val))
      Prod.snd (fun w (i : s) => w.1 i.val) =
      joint p (fun x (i : v) => x i.val) (fun x (i : s) => x i.val) := by
  let F : ((i : v) → ℕ) × ((i : u) → ℕ) → ((i : v) → ℕ) × ((i : s) → ℕ) :=
    fun w => (w.1, fun i => w.2 ⟨i.val, hs i.property⟩)
  have he := congrArg (FiniteLaw.map F) (conditionalCopy_observed_marginal p
    (fun x (i : v) => x i.val) (fun x (i : u) => x i.val))
  simpa only [joint, map_comp, Function.comp_def, F] using he

/-- Concrete finite conditional-copy profile; the new none coordinate records
one copied observed tuple and some i retains the old i-th variable. -/
def finiteCopyProfile (p : FiniteLaw (NatTuple ι)) (v u : Coordinate ι) : Profile (Option ι) :=
  entropyProfile (map copyTuple
    (conditionalCopy p (fun x (i : v) => x i.val) (fun x (i : u) => x i.val)))

/-- The witness profile is genuinely entropic, by exact observed-value coding. -/
theorem finiteCopyProfile_mem_entropic (p : FiniteLaw (NatTuple ι)) (v u : Coordinate ι) :
    finiteCopyProfile p v u ∈ Entropic (Option ι) := entropyProfile_mem_entropic _

theorem finiteCopyProfile_old (p : FiniteLaw (NatTuple ι)) (v u s : Coordinate ι) :
    finiteCopyProfile p v u (s.image some) = entropyProfile p s := by
  rw [finiteCopyProfile, entropyProfile_copyTuple_old, conditionalCopy_old_marginal]

/-- Every old subtuple of the conditioning tuple has the correct joint entropy
with the copied value. This is simultaneous marginal preservation. -/
theorem finiteCopyProfile_copied_marginal (p : FiniteLaw (NatTuple ι))
    (v u s : Coordinate ι) (hs : s ⊆ u) :
    finiteCopyProfile p v u (insert none (s.image some)) = entropyProfile p (v ∪ s) := by
  rw [finiteCopyProfile, entropyProfile_copyTuple_insert,
    conditionalCopy_subtuple_marginal p v u s hs]
  exact entropy_joint_restrictions p v s

/-- Exact added entropy, obtained from the actual full-copy joint law. -/
theorem finiteCopyProfile_total [Fintype ι] (p : FiniteLaw (NatTuple ι))
    (v u : Coordinate ι) :
    finiteCopyProfile p v u Finset.univ =
      entropyProfile p Finset.univ + entropyProfile p (v ∪ u) - entropyProfile p u := by
  rw [finiteCopyProfile, entropyProfile_copyTuple_univ, entropy_conditionalCopy,
    entropyProfile_univ]
  have hc := chain_rule (joint p (fun x (i : v) => x i.val) (fun x (i : u) => x i.val))
  have hj : entropy (joint p (fun x (i : v) => x i.val) (fun x (i : u) => x i.val)) =
      entropyProfile p (v ∪ u) := entropy_joint_restrictions p v u
  have hz : entropy (snd (joint p (fun x (i : v) => x i.val) (fun x (i : u) => x i.val))) =
      entropyProfile p u := by simp only [joint, snd, map_comp, Function.comp_def]; rfl
  rw [hj, hz] at hc
  linarith

/-- A raw copy costs at most one additional old total entropy. -/
theorem finiteCopyProfile_total_le [Fintype ι] (p : FiniteLaw (NatTuple ι))
    (v u : Coordinate ι) :
    finiteCopyProfile p v u Finset.univ ≤ 2 * entropyProfile p Finset.univ := by
  rw [finiteCopyProfile_total]
  have hm := entropyProfile_mono p (Finset.subset_univ (v ∪ u))
  have hn := entropyProfile_nonneg p u
  linarith

/-- A closed finite-dimensional extension relation with actual finite witnesses
and a uniform linear total-entropy bound lifts to the literal AE closure.
The witness hypotheses here are discharged by finiteCopyProfile below. -/
theorem almostEntropic_exists_bounded_closed_extension
    [Fintype ι] {κ : Type*} [Fintype κ]
    (R : Set (Profile ι × Profile κ)) (hR : IsClosed R)
    (c : ℝ) (hc : 0 ≤ c)
    (hlift : ∀ p : FiniteLaw (NatTuple ι), ∃ y ∈ Entropic κ,
      (entropyProfile p, y) ∈ R ∧ y Finset.univ ≤ c * entropyProfile p Finset.univ)
    {x : Profile ι} (hx : x ∈ AlmostEntropic ι) :
    ∃ y ∈ AlmostEntropic κ, (x, y) ∈ R := by
  obtain ⟨a, ha, hat⟩ := mem_closure_iff_seq_limit.mp hx
  have hl : ∀ n : ℕ, ∃ b ∈ Entropic κ,
      (a n, b) ∈ R ∧ b Finset.univ ≤ c * a n Finset.univ := by
    intro n
    obtain ⟨p, hp⟩ := ha n
    simpa only [hp] using hlift p
  choose b hb hbr using hl
  have hatM : Tendsto (fun n => a n Finset.univ) atTop (𝓝 (x Finset.univ)) :=
    ((continuous_apply Finset.univ).tendsto x).comp hat
  have he : ∀ᶠ n : ℕ in atTop, a n Finset.univ ≤ x Finset.univ + 1 :=
    hatM.eventually_le_const (lt_add_one _)
  let K : Set (Profile κ) := Set.Icc 0 (fun _ => c * (x Finset.univ + 1))
  have hK : IsCompact K := isCompact_Icc
  have heK : ∀ᶠ n : ℕ in atTop, b n ∈ K := by
    filter_upwards [he] with n hn
    refine ⟨?_, ?_⟩
    · intro s
      exact almostEntropic_nonneg (entropic_subset_almostEntropic (hb n)) s
    · intro s
      exact (almostEntropic_mono (entropic_subset_almostEntropic (hb n))
        (Finset.subset_univ s)).trans ((hbr n).2.trans (mul_le_mul_of_nonneg_left hn hc))
  obtain ⟨y, _, φ, hφ, hbyt⟩ := hK.tendsto_subseq' heK.frequently
  have hayt : Tendsto (a ∘ φ) atTop (𝓝 x) := hat.comp hφ.tendsto_atTop
  refine ⟨y, ?_, ?_⟩
  · exact isClosed_almostEntropic.mem_of_tendsto hbyt
      (Eventually.of_forall fun n => entropic_subset_almostEntropic (hb (φ n)))
  · exact hR.mem_of_tendsto (hayt.prodMk_nhds hbyt)
      (Eventually.of_forall fun n => (hbr (φ n)).1)

/-- Linear entropy rows defining one conditional copy. The new coordinate is
none; some i labels every original variable. -/
def CopyProfileRelation [Fintype ι] (v u : Coordinate ι)
    (x : Profile ι) (y : Profile (Option ι)) : Prop :=
  (∀ s, y (s.image some) = x s) ∧
  (∀ s, s ⊆ u → y (insert none (s.image some)) = x (v ∪ s)) ∧
  y Finset.univ = x Finset.univ + x (v ∪ u) - x u

theorem isClosed_copyProfileRelation [Fintype ι] (v u : Coordinate ι) :
    IsClosed {xy : Profile ι × Profile (Option ι) | CopyProfileRelation v u xy.1 xy.2} := by
  unfold CopyProfileRelation
  apply IsClosed.inter
  · convert (isClosed_iInter fun (s : Coordinate ι) => isClosed_eq
      (show Continuous (fun xy : Profile ι × Profile (Option ι) => xy.2 (s.image some)) from
        (continuous_apply _).comp continuous_snd)
      (show Continuous (fun xy : Profile ι × Profile (Option ι) => xy.1 s) from
        (continuous_apply _).comp continuous_fst)) using 1
    ext xy
    simp
    rfl
  · apply IsClosed.inter
    · convert (isClosed_iInter fun (s : Coordinate ι) => isClosed_iInter fun (_ : s ⊆ u) => isClosed_eq
        (show Continuous (fun xy : Profile ι × Profile (Option ι) =>
          xy.2 (insert none (s.image some))) from (continuous_apply _).comp continuous_snd)
        (show Continuous (fun xy : Profile ι × Profile (Option ι) => xy.1 (v ∪ s)) from
          (continuous_apply _).comp continuous_fst)) using 1
      ext xy
      simp
      rfl
    · exact isClosed_eq ((continuous_apply Finset.univ).comp continuous_snd)
        ((((continuous_apply Finset.univ).comp continuous_fst).add
          ((continuous_apply (v ∪ u)).comp continuous_fst)).sub
          ((continuous_apply u).comp continuous_fst))

/-- Every almost-entropic profile has an actual almost-entropic conditional-copy
extension. Finite approximants are allowed to be off any distinguished face:
all identities hold for their literal conditional-copy laws before taking a
bounded subsequential limit. No private-entropy tightening is used. -/
theorem almostEntropic_conditional_copy [Fintype ι]
    {x : Profile ι} (hx : x ∈ AlmostEntropic ι) (v u : Coordinate ι) :
    ∃ y ∈ AlmostEntropic (Option ι), CopyProfileRelation v u x y := by
  apply almostEntropic_exists_bounded_closed_extension
    {xy | CopyProfileRelation v u xy.1 xy.2}
    (isClosed_copyProfileRelation v u) 2 (by norm_num) ?_ hx
  intro p
  refine ⟨finiteCopyProfile p v u, finiteCopyProfile_mem_entropic p v u, ?_,
    finiteCopyProfile_total_le p v u⟩
  exact ⟨finiteCopyProfile_old p v u,
    finiteCopyProfile_copied_marginal p v u, finiteCopyProfile_total p v u⟩

/-- The original indexed profile is preserved exactly. -/
theorem CopyProfileRelation.project [Fintype ι] {v u : Coordinate ι}
    {x : Profile ι} {y : Profile (Option ι)} (h : CopyProfileRelation v u x y) :
    project some y = x := by
  funext s
  exact h.1 s

/-- The copy has the same entropy as the observed tuple being copied. -/
theorem CopyProfileRelation.copy_entropy [Fintype ι] {v u : Coordinate ι}
    {x : Profile ι} {y : Profile (Option ι)} (h : CopyProfileRelation v u x y) :
    y {none} = x v := by
  simpa using h.2.1 ∅ (Finset.empty_subset u)

/-- Exact full entropy increment, before any tightening. -/
theorem CopyProfileRelation.added_entropy [Fintype ι] {v u : Coordinate ι}
    {x : Profile ι} {y : Profile (Option ι)} (h : CopyProfileRelation v u x y) :
    y Finset.univ - y ((Finset.univ : Coordinate ι).image some) = x (v ∪ u) - x u := by
  rw [h.1, h.2.2]
  ring

/-- The copy is conditionally independent of the whole original tuple given
its original conditioning subtuple. This is an entropy identity in the actual
AE cone, with no assumption of a finite realization of the limiting profile. -/
theorem CopyProfileRelation.conditional_independence [Fintype ι]
    {v u : Coordinate ι} {x : Profile ι} {y : Profile (Option ι)}
    (h : CopyProfileRelation v u x y) :
    conditionalMutualInfo y {none} ((Finset.univ : Coordinate ι).image some)
      (u.image some) = 0 := by
  have hsub : u.image some ⊆ (Finset.univ : Coordinate ι).image some :=
    Finset.image_subset_image (Finset.subset_univ u)
  have hu : insert none ((Finset.univ : Coordinate ι).image some) =
      (Finset.univ : Coordinate (Option ι)) := by
    ext i
    cases i <;> simp
  have hu2 : (Finset.univ : Coordinate (Option ι)) ∪ u.image some = Finset.univ :=
    Finset.union_eq_left.mpr (Finset.subset_univ _)
  simp only [conditionalMutualInfo, Finset.singleton_union,
    Finset.union_eq_left.mpr hsub, hu, hu2]
  rw [h.2.1 u (Finset.Subset.refl u), h.1, h.1, h.2.2]
  ring

/-- The total-entropy bound also survives the limiting construction. -/
theorem CopyProfileRelation.total_le [Fintype ι] {v u : Coordinate ι}
    {x : Profile ι} {y : Profile (Option ι)} (h : CopyProfileRelation v u x y)
    (hx : x ∈ AlmostEntropic ι) :
    y Finset.univ ≤ 2 * x Finset.univ := by
  rw [h.2.2]
  have hm := almostEntropic_mono hx (Finset.subset_univ (v ∪ u))
  have hn := almostEntropic_nonneg hx u
  linarith

end DiscreteEntropy.Indexed
