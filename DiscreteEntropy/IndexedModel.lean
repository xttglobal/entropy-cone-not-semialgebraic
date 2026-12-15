/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.Shannon

/-! Actual finite-law entropy profiles over arbitrary index types. This adds
five- and six-variable support without changing the four-variable model.
AlmostEntropic is literally the topological closure of actual natural-valued
joint laws, with every marginal drawn from the same joint law. -/
noncomputable section
open scoped BigOperators Classical

namespace DiscreteEntropy.Indexed
open Foundations.Entropy
open Foundations.Entropy.FiniteLaw

abbrev Coordinate (ι : Type*) := Finset ι
abbrev Profile (ι : Type*) := Coordinate ι → ℝ
abbrev NatTuple (ι : Type*) := ι → ℕ

variable {ι : Type*}

/-- The actual joint marginal, with the same joint law for every coordinate. -/
def marginal {α : ι → Type*} (p : FiniteLaw ((i : ι) → α i))
    (s : Coordinate ι) : FiniteLaw ((i : s) → α i.val) :=
  map (fun x i => x i.val) p

def entropyProfile {α : ι → Type*} (p : FiniteLaw ((i : ι) → α i)) :
    Profile ι := fun s => entropy (marginal p s)

def Entropic (ι : Type*) : Set (Profile ι) := {x | ∃ p : FiniteLaw (NatTuple ι), entropyProfile p = x}

def AlmostEntropic (ι : Type*) : Set (Profile ι) := closure (Entropic ι)

@[simp] theorem entropyProfile_nonneg {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (s : Coordinate ι) :
    0 ≤ entropyProfile p s := entropy_nonneg _

@[simp] theorem entropyProfile_empty {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) : entropyProfile p ∅ = 0 := by
  have hc : (fun x : (i : ι) → α i => fun i : (∅ : Coordinate ι) => x i.val) =
      (fun _ => (fun i : (∅ : Coordinate ι) => False.elim (Finset.notMem_empty _ i.property))) := by
    funext x i
    exact False.elim (Finset.notMem_empty _ i.property)
  simp [entropyProfile, marginal, hc]

@[simp] theorem entropyProfile_dirac {α : ι → Type*}
    (a : (i : ι) → α i) : entropyProfile (dirac a) = 0 := by
  funext s
  have he : marginal (dirac a) s = dirac (fun i : s => a i.val) := by
    apply FiniteLaw.ext
    exact PMF.pure_map _ _
  simp [entropyProfile, he]

theorem zero_mem_entropic : (0 : Profile ι) ∈ Entropic ι :=
  ⟨dirac (fun _ => 0), entropyProfile_dirac _⟩

theorem entropic_subset_almostEntropic : Entropic ι ⊆ AlmostEntropic ι := subset_closure

theorem zero_mem_almostEntropic : (0 : Profile ι) ∈ AlmostEntropic ι :=
  entropic_subset_almostEntropic zero_mem_entropic

theorem isClosed_almostEntropic : IsClosed (AlmostEntropic ι) := isClosed_closure

/-- Any continuous inequality extends from actual laws to their closure. -/
theorem valid_on_almostEntropic_iff (L : Profile ι → ℝ) (hL : Continuous L) :
    (∀ x ∈ AlmostEntropic ι, 0 ≤ L x) ↔ (∀ x ∈ Entropic ι, 0 ≤ L x) := by
  constructor
  · intro h x hx
    exact h x (entropic_subset_almostEntropic hx)
  · intro h x hx
    exact (closure_minimal h (isClosed_le continuous_const hL)) hx

theorem linear_valid_on_almostEntropic_iff (L : Profile ι →L[ℝ] ℝ) :
    (∀ x ∈ AlmostEntropic ι, 0 ≤ L x) ↔ (∀ x ∈ Entropic ι, 0 ≤ L x) :=
  valid_on_almostEntropic_iff L L.continuous

theorem almostEntropic_nonneg {x : Profile ι} (hx : x ∈ AlmostEntropic ι)
    (s : Coordinate ι) : 0 ≤ x s := by
  apply (valid_on_almostEntropic_iff (fun x => x s) (continuous_apply s)).mpr
    (fun y hy => ?_) x hx
  obtain ⟨p, rfl⟩ := hy
  exact entropyProfile_nonneg p s

theorem almostEntropic_empty {x : Profile ι} (hx : x ∈ AlmostEntropic ι) : x ∅ = 0 := by
  have hs : Entropic ι ⊆ {x : Profile ι | x ∅ = 0} := by
    rintro x ⟨p, rfl⟩
    exact entropyProfile_empty p
  exact (closure_minimal hs (isClosed_eq (continuous_apply ∅) continuous_const)) hx

/-- Relabelling observed values injectively preserves every marginal entropy. -/
theorem entropyProfile_map_injOn {α β : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (f : (i : ι) → α i → β i)
    (hf : ∀ i, Set.InjOn (f i) (p.support.image (fun x => x i) : Set (α i))) :
    entropyProfile (map (fun x i => f i (x i)) p) = entropyProfile p := by
  classical
  funext s
  have hm : marginal (map (fun x i => f i (x i)) p) s =
      map (fun x i => f i.val (x i)) (marginal p s) := by
    simp [marginal, Function.comp_def]
  change entropy _ = entropy _
  rw [hm]
  apply entropy_map_of_injOn
  intro x hx y hy he
  rw [marginal, support_map] at hx hy
  simp only [Finset.mem_coe, Finset.mem_image] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  funext i
  apply hf i.val (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
  exact congrFun he i

def observedValues {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (i : ι) : Finset (α i) :=
  p.support.image (fun x => x i)

/-- Only observed values need labels, so even an infinite ambient alphabet is allowed. -/
def encodeObserved {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (i : ι) (a : α i) : ℕ :=
  if ha : a ∈ observedValues p i then
    ((observedValues p i).equivFin ⟨a, ha⟩).val else 0

theorem encodeObserved_injOn {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (i : ι) :
    Set.InjOn (encodeObserved p i) (observedValues p i : Set (α i)) := by
  intro a ha b hb he
  simp only [Finset.mem_coe] at ha hb
  simp only [encodeObserved, dif_pos ha, dif_pos hb] at he
  have h := (observedValues p i).equivFin.injective (Fin.ext he)
  exact congrArg Subtype.val h

/-- Every finite-support law over arbitrary alphabets is represented literally
by a finite-support law on natural-valued tuples. No rational approximation is used. -/
theorem entropyProfile_mem_entropic {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) : entropyProfile p ∈ Entropic ι := by
  refine ⟨map (fun x i => encodeObserved p i (x i)) p, ?_⟩
  exact entropyProfile_map_injOn p (encodeObserved p) (encodeObserved_injOn p)

/-- A joint source and indexed observables are covered, with arbitrary alphabets. -/
theorem observableProfile_mem_entropic {Ω : Type*} {α : ι → Type*}
    (p : FiniteLaw Ω) (X : (i : ι) → Ω → α i) :
    entropyProfile (map (fun ω i => X i ω) p) ∈ Entropic ι :=
  entropyProfile_mem_entropic _

theorem entropyProfile_mono {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) {s t : Coordinate ι} (hst : s ⊆ t) :
    entropyProfile p s ≤ entropyProfile p t := by
  let restrict : ((i : t) → α i.val) → ((i : s) → α i.val) :=
    fun x i => x ⟨i.val, hst i.property⟩
  have he : marginal p s = map restrict (marginal p t) := by
    simp [marginal, restrict, Function.comp_def]
  change entropy _ ≤ entropy _
  rw [he]
  exact entropy_map_le _ _

theorem almostEntropic_mono {x : Profile ι} (hx : x ∈ AlmostEntropic ι)
    {s t : Coordinate ι} (hst : s ⊆ t) : x s ≤ x t := by
  have hc : Continuous (fun x : Profile ι => x t - x s) :=
    (continuous_apply t).sub (continuous_apply s)
  have h : 0 ≤ x t - x s := (valid_on_almostEntropic_iff _ hc).mpr (by
    rintro y ⟨p, rfl⟩
    exact sub_nonneg.mpr (entropyProfile_mono p hst)) x hx
  exact sub_nonneg.mp h

/-- Jointly observing two overlapping subtuples is exactly observing their union. -/
theorem entropy_joint_restrictions {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (s t : Coordinate ι) :
    entropy (map (fun x => ((fun i : s => x i.val), (fun i : t => x i.val))) p) =
      entropyProfile p (s ∪ t) := by
  let split : ((i : (s ∪ t : Coordinate ι)) → α i.val) →
      (((i : s) → α i.val) × ((i : t) → α i.val)) :=
    fun x => ((fun i => x ⟨i.val, Finset.mem_union_left _ i.property⟩),
      (fun i => x ⟨i.val, Finset.mem_union_right _ i.property⟩))
  let glue : (((i : s) → α i.val) × ((i : t) → α i.val)) →
      ((i : (s ∪ t : Coordinate ι)) → α i.val) := fun x i =>
    if hi : i.val ∈ s then x.1 ⟨i.val, hi⟩
    else x.2 ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi⟩
  change entropy _ = entropy (map
    (fun (x : (i : ι) → α i) (i : (s ∪ t : Coordinate ι)) => x i.val) p)
  symm
  apply entropy_map_eq_of_mutual_factorization p _ _ split glue
  · rfl
  · funext x i
    simp only [Function.comp_apply, glue]
    split_ifs <;> rfl

theorem entropy_joint_restrictions_of_subset {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) {s t : Coordinate ι} (hts : t ⊆ s) :
    entropy (map (fun x => ((fun i : s => x i.val), (fun i : t => x i.val))) p) =
      entropyProfile p s := by
  rw [entropy_joint_restrictions, Finset.union_eq_left.mpr hts]

/-- Submodularity is proved from the same joint law, with actual intersection marginals. -/
theorem entropyProfile_submodularity {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (s t : Coordinate ι) :
    entropyProfile p (s ∪ t) + entropyProfile p (s ∩ t) ≤
      entropyProfile p s + entropyProfile p t := by
  let q := map (fun x => (((fun i : s => x i.val), (fun i : t => x i.val)),
      (fun i : (s ∩ t : Coordinate ι) => x i.val))) p
  let addIntersection : (((i : s) → α i.val) × ((i : t) → α i.val)) →
      ((((i : s) → α i.val) × ((i : t) → α i.val)) × ((i : (s ∩ t : Coordinate ι)) → α i.val)) :=
    fun x => (x, fun i => x.1 ⟨i.val, (Finset.mem_inter.mp i.property).1⟩)
  have hinj : Function.Injective addIntersection := by
    intro a b h
    exact congrArg Prod.fst h
  have hq : entropy q = entropyProfile p (s ∪ t) := by
    have he : q = map addIntersection
        (map (fun x => ((fun i : s => x i.val), (fun i : t => x i.val))) p) := by
      simp [q, addIntersection, Function.comp_def]
    rw [he, entropy_map_of_injective _ _ hinj, entropy_joint_restrictions]
  have hz : entropy (snd q) = entropyProfile p (s ∩ t) := by
    simp [q, snd, entropyProfile, marginal, Function.comp_def]
  have hs : entropy (mapFirst Prod.fst q) = entropyProfile p s := by
    simp only [q, mapFirst, map_comp, Function.comp_def]
    exact entropy_joint_restrictions_of_subset p Finset.inter_subset_left
  have ht : entropy (mapFirst Prod.snd q) = entropyProfile p t := by
    simp only [q, mapFirst, map_comp, Function.comp_def]
    exact entropy_joint_restrictions_of_subset p Finset.inter_subset_right
  have h := Foundations.Entropy.submodularity q
  rwa [hq, hz, hs, ht] at h

theorem almostEntropic_submodularity {x : Profile ι} (hx : x ∈ AlmostEntropic ι)
    (s t : Coordinate ι) : x (s ∪ t) + x (s ∩ t) ≤ x s + x t := by
  have hc : Continuous (fun x : Profile ι => x s + x t - (x (s ∪ t) + x (s ∩ t))) :=
    ((continuous_apply s).add (continuous_apply t)).sub
      ((continuous_apply (s ∪ t)).add (continuous_apply (s ∩ t)))
  have h : 0 ≤ x s + x t - (x (s ∪ t) + x (s ∩ t)) :=
    (valid_on_almostEntropic_iff _ hc).mpr (by
      rintro y ⟨p, rfl⟩
      exact sub_nonneg.mpr (entropyProfile_submodularity p s t)) x hx
  exact sub_nonneg.mp h

/-- The usual entropy-coordinate formula I(X_s;X_t | X_u). -/
def conditionalMutualInfo (x : Profile ι) (s t u : Coordinate ι) : ℝ :=
  x (s ∪ u) + x (t ∪ u) - x u - x (s ∪ t ∪ u)

theorem almostEntropic_conditionalMutualInfo_nonneg {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (s t u : Coordinate ι) :
    0 ≤ conditionalMutualInfo x s t u := by
  have hsub := almostEntropic_submodularity hx (s ∪ u) (t ∪ u)
  have hmono : x u ≤ x ((s ∪ u) ∩ (t ∪ u)) :=
    almostEntropic_mono hx (by
      intro i hi
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ hi, Finset.mem_union_right _ hi⟩)
  have he : (s ∪ u) ∪ (t ∪ u) = s ∪ t ∪ u := by
    ext i
    simp only [Finset.mem_union]
    tauto
  rw [he] at hsub
  unfold conditionalMutualInfo
  linarith

theorem entropyProfile_conditionalMutualInfo_nonneg {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (s t u : Coordinate ι) :
    0 ≤ conditionalMutualInfo (entropyProfile p) s t u :=
  almostEntropic_conditionalMutualInfo_nonneg
    (entropic_subset_almostEntropic (entropyProfile_mem_entropic p)) s t u

theorem almostEntropic_conditionalEntropy_nonneg {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (s u : Coordinate ι) : 0 ≤ x (s ∪ u) - x u :=
  sub_nonneg.mpr (almostEntropic_mono hx Finset.subset_union_right)


/-- Retaining/repeating coordinates is a continuous operation on profiles. -/
def project {κ : Type*} (f : κ → ι) (x : Profile ι) : Profile κ :=
  fun s => x (s.image f)

theorem continuous_project {κ : Type*} (f : κ → ι) : Continuous (project f) :=
  continuous_pi fun s => continuous_apply (s.image f)

/-- The projected coordinates are the marginals of a single actual joint law.
Injectivity of f is unnecessary: repeated observations carry the same information. -/
theorem entropyProfile_map_coordinates {κ : Type*} (f : κ → ι)
    (p : FiniteLaw (NatTuple ι)) :
    entropyProfile (map (fun x j => x (f j)) p) = project f (entropyProfile p) := by
  funext s
  let restrict : ((i : s.image f) → ℕ) → ((j : s) → ℕ) :=
    fun x j => x ⟨f j.val, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩
  have hinj : Function.Injective restrict := by
    intro x y he
    funext i
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp i.property
    have h := congrFun he (⟨j, hj⟩ : s)
    simpa only [restrict, hji] using h
  have hm : marginal (map (fun x j => x (f j)) p) s =
      map restrict (marginal p (s.image f)) := by
    simp [marginal, restrict, Function.comp_def]
  change entropy _ = entropy _
  rw [hm, entropy_map_of_injective _ _ hinj]

theorem entropic_project {κ : Type*} (f : κ → ι) {x : Profile ι}
    (hx : x ∈ Entropic ι) : project f x ∈ Entropic κ := by
  obtain ⟨p, hp⟩ := hx
  change ∃ q : FiniteLaw (NatTuple κ), entropyProfile q = project f x
  refine ⟨map (fun (z : NatTuple ι) (j : κ) => z (f j)) p, ?_⟩
  rw [entropyProfile_map_coordinates, hp]

theorem almostEntropic_project {κ : Type*} (f : κ → ι) {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) : project f x ∈ AlmostEntropic κ := by
  have hs : Entropic ι ⊆ project f ⁻¹' AlmostEntropic κ := by
    intro y hy
    exact entropic_subset_almostEntropic (entropic_project f hy)
  exact (closure_minimal hs
    (isClosed_almostEntropic.preimage (continuous_project f))) hx

/-- The entropy profile conditioned on an observed coordinate tuple. -/
def conditioned (x : Profile ι) (u : Coordinate ι) : Profile ι :=
  fun s => x (s ∪ u) - x u

theorem continuous_conditioned (u : Coordinate ι) :
    Continuous (fun x : Profile ι => conditioned x u) :=
  continuous_pi fun s => (continuous_apply (s ∪ u)).sub (continuous_apply u)

/-- Joint law pairing the entire original tuple with its conditioning tuple. -/
def conditioningJoint {α : ι → Type*} (p : FiniteLaw ((i : ι) → α i))
    (u : Coordinate ι) : FiniteLaw (((i : ι) → α i) × ((i : u) → α i.val)) :=
  map (fun x => (x, fun i : u => x i.val)) p

/-- Every conditioned marginal is obtained from the same conditional joint
tuple law. This is an exact finite probability-weighted profile identity. -/
theorem conditioned_entropyProfile_eq_sum {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (u s : Coordinate ι) :
    conditioned (entropyProfile p) u s =
      ∑ y ∈ (snd (conditioningJoint p u)).support.attach,
        (snd (conditioningJoint p u)).mass y *
          entropyProfile (conditional (conditioningJoint p u) y y.property) s := by
  let q := conditioningJoint p u
  let observe : ((i : ι) → α i) → ((i : s) → α i.val) := fun x i => x i.val
  have hj : entropy (mapFirst observe q) = entropyProfile p (s ∪ u) := by
    change entropy (mapFirst observe (conditioningJoint p u)) = _
    simp only [mapFirst, conditioningJoint, map_comp, Function.comp_def]
    exact entropy_joint_restrictions p s u
  have hs : entropy (snd (mapFirst observe q)) = entropyProfile p u := by
    simp [q, observe, conditioningJoint, snd, mapFirst, entropyProfile,
      marginal, Function.comp_def]
  have hc := chain_rule (mapFirst observe q)
  rw [hj, hs] at hc
  change entropyProfile p (s ∪ u) - entropyProfile p u = _
  rw [hc, add_sub_cancel_left, condEntropy_mapFirst]
  rfl

/-- In particular all positive fibres have actual entropic profiles; no
common output-alphabet or rational-weight assumption is required. -/
theorem conditional_entropyProfile_mem_entropic {α : ι → Type*}
    (p : FiniteLaw ((i : ι) → α i)) (u : Coordinate ι)
    (y : (snd (conditioningJoint p u)).support) :
    entropyProfile (conditional (conditioningJoint p u) y y.property) ∈ Entropic ι :=
  entropyProfile_mem_entropic _

@[simp] theorem entropyProfile_fin4_eq {α : DiscreteEntropy.Variable → Type*}
    (p : FiniteLaw ((i : DiscreteEntropy.Variable) → α i)) :
    entropyProfile p = DiscreteEntropy.entropyProfile p := rfl

@[simp] theorem entropic_fin4_eq : Entropic (Fin 4) = DiscreteEntropy.Entropic := rfl

@[simp] theorem almostEntropic_fin4_eq :
    AlmostEntropic (Fin 4) = DiscreteEntropy.AlmostEntropic := rfl

end DiscreteEntropy.Indexed
