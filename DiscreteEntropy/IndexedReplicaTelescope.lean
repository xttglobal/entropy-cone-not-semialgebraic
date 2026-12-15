/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.IndexedReplicaStep

/-! Compatible finite-depth replicas in the literal almost-entropic closure.
Each new sample copies D over BC and every preceding sample. The retained
copy rows supply the information telescope; no exchangeability, finite-face
density, private tightening, or unproved extension operation is assumed. -/
noncomputable section
open scoped Classical
namespace DiscreteEntropy.Indexed
universe u
variable {ι : Type u}
local instance : DecidableEq (Option ι) := Classical.decEq _

/-- After n steps, original coordinates are nested in n Option layers. -/
@[reducible] def ReplicaIndex (ι : Type u) : ℕ → Type u
  | 0 => ι
  | n + 1 => Option (ReplicaIndex ι n)

instance replicaIndexFintype [Fintype ι] (n : ℕ) : Fintype (ReplicaIndex ι n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype ι)
  | succ n ih => exact inferInstanceAs (Fintype (Option (ReplicaIndex ι n)))

/-- The exact embedding of every old coordinate after n copy steps. -/
def replicaOriginal : (n : ℕ) → ι → ReplicaIndex ι n
  | 0 => id
  | n + 1 => fun i => some (replicaOriginal n i)

/-- The tuple of all genuinely added copy coordinates. -/
def replicaCopies : (n : ℕ) → Coordinate (ReplicaIndex ι n)
  | 0 => ∅
  | n + 1 => insert none ((replicaCopies n).image some)

theorem replicaOriginal_injective (n : ℕ) : Function.Injective (replicaOriginal (ι := ι) n) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih =>
    intro a b h
    apply ih
    exact Option.some.inj h

theorem replicaOriginal_image_succ (n : ℕ) (s : Coordinate ι) :
    s.image (replicaOriginal (n + 1)) = (s.image (replicaOriginal n)).image some := by
  rw [Finset.image_image]
  rfl

/-- Copied conditioning-subtuple rows identify each conditional gain exactly. -/
theorem CopyProfileRelation.copy_conditional_information_eq [Fintype ι]
    {v u : Coordinate ι} {x : Profile ι} {y : Profile (Option ι)}
    (h : CopyProfileRelation v u x y) (s t : Coordinate ι) (hst : s ∪ t ⊆ u) :
    conditionalMutualInfo y (s.image some) {none} (t.image some) =
      conditionalMutualInfo x s v t := by
  have ht : t ⊆ u := Finset.subset_union_right.trans hst
  simp only [conditionalMutualInfo, ← Finset.image_union, Finset.singleton_union,
    Finset.union_singleton]
  rw [h.1, h.2.1 t ht, h.1]
  have he : insert none (s.image some) ∪ t.image some =
      insert none ((s ∪ t).image some) := by
    simp only [Finset.image_union, Finset.insert_union]
  rw [he, h.2.1 (s ∪ t) hst]
  simp only [Finset.union_left_comm, Finset.union_comm]

/-- An accumulated tuple Markov given B keeps D independent of C and that
whole tuple, using only the original B-CI. -/
theorem accumulated_replica_ci {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (o b c d q : Coordinate ι)
    (hc : c ⊆ o) (hd : d ⊆ o)
    (hq : conditionalMutualInfo x q o b = 0)
    (hci : conditionalMutualInfo x c d b = 0) :
    conditionalMutualInfo x (c ∪ q) d b = 0 := by
  have hi := conditionalMutualInfo_observation_conditioning_subset_le hx q o b hd hc
  rw [hq] at hi
  have hn := almostEntropic_conditionalMutualInfo_nonneg hx q d (b ∪ c)
  have hz : conditionalMutualInfo x q d (b ∪ c) = 0 := by linarith
  have he := conditionalMutualInfo_chain_union x d c q b
  rw [conditionalMutualInfo_comm x d c, hci,
    conditionalMutualInfo_comm x d q, Finset.union_comm c b, hz] at he
  rw [conditionalMutualInfo_comm]
  simpa using he

/-- A new copy over BC and all prior samples preserves the joint Markov
condition of the accumulated tuple, not just separate pairwise conditions. -/
theorem CopyProfileRelation.accumulated_replica_markov [Fintype ι]
    {x : Profile ι} {y : Profile (Option ι)} (hy : y ∈ AlmostEntropic (Option ι))
    (o b c d q : Coordinate ι)
    (h : CopyProfileRelation d (b ∪ (c ∪ q)) x y)
    (hq : conditionalMutualInfo x q o b = 0)
    (hci : conditionalMutualInfo x (c ∪ q) d b = 0) :
    conditionalMutualInfo y (insert none (q.image some)) (o.image some) (b.image some) = 0 := by
  have hnew := h.conditional_independence_of_original_ci hci
  have hi := conditionalMutualInfo_observation_conditioning_subset_le hy {none}
    ((Finset.univ : Coordinate ι).image some) (b.image some)
    (Finset.image_subset_image (Finset.subset_univ o))
    (Finset.image_subset_image (Finset.subset_univ q))
  rw [hnew] at hi
  have hn := almostEntropic_conditionalMutualInfo_nonneg hy {none} (o.image some)
    (b.image some ∪ q.image some)
  have hz : conditionalMutualInfo y {none} (o.image some)
      (b.image some ∪ q.image some) = 0 := by linarith
  have he := conditionalMutualInfo_chain_union y (o.image some) (q.image some) {none}
    (b.image some)
  rw [conditionalMutualInfo_comm y (o.image some) (q.image some),
    h.old_conditionalMutualInfo, hq,
    conditionalMutualInfo_comm y (o.image some) {none},
    Finset.union_comm (q.image some) (b.image some), hz] at he
  rw [conditionalMutualInfo_comm]
  simpa only [Finset.union_singleton, zero_add] using he

/-- The new copy's exact conditional-information gain telescopes the original
D information after conditioning on every preceding sample. -/
theorem CopyProfileRelation.replica_information_increment [Fintype ι]
    {x : Profile ι} {y : Profile (Option ι)} (c d b q : Coordinate ι)
    (h : CopyProfileRelation d (b ∪ (c ∪ q)) x y) :
    conditionalMutualInfo y (c.image some) (insert none (q.image some)) ∅ =
      conditionalMutualInfo x c q ∅ + conditionalMutualInfo x c d q := by
  have he := conditionalMutualInfo_chain_union y (c.image some) (q.image some) {none} ∅
  rw [Finset.union_empty] at he
  rw [Finset.union_singleton] at he
  rw [h.copy_conditional_information_eq c q Finset.subset_union_right] at he
  have ho := h.old_conditionalMutualInfo c q ∅
  simp only [Finset.image_empty] at ho
  rwa [ho] at he

/-- A joint whole-original Markov tuple supplies the local decoder defects. -/
theorem replica_decoder_residual_le {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (o a b c d q : Coordinate ι)
    (ha : a ⊆ o) (hc : c ⊆ o) (hd : d ⊆ o)
    (hq : conditionalMutualInfo x q o b = 0)
    (hB : x (b ∪ (a ∪ c ∪ d)) - x (a ∪ c ∪ d) = 0)
    (hD : x (d ∪ (a ∪ b)) - x (a ∪ b) = 0) :
    x (b ∪ (c ∪ d ∪ q)) - x (c ∪ d ∪ q) ≤
      conditionalMutualInfo x a b c + conditionalMutualInfo x a b d +
      conditionalMutualInfo x c d q := by
  have local_zero : ∀ w : Coordinate ι, w ⊆ o →
      conditionalMutualInfo x a q (b ∪ w) = 0 := by
    intro w hw
    have hi := conditionalMutualInfo_observation_conditioning_subset_le hx q o b ha hw
    rw [hq] at hi
    have hn := almostEntropic_conditionalMutualInfo_nonneg hx q a (b ∪ w)
    rw [conditionalMutualInfo_comm]
    linarith
  exact conditional_decoder_residual_le_output_information hx a b c d q
    hB hD (local_zero c hc) (local_zero d hd)


/-- The residual decoder entropy of the original B after old CD and a
specified tuple of raw replicas have been observed. -/
def replicaResidual (x : Profile ι) (b c d q : Coordinate ι) : ℝ :=
  x (b ∪ (c ∪ d ∪ q)) - x (c ∪ d ∪ q)

/-- A finite-depth compatible chain consists of actual AE extensions, each
copying the same original D over BC and every preceding sample. -/
def CompatibleReplicaChain [Fintype ι] (x : Profile ι) (b c d : Coordinate ι) :
    (n : ℕ) → Profile (ReplicaIndex ι n) → Prop
  | 0, y => y = x
  | n + 1, z => ∃ y ∈ AlmostEntropic (ReplicaIndex ι n),
      CompatibleReplicaChain x b c d n y ∧
      CopyProfileRelation (d.image (replicaOriginal n))
        (b.image (replicaOriginal n) ∪
          (c.image (replicaOriginal n) ∪ replicaCopies n)) y z

/-- Scalar induction on the actual residual and information gain. -/
theorem replica_budget_step (n : ℕ) (R Rnext P I Inext e : ℝ)
    (hbudget : (n : ℝ) * (R - P) ≤ I)
    (hmono : Rnext ≤ R) (hdecoder : R - P ≤ e) (hgain : Inext = I + e) :
    ((n + 1 : ℕ) : ℝ) * (Rnext - P) ≤ Inext := by
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hmono P)
    (show (0 : ℝ) ≤ n by positivity)
  have hr : Rnext - P ≤ e := (sub_le_sub_right hmono P).trans hdecoder
  rw [Nat.cast_add, Nat.cast_one]
  rw [hgain]
  nlinarith

/-- Equal old profile rows retain all projected conditional informations. -/
theorem replica_original_information {κ : Type*} (f : ι → κ)
    (x : Profile ι) (y : Profile κ) (hold : ∀ s, y (s.image f) = x s)
    (a b c : Coordinate ι) :
    conditionalMutualInfo y (a.image f) (b.image f) (c.image f) =
      conditionalMutualInfo x a b c := by
  have hp : project f y = x := funext hold
  rw [← conditionalMutualInfo_project, hp]

/-- Actual compatible AE chains exist at every finite depth. Besides their
literal copy relations they retain the whole original profile, a joint Markov
condition, the accumulated information budget, and exact raw total entropy. -/
theorem almostEntropic_compatible_replica_chain [Fintype ι]
    {x : Profile ι} (hx : x ∈ AlmostEntropic ι) (a b c d : Coordinate ι)
    (hB : x (b ∪ (a ∪ c ∪ d)) - x (a ∪ c ∪ d) = 0)
    (hD : x (d ∪ (a ∪ b)) - x (a ∪ b) = 0)
    (hci : conditionalMutualInfo x c d b = 0) (n : ℕ) :
    ∃ y ∈ AlmostEntropic (ReplicaIndex ι n),
      CompatibleReplicaChain x b c d n y ∧
      (∀ s, y (s.image (replicaOriginal n)) = x s) ∧
      conditionalMutualInfo y (replicaCopies n)
        ((Finset.univ : Coordinate ι).image (replicaOriginal n))
        (b.image (replicaOriginal n)) = 0 ∧
      (n : ℝ) * (replicaResidual y (b.image (replicaOriginal n))
        (c.image (replicaOriginal n)) (d.image (replicaOriginal n)) (replicaCopies n) -
          conditionalMutualInfo x a b c - conditionalMutualInfo x a b d) ≤
        conditionalMutualInfo y (c.image (replicaOriginal n)) (replicaCopies n) ∅ ∧
      y Finset.univ = x Finset.univ + (n : ℝ) * (x (d ∪ b) - x b) := by
  induction n with
  | zero =>
    refine ⟨x, hx, rfl, ?_, ?_, ?_, ?_⟩
    · intro s
      simp [replicaOriginal, Finset.image_id]
    · simp [replicaCopies, replicaOriginal, conditionalMutualInfo]
    · simp [replicaCopies, replicaOriginal, conditionalMutualInfo]
    · simp
  | succ n ih =>
    obtain ⟨y, hy, hchain, hold, hmarkov, hbudget, htotal⟩ := ih
    let f : ι → ReplicaIndex ι n := replicaOriginal n
    let o := (Finset.univ : Coordinate ι).image f
    let an := a.image f
    let bn := b.image f
    let cn := c.image f
    let dn := d.image f
    let qn : Coordinate (ReplicaIndex ι n) := replicaCopies n
    have holdf : ∀ s, y (s.image f) = x s := hold
    have hinfo := replica_original_information f x y hold
    have hciy : conditionalMutualInfo y cn dn bn = 0 := by
      change conditionalMutualInfo y (c.image f) (d.image f) (b.image f) = 0
      rw [hinfo]
      exact hci
    have hmarkovy : conditionalMutualInfo y qn o bn = 0 := hmarkov
    have hnextci := accumulated_replica_ci hy o bn cn dn qn
      (Finset.image_subset_image (Finset.subset_univ c))
      (Finset.image_subset_image (Finset.subset_univ d)) hmarkovy hciy
    obtain ⟨z, hz, hcopy⟩ := almostEntropic_conditional_copy hy dn (bn ∪ (cn ∪ qn))
    have hnewmarkov := hcopy.accumulated_replica_markov hz o bn cn dn qn
      hmarkovy hnextci
    have hBy : y (bn ∪ (an ∪ cn ∪ dn)) - y (an ∪ cn ∪ dn) = 0 := by
      simpa only [an, bn, cn, dn, ← Finset.image_union, holdf] using hB
    have hDy : y (dn ∪ (an ∪ bn)) - y (an ∪ bn) = 0 := by
      simpa only [an, bn, dn, ← Finset.image_union, holdf] using hD
    have hdecoder := replica_decoder_residual_le hy o an bn cn dn qn
      (Finset.image_subset_image (Finset.subset_univ a))
      (Finset.image_subset_image (Finset.subset_univ c))
      (Finset.image_subset_image (Finset.subset_univ d)) hmarkovy hBy hDy
    have hmono : replicaResidual z (bn.image some) (cn.image some) (dn.image some)
        (insert none (qn.image some)) ≤ replicaResidual y bn cn dn qn := by
      have hm := conditionalEntropy_conditioning_union_le hz (bn.image some) {none}
        ((cn ∪ dn ∪ qn).image some)
      simpa only [replicaResidual, Finset.image_union, Finset.union_insert,
        Finset.insert_union, Finset.singleton_union, ← Finset.image_union, hcopy.1] using hm
    have hgain := hcopy.replica_information_increment cn dn bn qn
    have hb : (n : ℝ) * (replicaResidual y bn cn dn qn -
        (conditionalMutualInfo x a b c + conditionalMutualInfo x a b d)) ≤
        conditionalMutualInfo y cn qn ∅ := by
      simpa only [sub_sub] using hbudget
    have hdec : replicaResidual y bn cn dn qn -
        (conditionalMutualInfo x a b c + conditionalMutualInfo x a b d) ≤
        conditionalMutualInfo y cn dn qn := by
      rw [hinfo a b c, hinfo a b d] at hdecoder
      change replicaResidual y bn cn dn qn ≤ _ at hdecoder
      linarith
    have hbnext := replica_budget_step n _ _ _ _ _ _ hb hmono hdec hgain
    have ht := hcopy.total_of_original_ci hnextci
    refine ⟨z, hz, ⟨y, hy, hchain, hcopy⟩, ?_, ?_, ?_, ?_⟩
    · intro s
      rw [replicaOriginal_image_succ, hcopy.1, hold]
    · rw [replicaOriginal_image_succ n Finset.univ, replicaOriginal_image_succ n b]
      simpa only [replicaCopies, o, bn, qn, f] using hnewmarkov
    · rw [replicaOriginal_image_succ n b, replicaOriginal_image_succ n c,
        replicaOriginal_image_succ n d]
      simpa only [replicaCopies, sub_sub, bn, cn, dn, qn, f] using hbnext
    · rw [ht, htotal]
      have he : y (dn ∪ bn) - y bn = x (d ∪ b) - x b := by
        simp only [dn, bn, ← Finset.image_union, holdf]
      rw [add_sub_assoc, he]
      push_cast
      ring

/-- The final information gain completes the finite-depth budget. -/
theorem replica_budget_finish {x : Profile ι} (hx : x ∈ AlmostEntropic ι)
    (c d q : Coordinate ι) (n : ℕ) (R P : ℝ)
    (hbudget : (n : ℝ) * (R - P) ≤ conditionalMutualInfo x c q ∅)
    (hdecoder : R - P ≤ conditionalMutualInfo x c d q) :
    R ≤ P + x c / ((n : ℝ) + 1) := by
  have hc := conditionalMutualInfo_chain_union x c q d ∅
  have hm := conditionalMutualInfo_le_conditionalEntropy hx c (q ∪ d) ∅
  rw [Finset.union_empty] at hc
  rw [Finset.union_empty, almostEntropic_empty hx] at hm
  have hb : ((n : ℝ) + 1) * (R - P) ≤ x c := by linarith
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hf : R - P ≤ x c / ((n : ℝ) + 1) :=
    (le_div_iff₀ hp).mpr (by nlinarith [hb])
  linarith

/-- Every actual almost-entropic source with the two recoveries and B-CI has
an actual finite-depth compatible replica extension with residual at most
p+r+H(C)/(k+1). Every original entropy row is preserved, all replicas are
jointly Markov given B, and no private tightening is used. -/
theorem almostEntropic_replica_residual_le [Fintype ι]
    {x : Profile ι} (hx : x ∈ AlmostEntropic ι) (a b c d : Coordinate ι)
    (hB : x (b ∪ (a ∪ c ∪ d)) - x (a ∪ c ∪ d) = 0)
    (hD : x (d ∪ (a ∪ b)) - x (a ∪ b) = 0)
    (hci : conditionalMutualInfo x c d b = 0) (k : ℕ) :
    ∃ y ∈ AlmostEntropic (ReplicaIndex ι k),
      CompatibleReplicaChain x b c d k y ∧
      (∀ s, y (s.image (replicaOriginal k)) = x s) ∧
      conditionalMutualInfo y (replicaCopies k)
        ((Finset.univ : Coordinate ι).image (replicaOriginal k))
        (b.image (replicaOriginal k)) = 0 ∧
      y Finset.univ = x Finset.univ + (k : ℝ) * (x (d ∪ b) - x b) ∧
      replicaResidual y (b.image (replicaOriginal k)) (c.image (replicaOriginal k))
        (d.image (replicaOriginal k)) (replicaCopies k) ≤
        conditionalMutualInfo x a b c + conditionalMutualInfo x a b d +
          x c / ((k : ℝ) + 1) := by
  obtain ⟨y, hy, hchain, hold, hmarkov, hbudget, htotal⟩ :=
    almostEntropic_compatible_replica_chain hx a b c d hB hD hci k
  let f : ι → ReplicaIndex ι k := replicaOriginal k
  have holdf : ∀ s, y (s.image f) = x s := hold
  have hinfo := replica_original_information f x y hold
  have hBy : y (b.image f ∪ (a.image f ∪ c.image f ∪ d.image f)) -
      y (a.image f ∪ c.image f ∪ d.image f) = 0 := by
    simpa only [← Finset.image_union, holdf] using hB
  have hDy : y (d.image f ∪ (a.image f ∪ b.image f)) -
      y (a.image f ∪ b.image f) = 0 := by
    simpa only [← Finset.image_union, holdf] using hD
  have hd := replica_decoder_residual_le hy _ _ _ _ _ _
    (Finset.image_subset_image (Finset.subset_univ a))
    (Finset.image_subset_image (Finset.subset_univ c))
    (Finset.image_subset_image (Finset.subset_univ d)) hmarkov hBy hDy
  rw [hinfo a b c, hinfo a b d] at hd
  have hb : (k : ℝ) * (replicaResidual y (b.image f) (c.image f) (d.image f)
      (replicaCopies k) - (conditionalMutualInfo x a b c + conditionalMutualInfo x a b d)) ≤
      conditionalMutualInfo y (c.image f) (replicaCopies k) ∅ := by
    simpa only [sub_sub] using hbudget
  have hdec : replicaResidual y (b.image f) (c.image f) (d.image f) (replicaCopies k) -
      (conditionalMutualInfo x a b c + conditionalMutualInfo x a b d) ≤
      conditionalMutualInfo y (c.image f) (d.image f) (replicaCopies k) := by
    change replicaResidual y (b.image f) (c.image f) (d.image f) (replicaCopies k) ≤ _ at hd
    linarith
  have hf := replica_budget_finish hy (c.image f) (d.image f) (replicaCopies k) k _ _ hb hdec
  refine ⟨y, hy, hchain, hold, hmarkov, htotal, ?_⟩
  simpa only [holdf, f] using hf

end DiscreteEntropy.Indexed
