/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.IndexedConditioning

/-! Actual finite conditional copies, constructed from positive-fibre products.
There are no rational-weight, finite-alphabet, or assumed independence inputs. -/
noncomputable section
open scoped BigOperators Classical
namespace DiscreteEntropy.Indexed
open Foundations.Entropy
open Foundations.Entropy.FiniteLaw
variable {α β γ δ κ : Type*}

private theorem mass_map_cover (p : FiniteLaw α) (f : α → β) (A : Finset α)
    (hA : p.support ⊆ A) (b : β) :
    (map f p).mass b = ∑ a ∈ A, if f a = b then p.mass a else 0 := by
  rw [mass_map]
  apply Finset.sum_subset hA
  intro a ha hn
  simp [(mass_eq_zero p a).mpr hn]

/-- Pushforward commutes with an actual finite probability mixture. -/
theorem map_finite_mixture (I : Finset κ) (w : κ → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hs : ∑ i ∈ I, w i = 1)
    (p : κ → FiniteLaw α) (f : α → β) :
    map f (mixture I w hw hs p) = mixture I w hw hs (fun i => map f (p i)) := by
  let A := I.biUnion (fun i => (p i).support)
  have hA : ∀ i ∈ I, (p i).support ⊆ A := by
    intro i hi a ha
    exact Finset.mem_biUnion.mpr ⟨i, hi, ha⟩
  apply FiniteLaw.ext_mass
  intro b
  rw [mass_map_cover _ _ A (support_mixture_subset I w hw hs p), mass_mixture]
  simp_rw [mass_mixture]
  calc
    (∑ a ∈ A, if f a = b then ∑ i ∈ I, w i * (p i).mass a else 0) =
        ∑ a ∈ A, ∑ i ∈ I, w i * (if f a = b then (p i).mass a else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hf : f a = b <;> simp [hf]
    _ = ∑ i ∈ I, w i * (∑ a ∈ A, if f a = b then (p i).mass a else 0) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = ∑ i ∈ I, w i * (map f (p i)).mass b := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mass_map_cover _ _ A (hA i hi)]

private theorem mass_dirac_eq (y z : β) :
    (dirac y).mass z = if z = y then 1 else 0 := by
  by_cases he : z = y <;> simp [mass, dirac, PMF.pure_apply, he]

private theorem mem_support_map_of_mem (p : FiniteLaw α) (f : α → β)
    (a : α) (ha : a ∈ p.support) : f a ∈ (map f p).support := by
  rw [support_map]
  exact Finset.mem_image_of_mem f ha

private theorem exists_of_mem_support_map (p : FiniteLaw α) (f : α → β)
    (b : β) (hb : b ∈ (map f p).support) : ∃ a ∈ p.support, f a = b := by
  rw [support_map] at hb
  exact Finset.mem_image.mp hb

/-- Disintegrating and then recombining the positive fibres recovers the law. -/
theorem mixture_conditional_reconstruct (p : FiniteLaw (α × β)) :
    mixture (snd p).support.attach (fun y => (snd p).mass y)
      (fun y _ => (snd p).mass_nonneg y)
      (by rw [Finset.sum_attach]; exact sum_mass (snd p))
      (fun y => prod (conditional p y y.property) (dirac y.val)) = p := by
  apply FiniteLaw.ext_mass
  rintro ⟨a, z⟩
  rw [mass_mixture]
  calc
    (∑ y ∈ (snd p).support.attach,
        (snd p).mass y * (prod (conditional p y y.property) (dirac y.val)).mass (a, z)) =
      ∑ y ∈ (snd p).support.attach, if y.val = z then p.mass (a, z) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [mass_prod, mass_conditional, mass_dirac_eq]
      by_cases he : y.val = z
      · simp only [he, ite_true]
        have hn : (snd p).mass z ≠ 0 := (mass_pos _ (he ▸ y.property)).ne'
        field_simp
      · simp [he, Ne.symm he]
    _ = p.mass (a, z) := by
      rw [Finset.sum_attach _ (fun y : β => if y = z then p.mass (a, z) else 0)]
      by_cases hz : z ∈ (snd p).support
      · simp [hz]
      · have hp : (a, z) ∉ p.support := by
          intro hp
          exact hz (Finset.mem_product.mp (support_subset_product_marginals p hp)).2
        simp [(mass_eq_zero p (a, z)).mpr hp]

private theorem mixture_conditional_reconstruct_using (p : FiniteLaw (α × β))
    (μ : FiniteLaw β) (h : μ = snd p) :
    mixture μ.support.attach (fun y => μ.mass y)
      (fun y _ => μ.mass_nonneg y)
      (by rw [Finset.sum_attach]; exact sum_mass μ)
      (fun y => prod (conditional p y (by rw [← h]; exact y.property)) (dirac y.val)) = p := by
  subst μ
  exact mixture_conditional_reconstruct p

/-- The actual conditionally independent coupling of two laws with the same
conditioning marginal, using only normalized positive fibres. -/
def conditionalCoupling (p : FiniteLaw (α × β)) (q : FiniteLaw (γ × β))
    (h : snd p = snd q) : FiniteLaw ((α × γ) × β) :=
  mixture (snd p).support.attach (fun y => (snd p).mass y)
    (fun y _ => (snd p).mass_nonneg y)
    (by rw [Finset.sum_attach]; exact sum_mass (snd p))
    (fun y => prod (prod (conditional p y y.property)
      (conditional q y (by rw [← h]; exact y.property))) (dirac y.val))

private theorem map_first_pair_product (p : FiniteLaw α) (q : FiniteLaw γ)
    (r : FiniteLaw β) :
    map (fun z : (α × γ) × β => (z.1.1, z.2)) (prod (prod p q) r) = prod p r := by
  change map (fun z => (Prod.fst z.1, id z.2)) (prod (prod p q) r) = _
  rw [DiscreteEntropy.map_product]
  change prod (fst (prod p q)) (map id r) = _
  simp

private theorem map_second_pair_product (p : FiniteLaw α) (q : FiniteLaw γ)
    (r : FiniteLaw β) :
    map (fun z : (α × γ) × β => (z.1.2, z.2)) (prod (prod p q) r) = prod q r := by
  change map (fun z => (Prod.snd z.1, id z.2)) (prod (prod p q) r) = _
  rw [DiscreteEntropy.map_product]
  change prod (snd (prod p q)) (map id r) = _
  simp

/-- The whole old joint marginal is preserved, not only its entropy. -/
theorem conditionalCoupling_first_marginal (p : FiniteLaw (α × β))
    (q : FiniteLaw (γ × β)) (h : snd p = snd q) :
    map (fun z => (z.1.1, z.2)) (conditionalCoupling p q h) = p := by
  rw [conditionalCoupling, map_finite_mixture]
  simp_rw [map_first_pair_product]
  exact mixture_conditional_reconstruct p

/-- The other complete conditioning/observable marginal is also preserved. -/
theorem conditionalCoupling_second_marginal (p : FiniteLaw (α × β))
    (q : FiniteLaw (γ × β)) (h : snd p = snd q) :
    map (fun z => (z.1.2, z.2)) (conditionalCoupling p q h) = q := by
  rw [conditionalCoupling, map_finite_mixture]
  simp_rw [map_second_pair_product]
  exact mixture_conditional_reconstruct_using q (snd p) h

@[simp] theorem snd_conditionalCoupling (p : FiniteLaw (α × β))
    (q : FiniteLaw (γ × β)) (h : snd p = snd q) :
    snd (conditionalCoupling p q h) = snd p := by
  have he := congrArg snd (conditionalCoupling_first_marginal p q h)
  simpa only [snd, map_comp, Function.comp_def] using he

/-- Exact positive-fibre density of the constructed coupling. -/
theorem mass_conditionalCoupling (p : FiniteLaw (α × β))
    (q : FiniteLaw (γ × β)) (h : snd p = snd q) (z : β)
    (hz : z ∈ (snd p).support) (a : α) (c : γ) :
    (conditionalCoupling p q h).mass ((a, c), z) =
      (snd p).mass z * ((conditional p z hz).mass a *
        (conditional q z (by rw [← h]; exact hz)).mass c) := by
  rw [conditionalCoupling, mass_mixture]
  calc
    (∑ y ∈ (snd p).support.attach, (snd p).mass y *
      (prod (prod (conditional p y y.property)
        (conditional q y (by rw [← h]; exact y.property))) (dirac y.val)).mass ((a, c), z)) =
      ∑ y ∈ (snd p).support.attach, if y.val = z then
        (snd p).mass z * ((conditional p z hz).mass a *
          (conditional q z (by rw [← h]; exact hz)).mass c) else 0 := by
      apply Finset.sum_congr rfl
      intro y hy
      simp only [mass_prod, mass_dirac_eq]
      by_cases he : y.val = z
      · simp [he]
      · simp [he, Ne.symm he]
    _ = _ := by
      rw [Finset.sum_attach _ (fun y : β => if y = z then
        (snd p).mass z * ((conditional p z hz).mass a *
          (conditional q z (by rw [← h]; exact hz)).mass c) else 0)]
      simp [hz]

/-- Conditional independence is a literal product-law equality in every
positive conditioning fibre, with the correct two conditional factors. -/
theorem conditional_conditionalCoupling (p : FiniteLaw (α × β))
    (q : FiniteLaw (γ × β)) (h : snd p = snd q) (z : β)
    (hz : z ∈ (snd p).support) :
    conditional (conditionalCoupling p q h) z (by simpa using hz) =
      prod (conditional p z hz) (conditional q z (by rw [← h]; exact hz)) := by
  apply FiniteLaw.ext_mass
  rintro ⟨a, c⟩
  rw [mass_conditional, mass_conditionalCoupling p q h z hz,
    snd_conditionalCoupling, mass_prod]
  have hn : (snd p).mass z ≠ 0 := (mass_pos _ hz).ne'
  field_simp

private theorem condEntropy_of_snd_eq (p : FiniteLaw (α × β))
    (μ : FiniteLaw β) (h : snd p = μ) :
    condEntropy p = ∑ y ∈ μ.support.attach,
      μ.mass y * entropy (conditional p y (by rw [h]; exact y.property)) := by
  subst μ
  rfl

/-- Conditional entropy of the whole new fibre is the sum of the actual
conditional entropies of its two independent factors. -/
theorem condEntropy_conditionalCoupling (p : FiniteLaw (α × β))
    (q : FiniteLaw (γ × β)) (h : snd p = snd q) :
    condEntropy (conditionalCoupling p q h) = condEntropy p + condEntropy q := by
  rw [condEntropy_of_snd_eq (conditionalCoupling p q h) (snd p)
    (snd_conditionalCoupling p q h), condEntropy_of_snd_eq q (snd p) h.symm]
  calc
    _ = ∑ y ∈ (snd p).support.attach, (snd p).mass y *
        (entropy (conditional p y y.property) +
          entropy (conditional q y (by rw [← h]; exact y.property))) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [conditional_conditionalCoupling p q h y.val y.property, entropy_prod]
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib]; rfl

/-- Exact full entropy identity for the constructed law. -/
theorem entropy_conditionalCoupling (p : FiniteLaw (α × β))
    (q : FiniteLaw (γ × β)) (h : snd p = snd q) :
    entropy (conditionalCoupling p q h) = entropy p + entropy q - entropy (snd p) := by
  have hr := chain_rule (conditionalCoupling p q h)
  have hp := chain_rule p
  have hq := chain_rule q
  rw [snd_conditionalCoupling, condEntropy_conditionalCoupling] at hr
  rw [← h] at hq
  linarith

/-- The zero conditional mutual information follows from an actual
conditional product law, not an assumed entropy constraint. -/
theorem conditionalCoupling_mutualInfo_eq_zero (p : FiniteLaw (α × β))
    (q : FiniteLaw (γ × β)) (h : snd p = snd q) :
    entropy (map (fun z => (z.1.1, z.2)) (conditionalCoupling p q h)) +
      entropy (map (fun z => (z.1.2, z.2)) (conditionalCoupling p q h)) -
      entropy (snd (conditionalCoupling p q h)) - entropy (conditionalCoupling p q h) = 0 := by
  rw [conditionalCoupling_first_marginal, conditionalCoupling_second_marginal,
    snd_conditionalCoupling, entropy_conditionalCoupling]
  ring

private theorem same_conditioning_marginal (p : FiniteLaw α) (X : α → γ) (Z : α → β) :
    snd (joint p id Z) = snd (joint p X Z) := by
  unfold snd joint
  rw [map_comp, map_comp]
  rfl

/-- A conditional copy with its conditioning observation retained explicitly. -/
def conditionalCopyJoint (p : FiniteLaw α) (X : α → γ) (Z : α → β) :
    FiniteLaw ((α × γ) × β) :=
  conditionalCoupling (joint p id Z) (joint p X Z)
    (same_conditioning_marginal p X Z)

theorem conditionalCopyJoint_old_pair (p : FiniteLaw α) (X : α → γ) (Z : α → β) :
    map (fun z => (z.1.1, z.2)) (conditionalCopyJoint p X Z) = joint p id Z :=
  conditionalCoupling_first_marginal _ _ _

theorem conditionalCopyJoint_observed_pair (p : FiniteLaw α) (X : α → γ) (Z : α → β) :
    map (fun z => (z.1.2, z.2)) (conditionalCopyJoint p X Z) = joint p X Z :=
  conditionalCoupling_second_marginal _ _ _

theorem conditionalCopyJoint_old_marginal (p : FiniteLaw α) (X : α → γ) (Z : α → β) :
    map (fun z => z.1.1) (conditionalCopyJoint p X Z) = p := by
  calc
    _ = fst (map (fun z => (z.1.1, z.2)) (conditionalCopyJoint p X Z)) := by
      rw [fst, map_comp]
      rfl
    _ = fst (joint p id Z) := congrArg fst (conditionalCopyJoint_old_pair p X Z)
    _ = p := by
      rw [fst, joint, map_comp]
      change map id p = p
      exact map_id p

/-- The retained conditioning value equals the observation of the old source
on every positive atom of the new joint law. -/
theorem conditionalCopyJoint_conditioning (p : FiniteLaw α) (X : α → γ) (Z : α → β)
    (z : (α × γ) × β) (hz : z ∈ (conditionalCopyJoint p X Z).support) :
    z.2 = Z z.1.1 := by
  have hm : (z.1.1, z.2) ∈ (joint p id Z).support := by
    have hm := mem_support_map_of_mem (conditionalCopyJoint p X Z)
      (fun z => (z.1.1, z.2)) z hz
    rw [conditionalCopyJoint_old_pair] at hm
    exact hm
  obtain ⟨a, ha, he⟩ := exists_of_mem_support_map p (fun a => (a, Z a)) (z.1.1, z.2) hm
  have hfirst : a = z.1.1 := congrArg Prod.fst he
  have hsecond : Z a = z.2 := congrArg Prod.snd he
  exact hsecond.symm.trans (congrArg Z hfirst)

/-- The actual old source with one new observable, without a redundant tag. -/
def conditionalCopy (p : FiniteLaw α) (X : α → γ) (Z : α → β) : FiniteLaw (α × γ) :=
  map Prod.fst (conditionalCopyJoint p X Z)

theorem conditionalCopy_lift (p : FiniteLaw α) (X : α → γ) (Z : α → β) :
    map (fun z : α × γ => (z, Z z.1)) (conditionalCopy p X Z) =
      conditionalCopyJoint p X Z := by
  rw [conditionalCopy, map_comp]
  have he : map ((fun z : α × γ => (z, Z z.1)) ∘ Prod.fst)
      (conditionalCopyJoint p X Z) = map id (conditionalCopyJoint p X Z) := by
    apply FiniteLaw.map_congr
    intro z hz
    change (z.1, Z z.1.1) = z
    apply Prod.ext
    · rfl
    · exact (conditionalCopyJoint_conditioning p X Z z hz).symm
  rw [he, map_id]

@[simp] theorem conditionalCopy_old_marginal (p : FiniteLaw α) (X : α → γ) (Z : α → β) :
    fst (conditionalCopy p X Z) = p := by
  simpa only [fst, conditionalCopy, map_comp, Function.comp_def] using
    conditionalCopyJoint_old_marginal p X Z

/-- The conditioning/new-observable marginal is exactly the old observed
joint law, with the same arbitrary real probabilities. -/
theorem conditionalCopy_observed_marginal (p : FiniteLaw α) (X : α → γ) (Z : α → β) :
    joint (conditionalCopy p X Z) Prod.snd (fun z => Z z.1) = joint p X Z := by
  have he := conditionalCopyJoint_observed_pair p X Z
  rw [← conditionalCopy_lift p X Z, map_comp] at he
  exact he

/-- Literal product conditional law of old source and copy given any positive
observed conditioning value. -/
theorem conditionalCopy_fibre_product (p : FiniteLaw α) (X : α → γ) (Z : α → β)
    (z : β) (hz : z ∈ (snd (joint p id Z)).support) :
    conditional (map (fun w : α × γ => (w, Z w.1)) (conditionalCopy p X Z)) z
      (by rw [conditionalCopy_lift]; simpa [conditionalCopyJoint] using hz) =
    prod (conditional (joint p id Z) z hz)
      (conditional (joint p X Z) z (by simpa [joint, snd, Function.comp_def] using hz)) := by
  simpa only [conditionalCopy_lift, conditionalCopyJoint] using
    conditional_conditionalCoupling (joint p id Z) (joint p X Z)
      (same_conditioning_marginal p X Z) z hz

/-- The entropy added to the old joint law is exactly H(X|Z). -/
theorem entropy_conditionalCopy (p : FiniteLaw α) (X : α → γ) (Z : α → β) :
    entropy (conditionalCopy p X Z) = entropy p + condEntropy (joint p X Z) := by
  have hinj : Function.Injective (fun z : α × γ => (z, Z z.1)) := by
    intro a b he
    exact congrArg Prod.fst he
  have he : entropy (conditionalCopy p X Z) = entropy (conditionalCopyJoint p X Z) := by
    rw [← conditionalCopy_lift p X Z, entropy_map_of_injective _ _ hinj]
  rw [he]
  have hs : entropy (joint p id Z) = entropy p := by
    exact entropy_map_of_injective _ _ (fun a b he => congrArg Prod.fst he)
  have hc := entropy_conditionalCoupling (joint p id Z) (joint p X Z)
    (same_conditioning_marginal p X Z)
  have hq := chain_rule (joint p X Z)
  have hm := same_conditioning_marginal p X Z
  rw [hs, hm] at hc
  change entropy (conditionalCopyJoint p X Z) = _
  exact hc.trans (by rw [hq]; ring)

/-- Private conditional entropy of the copy given the entire old tuple,
which is the amount used by the replica/tightening construction. -/
theorem condEntropy_conditionalCopy_given_old (p : FiniteLaw α) (X : α → γ) (Z : α → β) :
    condEntropy (map Prod.swap (conditionalCopy p X Z)) = condEntropy (joint p X Z) := by
  have hswap : entropy (map Prod.swap (conditionalCopy p X Z)) =
      entropy (conditionalCopy p X Z) := entropy_map_of_injective _ _ Prod.swap_injective
  have hsnd : snd (map Prod.swap (conditionalCopy p X Z)) = p := by
    rw [snd, map_comp]
    change fst (conditionalCopy p X Z) = p
    exact conditionalCopy_old_marginal p X Z
  have hc := chain_rule (map Prod.swap (conditionalCopy p X Z))
  rw [hswap, hsnd, entropy_conditionalCopy] at hc
  linarith

end DiscreteEntropy.Indexed
