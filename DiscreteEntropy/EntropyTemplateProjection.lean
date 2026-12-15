/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyTemplateGap
import Entropy.PolynomialSyntaxRenaming

/-! A literal quantified image formula and the resulting effective error
floor for the entire fifteen-coordinate normalized entropy base. -/
open scoped BigOperators
namespace DiscreteEntropy.Template
open Entropy

def bindHead {σ : Type} {n : ℕ} : Fin (n+1) ⊕ σ → Fin n ⊕ Option σ
  | .inl i => Fin.cases (.inr none) (fun j => .inl j) i
  | .inr i => .inr (some i)

def existsBlock : (n : ℕ) → {σ : Type} →
    QuantifiedPolynomialSyntax (Fin n ⊕ σ) → QuantifiedPolynomialSyntax σ
  | 0, _, p => p.rename (Sum.elim Fin.elim0 id)
  | n+1, _, p => .ex (existsBlock n (p.rename bindHead))

theorem existsBlock_correct (n : ℕ) {σ : Type}
    (p : QuantifiedPolynomialSyntax (Fin n ⊕ σ)) (x : σ → ℝ) :
    (existsBlock n p).Holds x ↔ ∃ h : Fin n → ℝ, p.Holds (Sum.elim h x) := by
  induction n generalizing σ with
  | zero =>
    rw [existsBlock,QuantifiedPolynomialSyntax.holds_rename]
    constructor
    · intro hp
      refine ⟨Fin.elim0,?_⟩
      convert hp using 1
      funext i
      rcases i with i | i
      · exact Fin.elim0 i
      · rfl
    · rintro ⟨h,hp⟩
      convert hp using 1
      funext i
      rcases i with i | i
      · exact Fin.elim0 i
      · rfl
  | succ n ih =>
    simp only [existsBlock,QuantifiedPolynomialSyntax.Holds,ih,
      QuantifiedPolynomialSyntax.holds_rename]
    have he (y : ℝ) (h : Fin n → ℝ) :
        (fun i => Sum.elim h (fun j => Option.elim j y x) (bindHead i)) =
          Sum.elim (Fin.cons y h) x := by
      funext i
      rcases i with i | i
      · refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      · rfl
    simp_rw [he]
    constructor
    · rintro ⟨y,h,hp⟩
      exact ⟨Fin.cons y h,hp⟩
    · rintro ⟨h,hp⟩
      refine ⟨h 0,fun i => h i.succ,?_⟩
      change p.Holds (Sum.elim (Fin.cons (h 0) (Fin.tail h)) x)
      simpa only [Fin.cons_self_tail] using hp

abbrev ImageParameters (m : ℕ) (κ : Type) := κ ⊕ (Fin 2 × Fin m)

def graphRow {m : ℕ} {κ : Type} (j : Fin 2) :
    PolynomialBooleanSyntax (Fin m ⊕ (Fin 2 ⊕ ImageParameters m κ)) :=
  .zero (.add (.var (.inr (.inl j)))
    (.neg (IntegerPolynomialSyntax.sumFin
      (fun i => .mul (.var (.inr (.inr (.inr (j,i))))) (.var (.inl i))))))

def imageTemplate {m : ℕ} {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin m ⊕ κ)) :
    QuantifiedPolynomialSyntax (Fin 2 ⊕ ImageParameters m κ) :=
  existsBlock m (.and (p.rename (Sum.elim Sum.inl (fun i => .inr (.inr (.inl i)))))
    (.qf (.and (graphRow 0) (graphRow 1))))

noncomputable section
open scoped Classical
open Set Metric Approximation

def parameters {m : ℕ} {κ : Type} (c : κ → ℝ) (A : Fin 2 → Fin m → ℝ) :
    ImageParameters m κ → ℝ := Sum.elim c (fun ji => A ji.1 ji.2)

theorem eval_sumFin {σ : Type} {n : ℕ} (p : Fin n → IntegerPolynomialSyntax σ)
    (x : σ → ℝ) :
    (IntegerPolynomialSyntax.sumFin p).eval x=∑ i, (p i).eval x := by
  simp only [IntegerPolynomialSyntax.eval_polynomial,
    IntegerPolynomialSyntax.polynomial_sumFin,map_sum]

theorem graphRow_correct {m : ℕ} {κ : Type} (j : Fin 2)
    (h : Fin m → ℝ) (z : Plane) (c : κ → ℝ) (A : Fin 2 → Fin m → ℝ) :
    (graphRow j : PolynomialBooleanSyntax (Fin m ⊕ (Fin 2 ⊕ ImageParameters m κ))).eval
      (Sum.elim h (Sum.elim z (parameters c A)))=true ↔ z j=∑ i, A j i*h i := by
  simp [graphRow,PolynomialBooleanSyntax.eval,IntegerPolynomialSyntax.eval,
    eval_sumFin,parameters,← sub_eq_add_neg,sub_eq_zero]

theorem imageTemplate_correct {m : ℕ} {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin m ⊕ κ)) (c : κ → ℝ)
    (A : Fin 2 → Fin m → ℝ) :
    instanceSet (imageTemplate p) (parameters c A) =
      (fun h : Fin m → ℝ => fun j => ∑ i, A j i*h i) '' {h | p.Holds (Sum.elim h c)} := by
  ext z
  simp only [instanceSet,Set.mem_setOf_eq,imageTemplate,existsBlock_correct,
    QuantifiedPolynomialSyntax.Holds,QuantifiedPolynomialSyntax.holds_rename,
    PolynomialBooleanSyntax.eval,Bool.and_eq_true,graphRow_correct]
  have he (h : Fin m → ℝ) :
      (fun i => Sum.elim h (Sum.elim z (parameters c A))
        (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inr (Sum.inl i))) i)) = Sum.elim h c := by
    funext i
    cases i <;> rfl
  simp_rw [he]
  constructor
  · rintro ⟨h,hp,h0,h1⟩
    refine ⟨h,hp,?_⟩
    ext j
    fin_cases j
    · exact h0.symm
    · exact h1.symm
  · rintro ⟨h,hp,rfl⟩
    exact ⟨h,hp,rfl,rfl⟩

theorem entropy_coordinate_bound (s : Coordinate) (h : Fin 15 → ℝ) :
    |entropyCoordinate s h| ≤ ‖h‖ := by
  unfold entropyCoordinate
  split_ifs
  · exact norm_le_pi_norm h _
  · simp

theorem mutual_bound (s t : Coordinate) (h : Fin 15 → ℝ) :
    |mutualInformation s t h| ≤ 3*‖h‖ := by
  have ha := entropy_coordinate_bound s h
  have hb := entropy_coordinate_bound t h
  have hc := entropy_coordinate_bound (s ∪ t) h
  change |entropyCoordinate s h+entropyCoordinate t h-entropyCoordinate (s ∪ t) h| ≤ _
  exact (abs_sub _ _).trans (by linarith [abs_add_le (entropyCoordinate s h) (entropyCoordinate t h)])

theorem conditional_mutual_bound (s t u : Coordinate) (h : Fin 15 → ℝ) :
    |conditionalMutualInformation s t u h| ≤ 4*‖h‖ := by
  have ha := entropy_coordinate_bound (s ∪ u) h
  have hb := entropy_coordinate_bound (t ∪ u) h
  have hc := entropy_coordinate_bound u h
  have hd := entropy_coordinate_bound (s ∪ t ∪ u) h
  change |entropyCoordinate (s ∪ u) h+entropyCoordinate (t ∪ u) h-entropyCoordinate u h-
    entropyCoordinate (s ∪ t ∪ u) h| ≤ _
  have h1 := abs_add_le (entropyCoordinate (s ∪ u) h) (entropyCoordinate (t ∪ u) h)
  have h2 := abs_sub (entropyCoordinate (s ∪ u) h+entropyCoordinate (t ∪ u) h) (entropyCoordinate u h)
  have h3 := abs_sub (entropyCoordinate (s ∪ u) h+entropyCoordinate (t ∪ u) h-entropyCoordinate u h)
    (entropyCoordinate (s ∪ t ∪ u) h)
  linarith

theorem project_dist_bound (h g : Fin 15 → ℝ) :
    dist (GMMCone.project h) (GMMCone.project g) ≤ 16*dist h g := by
  have he : |GMMCone.error (h-g)| ≤ 16*‖h-g‖ := by
    have ha := conditional_mutual_bound {2} {0} {1} (h-g)
    have hb := conditional_mutual_bound {2} {1} {0} (h-g)
    have hc := conditional_mutual_bound {3} {0} {1} (h-g)
    have hd := conditional_mutual_bound {3} {1} {0} (h-g)
    change |(conditionalMutualInformation {2} {0} {1} (h-g)+
      conditionalMutualInformation {2} {1} {0} (h-g))+
      (conditionalMutualInformation {3} {0} {1} (h-g)+
      conditionalMutualInformation {3} {1} {0} (h-g))| ≤ _
    have h1 := abs_add_le (conditionalMutualInformation {2} {0} {1} (h-g))
      (conditionalMutualInformation {2} {1} {0} (h-g))
    have h2 := abs_add_le (conditionalMutualInformation {3} {0} {1} (h-g))
      (conditionalMutualInformation {3} {1} {0} (h-g))
    exact (abs_add_le _ _).trans (by linarith)
  have hd : |deficit (h-g)| ≤ 14*‖h-g‖ := by
    have ha := mutual_bound {0} {1} (h-g)
    have hb := conditional_mutual_bound {0} {1} {2} (h-g)
    have hc := conditional_mutual_bound {0} {1} {3} (h-g)
    have hd := mutual_bound {2} {3} (h-g)
    change |mutualInformation {0} {1} (h-g)-conditionalMutualInformation {0} {1} {2} (h-g)-
      conditionalMutualInformation {0} {1} {3} (h-g)-mutualInformation {2} {3} (h-g)| ≤ _
    have h1 := abs_sub (mutualInformation {0} {1} (h-g)) (conditionalMutualInformation {0} {1} {2} (h-g))
    have h2 := abs_sub (mutualInformation {0} {1} (h-g)-conditionalMutualInformation {0} {1} {2} (h-g))
      (conditionalMutualInformation {0} {1} {3} (h-g))
    have h3 := abs_sub (mutualInformation {0} {1} (h-g)-conditionalMutualInformation {0} {1} {2} (h-g)-
      conditionalMutualInformation {0} {1} {3} (h-g)) (mutualInformation {2} {3} (h-g))
    linarith
  rw [dist_pi_le_iff (by positivity)]
  intro i
  fin_cases i
  · change dist (GMMCone.error h/4) (GMMCone.error g/4) ≤ _
    rw [Real.dist_eq,← sub_div,← map_sub,abs_div,dist_eq_norm]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ)<4)]
    linarith [norm_nonneg (h-g)]
  · change dist (deficit h) (deficit g) ≤ _
    rw [Real.dist_eq,← map_sub,dist_eq_norm]
    linarith [norm_nonneg (h-g)]

theorem project_hausdorff_bound (E : Set (Fin 15 → ℝ)) (hE : IsCompact E) (hne : E.Nonempty) :
    hausdorffDist (GMMCone.project '' E) GMMCone.fullProjection ≤
      16*hausdorffDist E GMMCone.fullNormalized := by
  have hB := GMMCone.isCompact_fullNormalized
  have hBn : GMMCone.fullNormalized.Nonempty := by
    obtain ⟨z,h,hB,hz⟩ := GMMCone.fullProjection_nonempty
    exact ⟨h,hB⟩
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded hne hBn hE.isBounded hB.isBounded
  apply hausdorffDist_le_of_mem_dist (mul_nonneg (by norm_num) hausdorffDist_nonneg)
  · rintro _ ⟨h,hh,rfl⟩
    obtain ⟨g,hg,hd⟩ := hB.exists_infDist_eq_dist hBn h
    refine ⟨GMMCone.project g,⟨g,hg,rfl⟩,(project_dist_bound h g).trans ?_⟩
    rw [← hd]
    exact mul_le_mul_of_nonneg_left (infDist_le_hausdorffDist_of_mem hh hf) (by norm_num)
  · rintro _ ⟨h,hh,rfl⟩
    obtain ⟨g,hg,hd⟩ := hE.exists_infDist_eq_dist hne h
    refine ⟨GMMCone.project g,⟨g,hg,rfl⟩,(project_dist_bound h g).trans ?_⟩
    rw [← hd]
    have hh' := infDist_le_hausdorffDist_of_mem hh (by rwa [hausdorffEDist_comm])
    rw [hausdorffDist_comm] at hh'
    exact mul_le_mul_of_nonneg_left hh' (by norm_num)

def projectionCoefficients : Fin 2 → Fin 15 → ℝ :=
  ![coefficients ((1/4 : ℝ) • GMMCone.error), coefficients deficit]

theorem projectionCoefficients_apply (h : Fin 15 → ℝ) :
    (fun j => ∑ i, projectionCoefficients j i*h i)=GMMCone.project h := by
  ext j
  fin_cases j
  · change coefficients ((1/4 : ℝ) • GMMCone.error) ⬝ᵥ h = GMMCone.error h/4
    rw [coefficients_dot]
    change (1/4 : ℝ)*GMMCone.error h=GMMCone.error h/4
    ring
  · change coefficients deficit ⬝ᵥ h = deficit h
    exact coefficients_dot deficit h

/-- A computable formula-template floor for the actual full normalized base,
including arbitrary finite real quantifier alternation and real parameters. -/
theorem full_base_template_gap {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 15 ⊕ κ)) (c : κ → ℝ)
    (hE : IsCompact {h | p.Holds (Sum.elim h c)})
    (hne : ({h | p.Holds (Sum.elim h c)} : Set (Fin 15 → ℝ)).Nonempty) :
    errorFloor (imageTemplate p)/16 ≤
      hausdorffDist {h | p.Holds (Sum.elim h c)} GMMCone.fullNormalized := by
  have him : instanceSet (imageTemplate p) (parameters c projectionCoefficients) =
      GMMCone.project '' {h | p.Holds (Sum.elim h c)} := by
    rw [imageTemplate_correct]
    simp_rw [projectionCoefficients_apply]
  have hh := quantified_template_gap (imageTemplate p) (parameters c projectionCoefficients)
    (by rw [him]; exact hE.image GMMCone.continuous_project) (by rw [him]; exact hne.image _)
  rw [him] at hh
  have hu := project_hausdorff_bound _ hE hne
  linarith

theorem full_base_template_complexity_lower {κ : Type}
    (p : QuantifiedPolynomialSyntax (Fin 15 ⊕ κ)) (c : κ → ℝ)
    (hE : IsCompact {h | p.Holds (Sum.elim h c)})
    (hne : ({h | p.Holds (Sum.elim h c)} : Set (Fin 15 → ℝ)).Nonempty)
    (ε : ℝ) (hε : 0 < ε) (hsmall : 16*ε ≤ Real.exp (-Real.exp 1))
    (hclose : hausdorffDist {h | p.Holds (Sum.elim h c)} GMMCone.fullNormalized ≤ ε) :
    Real.log (Real.log (Real.log (16*ε)⁻¹)) ≤ (compiledCost (imageTemplate p) : ℝ) := by
  have him : instanceSet (imageTemplate p) (parameters c projectionCoefficients) =
      GMMCone.project '' {h | p.Holds (Sum.elim h c)} := by
    rw [imageTemplate_correct]
    simp_rw [projectionCoefficients_apply]
  apply quantified_template_complexity_lower (imageTemplate p) (parameters c projectionCoefficients)
    (by rw [him]; exact hE.image GMMCone.continuous_project)
    (by rw [him]; exact hne.image _) (16*ε) (by positivity) hsmall
  rw [him]
  exact (project_hausdorff_bound _ hE hne).trans
    (mul_le_mul_of_nonneg_left hclose (by norm_num))

end
end DiscreteEntropy.Template
