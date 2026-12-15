/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Entropy.SpectrahedralSemialgebraic

namespace Entropy
noncomputable section
open Set Matrix MvPolynomial

/-- The coordinate-projection property of semialgebraic sets (Tarski--Seidenberg), stated as a
 proposition. It is proved as `Entropy.semialgebraicProjection` in
 `Entropy/SemialgebraicProjectionProof.lean`. -/
def SemialgebraicProjection : Prop :=
  ∀ n m : ℕ, ∀ S : Set (Fin (n+m) → ℝ), IsSemialgebraic S →
    IsSemialgebraic ((fun z i => z (Fin.castAdd m i)) '' S)

/-- Eliminating one last coordinate suffices for every finite coordinate projection. -/
theorem semialgebraicProjection_of_one_coordinate
    (hdrop : ∀ n : ℕ, ∀ S : Set (Fin (n+1) → ℝ), IsSemialgebraic S →
      IsSemialgebraic ((fun z i => z (Fin.castSucc i)) '' S)) :
    SemialgebraicProjection := by
  intro n m
  induction m with
  | zero =>
    intro S hS
    change IsSemialgebraic ((fun x : Fin n → ℝ => x) '' S)
    simpa only [Set.image_id'] using hS
  | succ m ih =>
    intro S hS
    have hd := hdrop (n+m) S hS
    have hi := ih _ hd
    rw [Set.image_image] at hi
    convert hi using 1
    rfl

/-- Polynomial images follow from coordinate projection, by using their actual graphs. -/
theorem IsSemialgebraic.polynomial_image_of_projection
    (hproj : SemialgebraicProjection) {n m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : IsSemialgebraic S) (p : Fin n → MvPolynomial (Fin m) ℝ) :
    IsSemialgebraic ((fun z i => eval z (p i)) '' S) := by
  let G : Set (Fin (n+m) → ℝ) :=
    {z | (fun j => z (Fin.natAdd n j)) ∈ S ∧
      ∀ i, z (Fin.castAdd m i) = eval (fun j => z (Fin.natAdd n j)) (p i)}
  have hright := hS.polynomial_preimage (fun j => X (Fin.natAdd n j))
  have heq := IsSemialgebraic.iInter
    (fun i : Fin n => {z : Fin (n+m) → ℝ |
      eval z (X (Fin.castAdd m i) - rename (Fin.natAdd n) (p i)) = 0})
    (fun i => .zero _)
  have hG : IsSemialgebraic G := by
    convert hright.inter heq using 1
    ext z
    simp only [G,mem_setOf_eq,mem_inter_iff,mem_preimage,eval_X,mem_iInter,
      eval_sub,eval_rename,sub_eq_zero,Function.comp_def]
  have h := hproj n m G hG
  have hset : (fun z i => z (Fin.castAdd m i)) '' G =
      (fun z i => eval z (p i)) '' S := by
    ext x
    constructor
    · rintro ⟨z,⟨hz,hgraph⟩,rfl⟩
      exact ⟨fun j => z (Fin.natAdd n j),hz,funext (fun i => (hgraph i).symm)⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨Fin.append (fun i => eval z (p i)) z,?_,?_⟩
      · simp [G,hz]
      · exact funext (fun i => Fin.append_left _ _ i)
  rwa [hset] at h

/-- Duality preserves semialgebraicity once coordinate projection is proved.
 No closedness or convexity assumption is needed for this set-theoretic statement. -/
theorem IsSemialgebraic.dual_of_projection (hproj : SemialgebraicProjection)
    {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic {c : Fin n → ℝ | ∀ z ∈ S, 0 ≤ c ⬝ᵥ z} := by
  let B : Set (Fin (n+n) → ℝ) :=
    {v | (fun i => v (Fin.natAdd n i)) ∈ S ∧
      (fun i => v (Fin.castAdd n i)) ⬝ᵥ (fun i => v (Fin.natAdd n i)) < 0}
  let p : MvPolynomial (Fin (n+n)) ℝ :=
    - ∑ i : Fin n, X (Fin.castAdd n i) * X (Fin.natAdd n i)
  have hright := hS.polynomial_preimage (fun i => X (Fin.natAdd n i))
  have hB : IsSemialgebraic B := by
    convert hright.inter (.positive p) using 1
    ext v
    simp [B,p,dotProduct]
  have h := (hproj n n B hB).compl
  have heq : ((fun v i => v (Fin.castAdd n i)) '' B)ᶜ =
      {c : Fin n → ℝ | ∀ z ∈ S, 0 ≤ c ⬝ᵥ z} := by
    ext c
    constructor
    · intro hc z hz
      by_contra hn
      apply hc
      refine ⟨Fin.append c z,?_,?_⟩
      · simpa only [B,mem_setOf_eq,Fin.append_left,Fin.append_right] using
          And.intro hz (lt_of_not_ge hn)
      · exact funext (fun i => Fin.append_left _ _ i)
    · intro hc
      rintro ⟨v,⟨hv,hn⟩,rfl⟩
      exact (not_lt_of_ge (hc _ hv)) hn
  rwa [heq] at h

/-- A spectrahedral shadow is a linear image of a finite real spectrahedron. -/
def IsSpectrahedralShadow {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ m r : ℕ, ∃ A₀ : Matrix (Fin r) (Fin r) ℝ,
    ∃ A : Fin m → Matrix (Fin r) (Fin r) ℝ,
    ∃ L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ), S = L '' spectrahedron A₀ A

/-- Coordinate projection gives the semialgebraicity of every actual shadow. -/
theorem IsSpectrahedralShadow.semialgebraic_of_projection
    (hproj : SemialgebraicProjection) {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSpectrahedralShadow S) : IsSemialgebraic S := by
  obtain ⟨m,r,A₀,A,L,rfl⟩ := hS
  let p : Fin n → MvPolynomial (Fin m) ℝ :=
    fun i => ∑ j, C (L (Pi.single j 1) i) * X j
  have he (x : Fin m → ℝ) : (fun i => eval x (p i)) = L x := by
    have hx : x = ∑ j, x j • Pi.single j (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    ext i
    conv_rhs => rw [hx]
    simp [p,Finset.sum_apply,mul_comm]
  simpa only [he] using
    (spectrahedron_semialgebraic A₀ A).polynomial_image_of_projection hproj p

/-- A finite system of affine LMIs with arbitrary finite auxiliary variables
 has a semialgebraic feasible projection, once coordinate projection is proved. -/
theorem finite_LMI_projection_semialgebraic (hproj : SemialgebraicProjection)
    {n m : ℕ} {κ : Type*} [Finite κ] (r : κ → ℕ)
    (A₀ : ∀ k, Matrix (Fin (r k)) (Fin (r k)) ℝ)
    (A : ∀ k, Fin (n+m) → Matrix (Fin (r k)) (Fin (r k)) ℝ) :
    IsSemialgebraic {x : Fin n → ℝ | ∃ y : Fin m → ℝ,
      ∀ k, (matrixPencil (A₀ k) (A k) (Fin.append x y)).PosSemidef} := by
  let S : Set (Fin (n+m) → ℝ) := ⋂ k, spectrahedron (A₀ k) (A k)
  have hS : IsSemialgebraic S :=
    IsSemialgebraic.iInter _ (fun k => spectrahedron_semialgebraic _ _)
  have h := hproj n m S hS
  have heq : (fun z i => z (Fin.castAdd m i)) '' S =
      {x : Fin n → ℝ | ∃ y : Fin m → ℝ,
        ∀ k, (matrixPencil (A₀ k) (A k) (Fin.append x y)).PosSemidef} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨fun j => z (Fin.natAdd n j),?_⟩
      rw [Fin.append_castAdd_natAdd]
      simpa only [S,mem_iInter,spectrahedron,mem_setOf_eq] using hz
    · rintro ⟨y,hy⟩
      refine ⟨Fin.append x y,?_,funext (fun i => Fin.append_left _ _ i)⟩
      simpa only [S,mem_iInter,spectrahedron,mem_setOf_eq] using hy
  rwa [heq] at h

end
end Entropy
