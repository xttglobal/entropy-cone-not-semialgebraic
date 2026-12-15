/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.EntropyConeAllOrders
import Mathlib.Analysis.Convex.Cone.Dual

/-! Bipolarity and finite representation obstructions for the actual closed
entropy cone, with arbitrary real coefficients and finite auxiliary variables. -/
noncomputable section
open scoped Classical BigOperators
open Set Matrix
namespace DiscreteEntropy.AllOrders
open PaperGeometry

@[simp] theorem decode_zero (n : ℕ) : decode n 0 = 0 := by
  ext s
  simp [decode]

@[simp] theorem decode_add (n : ℕ) (x y : Fin (2^n-1) → ℝ) :
    decode n (x+y) = decode n x + decode n y := by
  ext s
  by_cases hs : s.Nonempty <;> simp [decode, hs]

@[simp] theorem decode_smul (n : ℕ) (c : ℝ) (x : Fin (2^n-1) → ℝ) :
    decode n (c • x) = c • decode n x := by
  ext s
  by_cases hs : s.Nonempty <;> simp [decode, hs]

theorem zero_mem (n : ℕ) : (0 : Fin (2^n-1) → ℝ) ∈ Cone n := by
  rw [mem_iff, decode_zero]
  exact Indexed.zero_mem_almostEntropic

theorem add_mem {n : ℕ} {x y : Fin (2^n-1) → ℝ}
    (hx : x ∈ Cone n) (hy : y ∈ Cone n) : x+y ∈ Cone n := by
  rw [mem_iff, decode_add]
  exact Indexed.almostEntropic_add (decode_mem hx) (decode_mem hy)

theorem smul_mem {n : ℕ} {x : Fin (2^n-1) → ℝ}
    (hx : x ∈ Cone n) {c : ℝ} (hc : 0 ≤ c) : c • x ∈ Cone n := by
  rw [mem_iff, decode_smul]
  exact Indexed.almostEntropic_real_smul (decode_mem hx) hc

def properCone (n : ℕ) : ProperCone ℝ (Fin (2^n-1) → ℝ) where
  carrier := Cone n
  zero_mem' := zero_mem n
  add_mem' := add_mem
  smul_mem' := fun c _ hx => smul_mem hx c.property
  isClosed' := isClosed_closure

def DualCone (n : ℕ) : Set (Fin (2^n-1) → ℝ) :=
  {c | ∀ x ∈ Cone n, 0 ≤ c ⬝ᵥ x}

theorem linear_eq_dot {d : ℕ} (f : (Fin d → ℝ) →ₗ[ℝ] ℝ) (x : Fin d → ℝ) :
    f x = (fun i => f (Pi.single i 1)) ⬝ᵥ x := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp [dotProduct, mul_comm]

theorem bipolar {n : ℕ} {x : Fin (2^n-1) → ℝ} :
    x ∈ Cone n ↔ ∀ c ∈ DualCone n, 0 ≤ c ⬝ᵥ x := by
  constructor
  · intro hx c hc
    exact hc x hx
  · intro hx
    by_contra hn
    obtain ⟨f, hf, hfx⟩ := (properCone n).hyperplane_separation_point hn
    let c := fun i => f (Pi.single i 1)
    have hrep (z : Fin (2^n-1) → ℝ) : f z = c ⬝ᵥ z :=
      linear_eq_dot f.toLinearMap z
    have hc : c ∈ DualCone n := by
      intro z hz
      rw [← hrep]
      exact hf z hz
    have h := hx c hc
    rw [← hrep] at h
    exact (not_lt_of_ge h) hfx

theorem dual_not_semialgebraic {n : ℕ} (hn : 4 ≤ n) :
    ¬ Entropy.IsSemialgebraic (DualCone n) := by
  intro hs
  apply not_semialgebraic hn
  have h := hs.dual_of_projection Entropy.semialgebraicProjection
  convert h using 1
  ext x
  simp only [mem_setOf_eq]
  rw [bipolar]
  simp only [dotProduct_comm]

/-- A finite real semialgebraic extension followed by a linear projection. -/
def HasSemialgebraicLift {d : ℕ} (S : Set (Fin d → ℝ)) : Prop :=
  ∃ m : ℕ, ∃ T : Set (Fin m → ℝ), ∃ L : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ),
    Entropy.IsSemialgebraic T ∧ S = L '' T

theorem HasSemialgebraicLift.semialgebraic {d : ℕ} {S : Set (Fin d → ℝ)}
    (hs : HasSemialgebraicLift S) : Entropy.IsSemialgebraic S := by
  obtain ⟨m, T, L, hT, rfl⟩ := hs
  exact semialgebraic_linear_image hT L

theorem no_semialgebraic_lifts {n : ℕ} (hn : 4 ≤ n) :
    ¬ HasSemialgebraicLift (Cone n) ∧ ¬ HasSemialgebraicLift (DualCone n) :=
  ⟨fun hs => not_semialgebraic hn hs.semialgebraic,
    fun hs => dual_not_semialgebraic hn hs.semialgebraic⟩

theorem not_spectrahedral_shadows {n : ℕ} (hn : 4 ≤ n) :
    ¬ Entropy.IsSpectrahedralShadow (Cone n) ∧
    ¬ Entropy.IsSpectrahedralShadow (DualCone n) :=
  ⟨fun hs => not_semialgebraic hn hs.semialgebraic,
    fun hs => dual_not_semialgebraic hn hs.semialgebraic⟩

/-- No finite system of affine LMIs, with any finite number of auxiliaries. -/
theorem no_finite_LMI_representation {n m : ℕ} (hn : 4 ≤ n)
    {κ : Type*} [Finite κ] (r : κ → ℕ)
    (A₀ : ∀ k, Matrix (Fin (r k)) (Fin (r k)) ℝ)
    (A : ∀ k, Fin ((2^n-1)+m) → Matrix (Fin (r k)) (Fin (r k)) ℝ) :
    let S := {x : Fin (2^n-1) → ℝ | ∃ y : Fin m → ℝ,
      ∀ k, (Entropy.matrixPencil (A₀ k) (A k) (Fin.append x y)).PosSemidef}
    Cone n ≠ S ∧ DualCone n ≠ S := by
  dsimp only
  have hs := Entropy.finite_LMI_projection_semialgebraic
    Entropy.semialgebraicProjection r A₀ A
  exact ⟨fun he => not_semialgebraic hn (he ▸ hs),
    fun he => dual_not_semialgebraic hn (he ▸ hs)⟩

end DiscreteEntropy.AllOrders
