/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.ThinShellLattice
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Lattice-point counts in Euclidean balls of `ℤ^n` (the cube lemma), with the exact unit-ball volume

  `cn n = π^(n/2) / Γ(n/2 + 1)`:

  `cn n (√S - √n/2)^n ≤ #{x ∈ ℤ^n : |x|^2 < S} ≤ cn n (√S + √n/2)^n`.

Proof: the unit cubes centred at lattice points are disjoint, of volume one, and every
point of a cube lies within `√n/2` of its centre. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
open MeasureTheory
namespace DiscreteEntropy.ThinShell

/-- Volume of the Euclidean unit ball of `ℝ^n`. -/
def cn (n : ℕ) : ℝ := Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

theorem cn_pos (n : ℕ) : 0 < cn n := by
  unfold cn
  have h1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Euclidean norm on `Fin n → ℝ`. -/
def en {n : ℕ} (y : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, y i ^ 2)

theorem en_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ en y := Real.sqrt_nonneg _

theorem en_add_le {n : ℕ} (y z : Fin n → ℝ) : en (y + z) ≤ en y + en z := by
  unfold en
  rw [Real.sqrt_le_left (by positivity)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ y z
  have hy := Real.sq_sqrt (show 0 ≤ ∑ i, y i ^ 2 by positivity)
  have hz := Real.sq_sqrt (show 0 ≤ ∑ i, z i ^ 2 by positivity)
  have hexp : ∑ i, (y + z) i ^ 2 = ∑ i, y i ^ 2 + 2 * ∑ i, y i * z i + ∑ i, z i ^ 2 := by
    simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hexp]
  nlinarith [hcs, hy, hz]

/-- The real point of a lattice point. -/
def toR {n : ℕ} (z : Pt n) : Fin n → ℝ := fun i => (z i : ℝ)

theorem en_toR {n : ℕ} (z : Pt n) : en (toR z) = Real.sqrt ((nsq z : ℤ) : ℝ) := by
  unfold en toR nsq; push_cast; rfl

/-- The half-open unit cube centred at `z`. -/
def cube {n : ℕ} (z : Pt n) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i => Set.Ico ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2))

theorem cube_measurable {n : ℕ} (z : Pt n) : MeasurableSet (cube z) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem volume_cube {n : ℕ} (z : Pt n) : volume (cube z) = 1 := by
  unfold cube
  rw [Real.volume_pi_Ico]
  simp only [add_sub_sub_cancel]
  norm_num

theorem mem_cube {n : ℕ} (z : Pt n) (y : Fin n → ℝ) :
    y ∈ cube z ↔ ∀ i, (z i : ℝ) - 1 / 2 ≤ y i ∧ y i < (z i : ℝ) + 1 / 2 := by
  unfold cube; simp [Set.mem_pi]

theorem cube_disjoint {n : ℕ} (z z' : Pt n) (h : z ≠ z') : Disjoint (cube z) (cube z') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  rw [mem_cube] at hy hy'
  apply h
  funext i
  obtain ⟨a1, a2⟩ := hy i
  obtain ⟨b1, b2⟩ := hy' i
  have h1 : (z i : ℝ) < z' i + 1 := by linarith
  have h2 : (z' i : ℝ) < z i + 1 := by linarith
  have h1' : z i < z' i + 1 := by exact_mod_cast h1
  have h2' : z' i < z i + 1 := by exact_mod_cast h2
  omega

theorem en_sub_cube {n : ℕ} (z : Pt n) (y : Fin n → ℝ) (hy : y ∈ cube z) :
    en (y - toR z) ≤ Real.sqrt n / 2 ∧ en (toR z - y) ≤ Real.sqrt n / 2 := by
  rw [mem_cube] at hy
  have hb : ∀ i, (y i - z i) ^ 2 ≤ 1 / 4 := by
    intro i; obtain ⟨h1, h2⟩ := hy i; nlinarith
  have hs : ∑ i, (y i - (z i : ℝ)) ^ 2 ≤ (n : ℝ) / 4 := by
    calc ∑ i, (y i - (z i : ℝ)) ^ 2 ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum (fun i _ => hb i)
      _ = (n : ℝ) / 4 := by simp; ring
  have hsq : Real.sqrt ((n : ℝ) / 4) = Real.sqrt n / 2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : en (y - toR z) ≤ Real.sqrt n / 2 := by
    unfold en toR; rw [← hsq]; exact Real.sqrt_le_sqrt (by simpa using hs)
  have h2 : en (toR z - y) ≤ Real.sqrt n / 2 := by
    unfold en toR; rw [← hsq]; apply Real.sqrt_le_sqrt
    have : ∀ i, ((z i : ℝ) - y i) ^ 2 = (y i - z i) ^ 2 := fun i => by ring
    simpa [this] using hs
  exact ⟨h1, h2⟩

/-- The Euclidean ball as the set of `volume_sum_rpow_lt`. -/
def rball (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) < r}

theorem mem_rball {n : ℕ} (r : ℝ) (y : Fin n → ℝ) : y ∈ rball n r ↔ en y < r := by
  unfold rball en
  simp only [Set.mem_setOf_eq]
  have : ∀ i, |y i| ^ (2 : ℝ) = y i ^ 2 := by
    intro i; rw [Real.rpow_two, sq_abs]
  simp only [this, ← Real.sqrt_eq_rpow]

theorem volume_rball (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    volume (rball n r) = ENNReal.ofReal (cn n * r ^ n) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := MeasureTheory.volume_sum_rpow_lt (Fin n) (p := 2) (by norm_num) r
  unfold rball
  rw [h]
  have hG : 2 * Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [hG, Fintype.card_fin, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  unfold cn
  congr 1
  ring

/-- Upper half of the cube lemma. -/
theorem ball_card_le (n S : ℕ) (hn : 0 < n) :
    ((ball n S).card : ℝ) ≤ cn n * (Real.sqrt S + Real.sqrt n / 2) ^ n := by
  set r := Real.sqrt S + Real.sqrt n / 2
  have hr : 0 ≤ r := by positivity
  have hsub : (⋃ z ∈ ball n S, cube z) ⊆ rball n r := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    rw [mem_rball]
    have hz' := (mem_ball z).mp hz
    have h1 : en (toR z) < Real.sqrt S := by
      rw [en_toR]
      exact Real.sqrt_lt_sqrt (by exact_mod_cast nsq_nonneg z) (by exact_mod_cast hz')
    have h2 := (en_sub_cube z y hyz).1
    have h3 := en_add_le (toR z) (y - toR z)
    simp only [add_sub_cancel] at h3
    show en y < Real.sqrt S + Real.sqrt n / 2
    linarith
  have hvol : volume (⋃ z ∈ ball n S, cube z) = (ball n S).card := by
    rw [measure_biUnion_finset (fun z _ z' _ h => cube_disjoint z z' h)
      (fun z _ => cube_measurable z)]
    simp [volume_cube]
  have hle := measure_mono (μ := volume) hsub
  rw [hvol, volume_rball n hn r hr, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (by have := cn_pos n; positivity)] at hle
  exact hle

/-- Lower half of the cube lemma. -/
theorem ball_card_ge (n S : ℕ) (hn : 0 < n) (hS : Real.sqrt n / 2 ≤ Real.sqrt S) :
    cn n * (Real.sqrt S - Real.sqrt n / 2) ^ n ≤ ((ball n S).card : ℝ) := by
  set r := Real.sqrt S - Real.sqrt n / 2
  have hr : 0 ≤ r := by simp only [r]; linarith
  have hsub : rball n r ⊆ (⋃ z ∈ ball n S, cube z) := by
    intro y hy
    rw [mem_rball] at hy
    set z : Pt n := fun i => ⌊y i + 1 / 2⌋
    have hyz : y ∈ cube z := by
      rw [mem_cube]
      intro i
      have h1 := Int.floor_le (y i + 1 / 2)
      have h2 := Int.lt_floor_add_one (y i + 1 / 2)
      constructor <;> simp only [z] <;> linarith
    have h3 := (en_sub_cube z y hyz).2
    have h4 := en_add_le y (toR z - y)
    simp only [add_sub_cancel] at h4
    have hy' : en y < Real.sqrt S - Real.sqrt n / 2 := hy
    have h5 : en (toR z) < Real.sqrt S := by linarith
    rw [en_toR] at h5
    have h6 : ((nsq z : ℤ) : ℝ) < (S : ℝ) := by
      have h7 := (Real.sqrt_lt_sqrt_iff (by exact_mod_cast nsq_nonneg z)).mp h5
      exact h7
    have hz : z ∈ ball n S := (mem_ball z).mpr (by exact_mod_cast h6)
    simp only [Set.mem_iUnion]
    exact ⟨z, hz, hyz⟩
  have hvol : volume (⋃ z ∈ ball n S, cube z) = (ball n S).card := by
    rw [measure_biUnion_finset (fun z _ z' _ h => cube_disjoint z z' h)
      (fun z _ => cube_measurable z)]
    simp [volume_cube]
  have hle := measure_mono (μ := volume) hsub
  rw [hvol, volume_rball n hn r hr, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  exact hle

/-- The unit-ball volume in even dimension: `cn (2k) = π^k / k!`. -/
theorem cn_even (k : ℕ) : cn (2 * k) = Real.pi ^ k / (k.factorial : ℝ) := by
  unfold cn
  have h1 : Real.sqrt Real.pi ^ (2 * k) = Real.pi ^ k := by
    rw [pow_mul, Real.sq_sqrt Real.pi_pos.le]
  have h2 : ((2 * k : ℕ) : ℝ) / 2 + 1 = (k : ℝ) + 1 := by push_cast; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial]

end DiscreteEntropy.ThinShell
