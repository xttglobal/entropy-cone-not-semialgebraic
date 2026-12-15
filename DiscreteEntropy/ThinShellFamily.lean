/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.ThinShellLattice

/-! The thin-shell witness at parameters `(n, q)`: shell thickness `T = n`, window
`w = 10q`, shells `j ∈ [nq, (n+1)q)`, colours in `|u|^2 < 5qn`. A pigeonhole over the
`q` shells (in the direct form `q a_j ≥ S_{(n+1)q} - S_{nq}`), Chebyshev
and the covering bound give a `Witness N α (1/5)` as soon as the
three lattice counts below satisfy the stated inequalities. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.ThinShell
open DiscreteEntropy.InducedMatching

theorem ball_mono {n S S' : ℕ} (h : S ≤ S') : ball n S ⊆ ball n S' := by
  intro x hx
  rw [mem_ball] at hx ⊢
  have : (S : ℤ) ≤ S' := by exact_mod_cast h
  linarith

theorem ball_succ_card (n T m : ℕ) :
    (ball n ((m + 1) * T)).card = (ball n (m * T)).card + (shell n T m).card := by
  have hdisj : Disjoint (ball n (m * T)) (shell n T m) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have h1 := (mem_ball x).mp hx
    have h2 := ((mem_shell x).mp hx').1
    push_cast at h1
    linarith
  have hunion : ball n ((m + 1) * T) = ball n (m * T) ∪ shell n T m := by
    ext x
    rw [Finset.mem_union, mem_ball, mem_ball, mem_shell]
    push_cast
    constructor
    · intro h
      by_cases h' : nsq x < (m : ℤ) * T
      · exact Or.inl h'
      · exact Or.inr ⟨by linarith, h⟩
    · rintro (h | ⟨_, h⟩)
      · nlinarith [show (0 : ℤ) ≤ T from by positivity]
      · exact h
  rw [hunion, Finset.card_union_of_disjoint hdisj]

theorem ball_telescope (n T a : ℕ) : ∀ r : ℕ,
    (ball n ((a + r) * T)).card = (ball n (a * T)).card + ∑ i ∈ Finset.range r, (shell n T (a + i)).card
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, show a + (r + 1) = (a + r) + 1 by ring, ball_succ_card,
      ball_telescope n T a r]
    ring

/-- The witness at parameters `(n, q)` from three count inequalities. -/
theorem witness_of_counts (n q N : ℕ) (hn : 4 ≤ n) (hq : 1 ≤ q) (α : ℝ)
    (hside : (ball n ((n + 11) * q * n)).card ≤ N)
    (hdens : α * N * (q * (5 * n)) ≤
      ((n : ℝ) - 4) * ((ball n ((n * q + q) * n)).card - (ball n (n * q * n)).card))
    (hcol : (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 5) * (ball n n).card ≤ (ball n (5 * q * n)).card) :
    Nonempty (Witness N α (1 / 5)) := by
  have hn0 : 0 < n := by omega
  -- pigeonhole over the q shells
  set tot := (ball n ((n * q + q) * n)).card - (ball n (n * q * n)).card with htot
  have htel := ball_telescope n n (n * q) q
  have hsum_eq : (ball n ((n * q + q) * n)).card =
      (ball n (n * q * n)).card + ∑ i ∈ Finset.range q, (shell n n (n * q + i)).card := htel
  obtain ⟨i, hi, hpig⟩ : ∃ i ∈ Finset.range q,
      ∑ i ∈ Finset.range q, (shell n n (n * q + i)).card ≤ q * (shell n n (n * q + i)).card := by
    apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by omega))
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hi' : i < q := Finset.mem_range.mp hi
  set j := n * q + i with hj
  set w := 10 * q with hw
  -- colours
  set D := ball n (5 * q * n)
  obtain ⟨U, hUD, hsep, hcov⟩ := exists_maximal_separated D (n : ℤ) (by exact_mod_cast hn0)
  have hU : ∀ u ∈ U, 2 * nsq u ≤ (w * n : ℤ) := by
    intro u hu
    have := (mem_ball u).mp (hUD hu)
    push_cast at this ⊢
    rw [hw]; push_cast; linarith
  have hcover := card_le_cover D U n (fun v hv => by
    obtain ⟨u, hu, h⟩ := hcov v hv; exact ⟨u, hu, by exact_mod_cast h⟩)
  -- the family
  let F := family n n w j U hU hsep
  -- class sizes
  have hcls : ∀ u ∈ U, ((n : ℤ) - 4) * (shell n n j).card ≤ ((cls n n w j u).card : ℤ) * (5 * n) := by
    intro u hu
    have h := cls_card (n := n) (T := n) (w := w) (j := j) hn0 (by omega) u (hU u hu)
    have hj1 : (j + 1 : ℤ) ≤ (n : ℤ) * q + q := by rw [hj]; push_cast; omega
    have hsh : (0 : ℤ) ≤ (shell n n j).card := by positivity
    have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
    push_cast at h
    rw [hw] at h; push_cast at h
    have h2 : (2 * q : ℤ) * ((n - 4) * (shell n n j).card) ≤
        ((10 * q * n : ℤ) - 8 * (j + 1)) * (shell n n j).card := by
      have : (2 * q : ℤ) * (n - 4) ≤ (10 * q * n : ℤ) - 8 * (j + 1) := by nlinarith
      nlinarith
    have h3 : (2 * q : ℤ) * ((n - 4) * (shell n n j).card) ≤
        (2 * q : ℤ) * (((cls n n w j u).card : ℤ) * (5 * n)) := by
      have := h2.trans h; nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hE : ((n : ℤ) - 4) * (shell n n j).card * U.card ≤ ((edges n n w j U).card : ℤ) * (5 * n) := by
    rw [card_edges]
    push_cast
    rw [Finset.sum_mul]
    calc ((n : ℤ) - 4) * (shell n n j).card * U.card = ∑ _u ∈ U, ((n : ℤ) - 4) * (shell n n j).card := by
          simp [mul_comm]
      _ ≤ ∑ u ∈ U, ((cls n n w j u).card : ℤ) * (5 * n) := Finset.sum_le_sum hcls
  -- sides
  have hside' : (ball n (sideR n w j)).card ≤ N := by
    refine le_trans (Finset.card_le_card (ball_mono ?_)) hside
    unfold sideR; rw [hw, hj]
    nlinarith
  have hL : Fintype.card {x // x ∈ ball n (sideR n w j)} ≤ N := by
    rw [Fintype.card_coe]; exact hside'
  have havg : α * (N : ℝ) * (Fintype.card {u // u ∈ U} : ℝ) ≤
      (Fintype.card {p // p ∈ edges n n w j U} : ℝ) := by
    rw [Fintype.card_coe, Fintype.card_coe]
    -- α N K ≤ |E|
    have hsub : (ball n (n * q * n)).card ≤ (ball n ((n * q + q) * n)).card :=
      Finset.card_le_card (ball_mono (by nlinarith))
    have htotR : ((tot : ℕ) : ℝ) = ((ball n ((n * q + q) * n)).card : ℝ) - (ball n (n * q * n)).card := by
      rw [htot, Nat.cast_sub hsub]
    have hpigR : (tot : ℝ) ≤ q * (shell n n j).card := by
      have : tot ≤ q * (shell n n j).card := by omega
      exact_mod_cast this
    have hER : ((n : ℝ) - 4) * (shell n n j).card * U.card ≤ ((edges n n w j U).card : ℝ) * (5 * n) := by
      exact_mod_cast hE
    have hK : (0 : ℝ) ≤ U.card := by positivity
    have hn4 : (0 : ℝ) ≤ (n : ℝ) - 4 := by
      have h4 : (4 : ℝ) ≤ n := (by exact_mod_cast hn)
      linarith
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [← htotR] at hdens
    have h1 : α * N * U.card * (q * (5 * n)) ≤ ((n : ℝ) - 4) * tot * U.card := by
      nlinarith [mul_le_mul_of_nonneg_right hdens hK]
    have h2 : ((n : ℝ) - 4) * tot * U.card ≤ ((n : ℝ) - 4) * (q * (shell n n j).card) * U.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpigR hn4) hK
    have h3 : ((n : ℝ) - 4) * (q * (shell n n j).card) * U.card ≤
        q * (((edges n n w j U).card : ℝ) * (5 * n)) := by nlinarith [hER]
    have h4 : α * N * U.card * (q * (5 * n)) ≤ ((edges n n w j U).card : ℝ) * (q * (5 * n)) := by
      nlinarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hcolor : (N : ℝ) ^ ((1 : ℝ) / 2 + 1 / 5) ≤ (Fintype.card {u // u ∈ U} : ℝ) := by
    rw [Fintype.card_coe]
    have hb0 : 0 < (ball n n).card := Finset.card_pos.mpr ⟨0, (mem_ball 0).mpr (by
      rw [nsq_zero]; exact_mod_cast hn0)⟩
    have hcR : ((D.card : ℕ) : ℝ) ≤ (U.card : ℝ) * (ball n n).card := by exact_mod_cast hcover
    have hb0R : (0 : ℝ) < (ball n n).card := by exact_mod_cast hb0
    have := hcol.trans hcR
    exact le_of_mul_le_mul_right this hb0R
  exact ⟨Witness.mk (E := {p // p ∈ edges n n w j U}) (L := {x // x ∈ ball n (sideR n w j)})
    (R := {x // x ∈ ball n (sideR n w j)}) (C := {u // u ∈ U}) F hL hL havg hcolor⟩

end DiscreteEntropy.ThinShell
