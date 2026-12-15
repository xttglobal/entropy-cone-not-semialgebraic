/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.SeparatedEvaluation
import Mathlib.Data.Finset.Sort

/-! A separated evaluation matrix has few small rows, even when it is rectangular.
This permits simultaneous control of a finite family without multiplying its polynomials. -/
noncomputable section
open scoped BigOperators
namespace DiscreteEntropy.Approximation.Separated

theorem matrix_small_rows_card_lt (m n : ℕ) (hn : 0 < n)
    (M : Fin m → Fin n → ℝ) (a : ℝ) (ha : 0 < a)
    (hM : ∀ r i, a ≤ M r i)
    (hsep : ∀ r s, r < s → ∀ i j, i < j →
      (2*(n : ℝ))^2*M r i*M s j ≤ M r j*M s i)
    (c : Fin n → ℝ) (hc : ∃ i, |c i| = 1) :
    (Finset.univ.filter (fun r => |∑ i, c i*M r i| < a/2)).card < n := by
  classical
  let B := Finset.univ.filter (fun r : Fin m => |∑ i, c i*M r i| < a/2)
  by_contra h
  have hb : n ≤ B.card := le_of_not_gt h
  let f : Fin n ↪o Fin m := B.orderEmbOfCardLe hb
  obtain ⟨r,hr⟩ := matrix_value_lower n hn (fun r i => M (f r) i) a ha
    (fun r i => hM (f r) i)
    (fun r s hrs i j hij => hsep (f r) (f s) (f.strictMono hrs) i j hij) c hc
  have hf : f r ∈ B := B.orderEmbOfCardLe_mem hb r
  exact (not_lt_of_ge hr) (Finset.mem_filter.mp hf).2

theorem exists_row_outside_family {I : Type*} [Fintype I]
    (m N : ℕ) (B : I → Finset (Fin m))
    (hB : ∀ i, (B i).card ≤ N) (hm : Fintype.card I*N < m) :
    ∃ r : Fin m, ∀ i, r ∉ B i := by
  classical
  let U := Finset.univ.biUnion B
  have hcard : U.card < m := by
    calc
      U.card ≤ ∑ i, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : I, N := Finset.sum_le_sum (fun i _ => hB i)
      _ = Fintype.card I*N := by simp
      _ < m := hm
  have hex : ∃ r : Fin m, r ∉ U := by
    by_contra h
    push Not at h
    have hh : (Finset.univ : Finset (Fin m)) ⊆ U := fun r _ => h r
    have hc := Finset.card_le_card hh
    simp only [Finset.card_univ,Fintype.card_fin] at hc
    omega
  obtain ⟨r,hr⟩ := hex
  refine ⟨r,fun i hi => hr ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩

end DiscreteEntropy.Approximation.Separated
