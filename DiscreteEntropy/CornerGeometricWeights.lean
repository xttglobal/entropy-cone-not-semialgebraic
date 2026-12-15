/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.CornerDualGrid
import Mathlib.LinearAlgebra.Lagrange

/-! Explicit Lagrange annihilators on a signed geometric grid. -/
noncomputable section
open scoped BigOperators Classical
open Finset Polynomial
namespace DiscreteEntropy.Approximation.Corner.SignGrid.Geometric

def grid (d : ℕ) (j : Fin (d+1)) : ℝ := 256^j.val
def node (d : ℕ) (s : Signed (Fin (d+1))) : ℝ :=
  if s.1 then -grid d s.2 else grid d s.2
def midpoint (d : ℕ) (k : Fin d) : ℝ := 16*256^k.val
def numerator (d : ℕ) : Polynomial ℝ := ∏ k : Fin d, (X-C (midpoint d k))
def denominator (d : ℕ) (s : Signed (Fin (d+1))) : ℝ :=
  ∏ t ∈ univ.erase s, (node d s-node d t)
def weight (d : ℕ) (s : Signed (Fin (d+1))) : ℝ :=
  (numerator d).eval (node d s)/denominator d s

theorem grid_pos (d : ℕ) (j : Fin (d+1)) : 0<grid d j := by unfold grid; positivity

theorem grid_strictMono (d : ℕ) : StrictMono (grid d) := by
  intro i j hij
  exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ)<256) hij

theorem node_injective (d : ℕ) : Function.Injective (node d) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ he
  cases b <;> cases c
  · simp only [node,Bool.false_eq_true,if_false] at he
    exact Prod.ext rfl ((grid_strictMono d).injective he)
  · have hi := grid_pos d i
    have hj := grid_pos d j
    simp only [node,Bool.false_eq_true,if_false,if_true] at he
    linarith only [hi,hj,he]
  · have hi := grid_pos d i
    have hj := grid_pos d j
    simp only [node,Bool.false_eq_true,if_false,if_true] at he
    linarith only [hi,hj,he]
  · simp only [node,if_true,neg_inj] at he
    exact Prod.ext rfl ((grid_strictMono d).injective he)

theorem denominator_ne_zero (d : ℕ) (s : Signed (Fin (d+1))) : denominator d s≠0 := by
  apply prod_ne_zero_iff.mpr
  intro t ht
  apply sub_ne_zero.mpr
  intro he
  have := node_injective d he
  exact (mem_erase.mp ht).1 this.symm

theorem numerator_degree (d : ℕ) : (numerator d).natDegree≤d := by
  simp [numerator]

/-- The leading coefficient of the interpolation formula vanishes. -/
theorem annihilate (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree≤d) :
    ∑ s, weight d s*p.eval (node d s)=0 := by
  let q := numerator d*p
  have hq : q.natDegree≤2*d := natDegree_mul_le.trans (by
    have hn := numerator_degree d
    omega)
  have hcard : (univ : Finset (Signed (Fin (d+1)))).card=2*(d+1) := by simp [Signed]
  have hh := Lagrange.coeff_eq_sum (s := (univ : Finset (Signed (Fin (d+1)))))
    (v := node d) (P := q) (node_injective d).injOn (by
      apply degree_le_natDegree.trans_lt
      have hnat : q.natDegree<(univ : Finset (Signed (Fin (d+1)))).card := by
        rw [hcard]
        omega
      exact_mod_cast hnat)
  have hz : q.coeff ((univ : Finset (Signed (Fin (d+1)))).card-1)=0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [hcard]
    omega
  rw [hz] at hh
  rw [hh]
  apply sum_congr rfl
  intro s _
  simp only [q,eval_mul,weight,denominator]
  ring

theorem polynomial_mem_kernel (d : ℕ) (p : Polynomial ℝ) (hp : p.natDegree≤d) :
    (fun s => p.eval (node d s)) ∈
      dualKernel (fun i => weight d (false,i)) (fun i => weight d (true,i)) := by
  rw [mem_dualKernel]
  constructor
  · have hh := annihilate d p hp
    simp only [Fintype.sum_prod_type,Fintype.sum_bool] at hh
    simpa [dual,LinearMap.coe_mk,AddHom.coe_mk,sum_add_distrib,add_comm] using hh
  · have hdeg : (p.comp (-X)).natDegree≤d := by
      exact (natDegree_comp_le.trans (by simpa using hp))
    have hh := annihilate d (p.comp (-X)) hdeg
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,eval_comp,eval_neg,eval_X] at hh
    simpa [dual,reflect,node,LinearMap.coe_mk,AddHom.coe_mk,sum_add_distrib,add_comm] using hh

theorem product_erase_eq_succAbove {d : ℕ} (j : Fin (d+1)) (f : Fin (d+1) → ℝ) :
    ∏ k ∈ univ.erase j, f k = ∏ k : Fin d, f (j.succAbove k) := by
  have he : (univ : Finset (Fin (d+1))).erase j = univ.map (Fin.succAboveEmb j) := by
    rw [Fin.univ_succAbove d j]
    simp
  rw [he,prod_map]
  rfl

theorem denominator_pos_formula (d : ℕ) (j : Fin (d+1)) :
    denominator d (false,j) = (∏ k, (grid d j+grid d k))*
      ∏ k : Fin d, (grid d j-grid d (j.succAbove k)) := by
  have he : denominator d (false,j) =
      ∏ t : Signed (Fin (d+1)), if t=(false,j) then 1 else node d (false,j)-node d t := by
    rw [← prod_erase (s := univ) (a := (false,j)) (f := fun t =>
      if t=(false,j) then 1 else node d (false,j)-node d t) (by simp)]
    apply prod_congr rfl
    intro t ht
    simp [(mem_erase.mp ht).1]
  rw [he,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [Prod.mk.injEq,Bool.true_eq_false,false_and,if_false,node,if_true,
    Bool.false_eq_true,if_false,true_and]
  congr 1
  · simp
  · rw [← product_erase_eq_succAbove j (fun k => grid d j-grid d k)]
    rw [← prod_erase (s := univ) (a := j) (f := fun k =>
      if k=j then 1 else grid d j-grid d k) (by simp)]
    apply prod_congr rfl
    intro k hk
    simp [(mem_erase.mp hk).1]

theorem denominator_neg_formula (d : ℕ) (j : Fin (d+1)) :
    denominator d (true,j) = -denominator d (false,j) := by
  have he : denominator d (true,j) =
      ∏ t : Signed (Fin (d+1)), if t=(true,j) then 1 else node d (true,j)-node d t := by
    rw [← prod_erase (s := univ) (a := (true,j)) (f := fun t =>
      if t=(true,j) then 1 else node d (true,j)-node d t) (by simp)]
    apply prod_congr rfl
    intro t ht
    simp [(mem_erase.mp ht).1]
  have hsame : (∏ k : Fin (d+1), if k=j then (1 : ℝ) else -grid d j+grid d k) =
      ∏ k : Fin d, -(grid d j-grid d (j.succAbove k)) := by
    rw [← product_erase_eq_succAbove j (fun k => -(grid d j-grid d k))]
    rw [← prod_erase (s := univ) (a := j) (f := fun k =>
      if k=j then 1 else -grid d j+grid d k) (by simp)]
    apply prod_congr rfl
    intro k hk
    simp only [if_neg (mem_erase.mp hk).1]
    ring
  rw [he,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [Prod.mk.injEq,Bool.false_eq_true,false_and,if_false,node,if_true,
    Bool.false_eq_true,if_false,true_and]
  change (∏ k : Fin (d+1), if k=j then (1 : ℝ) else -grid d j- -grid d k)*
    (∏ k, (-grid d j-grid d k)) = -denominator d (false,j)
  have hsame' : (∏ k : Fin (d+1), if k=j then (1 : ℝ) else -grid d j- -grid d k) =
      ∏ k : Fin d, -(grid d j-grid d (j.succAbove k)) := by
    convert hsame using 1
    apply prod_congr rfl
    intro k _
    split_ifs <;> ring
  rw [hsame',denominator_pos_formula]
  simp_rw [show ∀ k, -grid d j-grid d k = -(grid d j+grid d k) by intro k; ring]
  rw [prod_neg,prod_neg]
  simp only [card_univ,Fintype.card_fin,pow_succ]
  calc
    _ = -(((-1 : ℝ)^d*(-1)^d)*
      ((∏ k, (grid d j+grid d k))*∏ k : Fin d, (grid d j-grid d (j.succAbove k)))) := by ring
    _ = _ := by rw [← pow_add,← two_mul,pow_mul]; norm_num

theorem interlacing_factor_pos (d : ℕ) (j : Fin (d+1)) (k : Fin d) :
    0 < (grid d j-midpoint d k)/(grid d j-grid d (j.succAbove k)) := by
  by_cases hk : k.castSucc<j
  · rw [Fin.succAbove_of_castSucc_lt _ _ hk]
    have hstep : midpoint d k < grid d k.succ := by
      dsimp [midpoint,grid]
      rw [pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℝ)<256) k.val]
    have hj : grid d k.succ≤grid d j := (grid_strictMono d).monotone (by
      simp only [Fin.lt_def,Fin.val_castSucc] at hk
      simp only [Fin.le_def,Fin.val_succ]
      omega)
    exact div_pos (sub_pos.mpr (hstep.trans_le hj)) (sub_pos.mpr (grid_strictMono d hk))
  · have hjk : j≤k.castSucc := le_of_not_gt hk
    rw [Fin.succAbove_of_le_castSucc _ _ hjk]
    have hstep : grid d k.castSucc < midpoint d k := by
      dsimp [midpoint,grid]
      nlinarith [pow_pos (by norm_num : (0 : ℝ)<256) k.val]
    have hj := (grid_strictMono d).monotone hjk
    have hj' : j<k.succ := by
      simp only [Fin.le_def,Fin.val_castSucc] at hjk
      simp only [Fin.lt_def,Fin.val_succ]
      omega
    exact div_pos_of_neg_of_neg (sub_neg.mpr (hj.trans_lt hstep))
      (sub_neg.mpr (grid_strictMono d hj'))

theorem weight_pos (d : ℕ) (j : Fin (d+1)) : 0<weight d (false,j) := by
  have he : weight d (false,j) =
      (∏ k : Fin d, (grid d j-midpoint d k)/(grid d j-grid d (j.succAbove k))) /
      (∏ k, (grid d j+grid d k)) := by
    simp only [weight,node,Bool.false_eq_true,if_false,denominator_pos_formula,numerator,eval_prod,eval_sub,eval_X,eval_C]
    rw [prod_div_distrib]
    ring
  rw [he]
  apply div_pos
  · exact prod_pos fun k _ => interlacing_factor_pos d j k
  · exact prod_pos fun k _ => add_pos (grid_pos d j) (grid_pos d k)

end DiscreteEntropy.Approximation.Corner.SignGrid.Geometric
