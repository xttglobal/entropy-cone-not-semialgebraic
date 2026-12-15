/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.CornerGeometricRatio
import DiscreteEntropy.PolynomialCoefficientBounds

/-! A finite geometric grid gives an exponential-in-degree corner witness. -/
noncomputable section
open scoped BigOperators Classical
open Finset MvPolynomial
namespace DiscreteEntropy.Approximation.Corner.SignGrid
open Geometric

def rowPolynomial (P : MvPolynomial (Fin 2) ℝ) (x t : ℝ) : Polynomial ℝ :=
  ∑ m ∈ P.support, Polynomial.monomial (m 1) (P.coeff m*x^(m 0)*t^(m 1))

def colPolynomial (P : MvPolynomial (Fin 2) ℝ) (t y : ℝ) : Polynomial ℝ :=
  ∑ m ∈ P.support, Polynomial.monomial (m 0) (P.coeff m*t^(m 0)*y^(m 1))

theorem row_eval (P : MvPolynomial (Fin 2) ℝ) (x t y : ℝ) :
    (rowPolynomial P x t).eval y = eval ![x,t*y] P := by
  rw [rowPolynomial,Polynomial.eval_finsetSum,plane_eval_sum]
  apply sum_congr rfl
  intro m _
  simp only [Polynomial.eval_monomial,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,mul_pow]
  ring

theorem col_eval (P : MvPolynomial (Fin 2) ℝ) (t y x : ℝ) :
    (colPolynomial P t y).eval x = eval ![t*x,y] P := by
  rw [colPolynomial,Polynomial.eval_finsetSum,plane_eval_sum]
  apply sum_congr rfl
  intro m _
  simp only [Polynomial.eval_monomial,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,mul_pow]
  ring

theorem row_degree (P : MvPolynomial (Fin 2) ℝ) (x t : ℝ) :
    (rowPolynomial P x t).natDegree≤P.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hh := support_plane_degree P hm
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem col_degree (P : MvPolynomial (Fin 2) ℝ) (t y : ℝ) :
    (colPolynomial P t y).natDegree≤P.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hh := support_plane_degree P hm
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem no_polynomial_quadrant (P : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (hd : P.totalDegree≤d) (t : ℝ)
    (hpp : ∀ i j, eval ![t*grid d i,t*grid d j] P<0)
    (hpn : ∀ i j, 0<eval ![t*grid d i,-(t*grid d j)] P)
    (hnp : ∀ i j, 0<eval ![-(t*grid d i),t*grid d j] P)
    (hnn : ∀ i j, 0<eval ![-(t*grid d i),-(t*grid d j)] P) : False := by
  let F : Signed (Fin (d+1)) → Signed (Fin (d+1)) → ℝ :=
    fun x y => eval ![t*node d x,t*node d y] P
  apply no_quadrant_matrix (fun i => weight d (false,i)) (fun i => weight d (true,i))
    (weight_pos d) (weight_comparison d) F
  · intro s
    simpa only [F,row_eval] using polynomial_mem_kernel d (rowPolynomial P (t*node d s) t)
      ((row_degree P _ _).trans hd)
  · intro s
    simpa only [F,col_eval] using polynomial_mem_kernel d (colPolynomial P t (t*node d s))
      ((col_degree P _ _).trans hd)
  · simpa [F,node] using hpp
  · simpa [F,node] using hpn
  · simpa [F,node] using hnp
  · simpa [F,node] using hnn

def errorFloor (d : ℕ) : ℝ := 1/(4*256^d)

theorem errorFloor_pos (d : ℕ) : 0<errorFloor d := by unfold errorFloor; positivity

theorem scaled_grid_bounds (d : ℕ) (j : Fin (d+1)) :
    errorFloor d≤errorFloor d*grid d j ∧ errorFloor d*grid d j≤1/4 := by
  have hlo : (1 : ℝ)≤grid d j := one_le_pow₀ (by norm_num : (1 : ℝ)≤256)
  have hhi : grid d j≤(256 : ℝ)^d := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hlo (errorFloor_pos d).le]
  · have hh := mul_le_mul_of_nonneg_left hhi (errorFloor_pos d).le
    have he : errorFloor d*256^d=(1/4 : ℝ) := by unfold errorFloor; field_simp
    exact hh.trans_eq he

theorem scaled_node_abs (d : ℕ) (s : Signed (Fin (d+1))) :
    |errorFloor d*node d s|≤1/4 := by
  rcases s with ⟨b,j⟩
  have hp : 0<errorFloor d*grid d j := mul_pos (errorFloor_pos d) (grid_pos d j)
  cases b <;> simpa [node,abs_of_pos hp] using (scaled_grid_bounds d j).2

theorem polynomial_corner (P : MvPolynomial (Fin 2) ℝ) (d : ℕ) (hd : P.totalDegree≤d)
    (htriangle : ∀ x y : ℝ, 0≤x → 0≤y → x+y≤1 → eval ![x,y] P≤0) :
    ∃ z : Plane, |z 0|≤1/4 ∧ |z 1|≤1/4 ∧
      (z 0≤-errorFloor d ∨ z 1≤-errorFloor d) ∧ eval z P≤0 := by
  let t := errorFloor d
  let G := Signed (Fin (d+1))
  let point (s : G × G) : Plane := ![t*node d s.1,t*node d s.2]
  by_contra hn
  have hout (s : G × G) (hs : s.1.1=true ∨ s.2.1=true) : 0<eval (point s) P := by
    apply lt_of_not_ge
    intro he
    apply hn
    refine ⟨point s,scaled_node_abs d s.1,scaled_node_abs d s.2,?_,he⟩
    rcases hs with hs | hs
    · apply Or.inl
      have hb := (scaled_grid_bounds d s.1.2).1
      simpa [point,t,node,hs] using neg_le_neg hb
    · apply Or.inr
      have hb := (scaled_grid_bounds d s.2.2).1
      simpa [point,t,node,hs] using neg_le_neg hb
  let g (s : G × G) : ℝ := if s.1.1=false ∧ s.2.1=false then 1 else eval (point s) P
  have hg (s : G × G) : 0<g s := by
    dsimp [g]
    split_ifs with hs
    · norm_num
    · apply hout
      rcases s with ⟨⟨b,i⟩,⟨c,j⟩⟩
      cases b <;> cases c <;> simp_all
  obtain ⟨s,_,hs⟩ := exists_min_image univ g univ_nonempty
  let c := g s/2
  have hc : 0<c := div_pos (hg s) (by norm_num)
  have hcsmall (v : G × G) : c<g v := by
    have hh := hs v (mem_univ v)
    dsimp [c]
    linarith only [hh,hg s]
  let Q : MvPolynomial (Fin 2) ℝ := P-C c
  have hQ : Q.totalDegree≤d := (totalDegree_sub_C_le P c).trans hd
  apply no_polynomial_quadrant Q d hQ t
  · intro i j
    have hi := scaled_grid_bounds d i
    have hj := scaled_grid_bounds d j
    have hip := mul_pos (errorFloor_pos d) (grid_pos d i)
    have hjp := mul_pos (errorFloor_pos d) (grid_pos d j)
    have he := htriangle (t*grid d i) (t*grid d j) hip.le hjp.le (by dsimp [t]; linarith only [hi.2,hj.2])
    simp only [Q,eval_sub,eval_C]
    linarith only [he,hc]
  · intro i j
    have hh := hcsmall ((false,i),(true,j))
    simp only [g,point,node,Bool.false_eq_true,Bool.true_eq_false,and_false,if_false,if_true,mul_neg] at hh
    simpa only [Q,eval_sub,eval_C,sub_pos] using hh
  · intro i j
    have hh := hcsmall ((true,i),(false,j))
    simp only [g,point,node,Bool.false_eq_true,Bool.true_eq_false,false_and,if_false,if_true,mul_neg] at hh
    simpa only [Q,eval_sub,eval_C,sub_pos] using hh
  · intro i j
    have hh := hcsmall ((true,i),(true,j))
    simp only [g,point,node,Bool.true_eq_false,false_and,if_false,if_true,mul_neg] at hh
    simpa only [Q,eval_sub,eval_C,sub_pos] using hh

end DiscreteEntropy.Approximation.Corner.SignGrid
