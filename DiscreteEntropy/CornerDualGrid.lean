/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.CornerSeparation

/-! A finite dual certificate excludes a polynomial sign representation of
one quadrant. This module is linear algebra on signed finite sets. -/
noncomputable section
open scoped BigOperators Classical
open Finset
namespace DiscreteEntropy.Approximation.Corner.SignGrid

abbrev Signed (I : Type*) := Bool × I

def reflect {I : Type*} : (Signed I → ℝ) →ₗ[ℝ] (Signed I → ℝ) where
  toFun u s := u (!s.1,s.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem reflect_apply {I : Type*} (u : Signed I → ℝ) (b : Bool) (i : I) :
    reflect u (b,i) = u (!b,i) := rfl

@[simp] theorem reflect_reflect {I : Type*} (u : Signed I → ℝ) :
    reflect (reflect u) = u := by
  funext s
  rcases s with ⟨b,i⟩
  cases b <;> rfl

def dual {I : Type*} [Fintype I] (a b : I → ℝ) : (Signed I → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ i, (a i * u (false,i) + b i * u (true,i))
  map_add' u v := by simp [mul_add, sum_add_distrib]; ring
  map_smul' c u := by
    change (∑ i, (a i*(c*u (false,i))+b i*(c*u (true,i)))) =
      c*∑ i, (a i*u (false,i)+b i*u (true,i))
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring

def dualKernel {I : Type*} [Fintype I] (a b : I → ℝ) : Submodule ℝ (Signed I → ℝ) :=
  (dual a b).ker ⊓ ((dual a b).comp reflect).ker

theorem mem_dualKernel {I : Type*} [Fintype I] (a b : I → ℝ) (u : Signed I → ℝ) :
    u ∈ dualKernel a b ↔ dual a b u = 0 ∧ dual a b (reflect u) = 0 := Iff.rfl

theorem reflect_mem {I : Type*} [Fintype I] (a b : I → ℝ) {u : Signed I → ℝ}
    (hu : u ∈ dualKernel a b) : reflect u ∈ dualKernel a b := by
  rw [mem_dualKernel] at hu ⊢
  simpa using hu.symm

theorem no_dominance {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, |b i| ≤ 2*a i)
    (u : Signed I → ℝ) (hu : u ∈ dualKernel a b)
    (hdom : ∀ i, 2*|u (true,i)| < u (false,i)) : False := by
  have hsum : 0 < ∑ i, (a i*u (false,i)+b i*u (true,i)) := by
    apply sum_pos
    · intro i _
      have hmul := mul_lt_mul_of_pos_left (hdom i) (ha i)
      have hneg := neg_abs_le (b i*u (true,i))
      rw [abs_mul] at hneg
      have hbound := mul_le_mul_of_nonneg_right (hb i) (abs_nonneg (u (true,i)))
      nlinarith only [hmul,hneg,hbound]
    · exact univ_nonempty
  have hz := (mem_dualKernel a b u).mp hu
  exact (ne_of_gt hsum) hz.1

def falseSign {I : Type*} (s : Signed I) : ℝ := if s.1 then 1 else -1

/-- Both row and column sections lie in the reflection-stable kernel of a
dual witness. Such a matrix cannot be negative only in the positive quadrant. -/
theorem no_quadrant_matrix {I : Type*} [Fintype I] [Nonempty I]
    (a b : I → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, |b i| ≤ 2*a i)
    (F : Signed I → Signed I → ℝ)
    (hrow : ∀ s, F s ∈ dualKernel a b)
    (hcol : ∀ s, (fun t => F t s) ∈ dualKernel a b)
    (hpp : ∀ i j, F (false,i) (false,j) < 0)
    (hpn : ∀ i j, 0 < F (false,i) (true,j))
    (hnp : ∀ i j, 0 < F (true,i) (false,j))
    (hnn : ∀ i j, 0 < F (true,i) (true,j)) : False := by
  let K := dualKernel a b
  let A : Signed I → I → ℝ := fun y x => F (true,x) y
  let B : Signed I → I → ℝ := fun y x => falseSign y * F (false,x) y
  have hA (y : Signed I) (x : I) : 0 < A y x := by
    rcases y with ⟨c,j⟩
    cases c
    · exact hnp x j
    · exact hnn x j
  have hB (y : Signed I) (x : I) : 0 < B y x := by
    rcases y with ⟨c,j⟩
    cases c
    · simpa [B,falseSign] using neg_pos.mpr (hpp x j)
    · simpa [B,falseSign] using hpn x j
  have hno (u v : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
      (hl : ∀ y, ∑ x, A y x*u x ≤ 2*∑ x, B y x*v x)
      (hr : ∀ y, ∑ x, B y x*v x ≤ 2*∑ x, A y x*u x) : u=0 ∧ v=0 := by
    have hu0 : u=0 := by
      by_contra hune
      have hex : ∃ i, 0<u i := by
        by_contra! hn
        apply hune
        funext i
        exact le_antisymm (hn i) (hu i)
      let q : Signed I → ℝ := ∑ x, u x • F (true,x)
      let p : Signed I → ℝ := -(∑ x, v x • F (false,x))
      have hq : q ∈ K := K.sum_mem fun i _ => K.smul_mem _ (hrow (true,i))
      have hp : p ∈ K := K.neg_mem (K.sum_mem fun i _ => K.smul_mem _ (hrow (false,i)))
      have hqpos (y : Signed I) : 0<q y := by
        obtain ⟨i,hi⟩ := hex
        change 0 < (∑ x, u x • F (true,x)) y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sum_pos' (fun x _ => mul_nonneg (hu x) (hA y x).le)
          ⟨i,mem_univ i,mul_pos hi (hA y i)⟩
      let U := q + reflect q + (4/5 : ℝ) • (p-reflect p)
      have hU : U ∈ K := K.add_mem (K.add_mem hq (reflect_mem a b hq))
        (K.smul_mem _ (K.sub_mem hp (reflect_mem a b hp)))
      apply no_dominance a b ha hb U hU
      intro i
      have hlp := hl (false,i)
      have hrp := hr (false,i)
      have hln := hl (true,i)
      have hrn := hr (true,i)
      have hqp : ∑ x, A (false,i) x*u x = q (false,i) := by
        simp [q,A,mul_comm]
      have hqn : ∑ x, A (true,i) x*u x = q (true,i) := by
        simp [q,A,mul_comm]
      have hbp : ∑ x, B (false,i) x*v x = p (false,i) := by
        simp [p,B,falseSign,mul_comm]
      have hbn : ∑ x, B (true,i) x*v x = -p (true,i) := by
        simp [p,B,falseSign,mul_comm]
      rw [hqp,hbp] at hlp hrp
      rw [hqn,hbn] at hln hrn
      have hsum := add_pos (hqpos (false,i)) (hqpos (true,i))
      have hUpos : (7/5 : ℝ)*(q (false,i)+q (true,i)) ≤ U (false,i) := by
        simp only [U,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,reflect_apply,Bool.not_false]
        linarith only [hlp,hln]
      have hUabs : |U (true,i)| ≤ (3/5 : ℝ)*(q (false,i)+q (true,i)) := by
        rw [abs_le]
        simp only [U,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,reflect_apply,Bool.not_true]
        constructor <;> linarith only [hlp,hrp,hln,hrn]
      linarith only [hsum,hUpos,hUabs]
    refine ⟨hu0,?_⟩
    funext i
    have hvsum := hr (false,i)
    rw [hu0] at hvsum
    simp only [Pi.zero_apply,mul_zero,sum_const_zero,mul_zero] at hvsum
    have hterm := single_le_sum (fun x _ => mul_nonneg (hB (false,i) x).le (hv x)) (mem_univ i)
    have hprod : B (false,i) i * v i ≤ 0 := hterm.trans hvsum
    apply le_antisymm ?_ (hv i)
    by_contra hvi
    exact (not_lt_of_ge hprod) (mul_pos (hB (false,i) i) (lt_of_not_ge hvi))
  obtain ⟨w,z,hw,hz,hsep⟩ := pair_alternative A B hno
  let V : Signed I → ℝ := ∑ y, (w y • reflect (fun x => F x y) +
    (z y*falseSign y) • (fun x => F x y))
  have hV : V ∈ K := K.sum_mem fun y _ => K.add_mem
    (K.smul_mem _ (reflect_mem a b (hcol y))) (K.smul_mem _ (hcol y))
  apply no_dominance a b ha hb V hV
  intro i
  have hvp : V (false,i) = ∑ y, (w y*A y i+z y*B y i) := by
    simp [V,A,B,reflect_apply,mul_assoc]
  have hvn : V (true,i) = ∑ y, (w y*F (false,i) y+
      z y*falseSign y*F (true,i) y) := by
    simp [V,reflect_apply]
  have hterm (y : Signed I) :
      |w y*F (false,i) y+z y*falseSign y*F (true,i) y| = z y*A y i+w y*B y i := by
    rcases y with ⟨c,j⟩
    cases c
    · have hp := mul_nonpos_of_nonneg_of_nonpos (hw (false,j)) (hpp i j).le
      have hn := mul_nonneg (hz (false,j)) (hnp i j).le
      simp only [falseSign,Bool.false_eq_true,if_false,mul_neg_one,A,B,neg_mul,one_mul]
      rw [abs_of_nonpos (by linarith only [hp,hn])]
      ring
    · have hp := mul_nonneg (hw (true,j)) (hpn i j).le
      have hn := mul_nonneg (hz (true,j)) (hnn i j).le
      simp only [falseSign,if_true,mul_one,A,B,one_mul]
      rw [abs_of_nonneg (add_nonneg hp hn)]
      ring
  have hbound : |V (true,i)| ≤ ∑ y, (z y*A y i+w y*B y i) := by
    rw [hvn]
    calc
      _ ≤ ∑ y, |w y*F (false,i) y+z y*falseSign y*F (true,i) y| := abs_sum_le_sum_abs _ _
      _ = _ := sum_congr rfl fun y _ => hterm y
  rw [hvp]
  exact (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_lt (hsep i)

end DiscreteEntropy.Approximation.Corner.SignGrid
