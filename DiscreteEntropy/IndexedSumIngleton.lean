/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.IndexedReplicaTelescope

/-! Same-output-pair sum-Ingleton inequalities. All extensions below use
the actual AE conditional-copy theorem. This module does not assert
four-variable nonsemialgebraicity or a W upper bound. -/
noncomputable section
open scoped Classical
namespace DiscreteEntropy.Indexed.SumIngleton
universe u
variable {ι : Type u}
local instance : DecidableEq (Option ι) := Classical.decEq _

def Ing (h : Profile ι) (x y a b : Coordinate ι) : ℝ :=
  -conditionalMutualInfo h x y ∅ + conditionalMutualInfo h x y a +
    conditionalMutualInfo h x y b + conditionalMutualInfo h a b ∅

def Star (h : Profile ι) (x y a : Coordinate ι) : ℝ :=
  conditionalMutualInfo h x a y + conditionalMutualInfo h y a x

def CE (h : Profile ι) (a b : Coordinate ι) : ℝ := h (a ∪ b)-h b

theorem star_entropy (h : Profile ι) (x y w : Coordinate ι) :
    Star h x y w = CE h w x + CE h w y-2*CE h w (x ∪ y) := by
  simp only [Star, CE, conditionalMutualInfo, Finset.union_left_comm, Finset.union_comm]
  ring

theorem common_gap (h : Profile ι) (x y c d w : Coordinate ι) :
    Ing h x y c d + conditionalMutualInfo h x y w + CE h w x + CE h w y +
        CE h w (x ∪ y) =
      conditionalMutualInfo h x y (w ∪ c) + conditionalMutualInfo h x y (w ∪ d) +
      conditionalMutualInfo h c d w + CE h w (x ∪ y ∪ c) +
      CE h w (x ∪ y ∪ d) + CE h w (c ∪ d) +
      conditionalMutualInfo h w c x + conditionalMutualInfo h w c y +
      conditionalMutualInfo h w d x + conditionalMutualInfo h w d y := by
  simp only [Ing, CE, conditionalMutualInfo, Finset.union_left_comm, Finset.union_comm,
    Finset.union_empty]
  ring

theorem contraction_gap (h : Profile ι) (x y a b w : Coordinate ι) :
    Ing h x y a b - conditionalMutualInfo h x y (a ∪ w) -
        conditionalMutualInfo h x y (b ∪ w) + conditionalMutualInfo h x y w +
        CE h w x + CE h w y + CE h w (x ∪ y) =
      conditionalMutualInfo h a b w + CE h w (a ∪ b) +
      CE h w (x ∪ y ∪ a) + CE h w (x ∪ y ∪ b) +
      conditionalMutualInfo h w a x + conditionalMutualInfo h w a y +
      conditionalMutualInfo h w b x + conditionalMutualInfo h w b y := by
  simp only [Ing, CE, conditionalMutualInfo, Finset.union_left_comm, Finset.union_comm,
    Finset.union_empty]
  ring

theorem ci_subset {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (w z : Coordinate ι) {s t : Coordinate ι} (ht : t ⊆ s)
    (hci : conditionalMutualInfo h w s z = 0) : conditionalMutualInfo h w t z = 0 := by
  have hn := almostEntropic_conditionalMutualInfo_nonneg hh w t z
  have hi := conditionalMutualInfo_mono_right hh w z ht
  linarith

theorem ce_of_ci (h : Profile ι) (w z s : Coordinate ι)
    (hci : conditionalMutualInfo h w s z = 0) : CE h w (z ∪ s) = CE h w z := by
  simp only [CE, conditionalMutualInfo, Finset.union_left_comm, Finset.union_comm] at *
  linarith

theorem ce_lower_of_ci {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (w z s : Coordinate ι) (hci : conditionalMutualInfo h w s z = 0) :
    CE h w z ≤ CE h w s := by
  have he := ce_of_ci h w z s hci
  have hi := conditionalEntropy_conditioning_union_le hh w z s
  change CE h w (z ∪ s) ≤ CE h w s at hi
  linarith

theorem common_bound_markov {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (x y c d w : Coordinate ι)
    (hci : conditionalMutualInfo h w (c ∪ d) (x ∪ y) = 0) :
    0 ≤ Ing h x y c d + conditionalMutualInfo h x y w + Star h x y w := by
  have hc := ce_of_ci h w (x ∪ y) c (ci_subset hh w (x ∪ y) Finset.subset_union_left hci)
  have hd := ce_of_ci h w (x ∪ y) d (ci_subset hh w (x ∪ y) Finset.subset_union_right hci)
  have hcd := ce_lower_of_ci hh w (x ∪ y) (c ∪ d) hci
  have hgap := common_gap h x y c d w
  have hstar := star_entropy h x y w
  have hn1 := almostEntropic_conditionalMutualInfo_nonneg hh x y (w ∪ c)
  have hn2 := almostEntropic_conditionalMutualInfo_nonneg hh x y (w ∪ d)
  have hn3 := almostEntropic_conditionalMutualInfo_nonneg hh c d w
  have hn4 := almostEntropic_conditionalMutualInfo_nonneg hh w c x
  have hn5 := almostEntropic_conditionalMutualInfo_nonneg hh w c y
  have hn6 := almostEntropic_conditionalMutualInfo_nonneg hh w d x
  have hn7 := almostEntropic_conditionalMutualInfo_nonneg hh w d y
  linarith

theorem contraction_markov {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (x y a b w : Coordinate ι)
    (hci : conditionalMutualInfo h w (a ∪ b) (x ∪ y) = 0) :
    conditionalMutualInfo h x y (a ∪ w) + conditionalMutualInfo h x y (b ∪ w) ≤
      conditionalMutualInfo h x y w + Ing h x y a b + Star h x y w := by
  have ha := ce_of_ci h w (x ∪ y) a (ci_subset hh w (x ∪ y) Finset.subset_union_left hci)
  have hb := ce_of_ci h w (x ∪ y) b (ci_subset hh w (x ∪ y) Finset.subset_union_right hci)
  have hab := ce_lower_of_ci hh w (x ∪ y) (a ∪ b) hci
  have hgap := contraction_gap h x y a b w
  have hstar := star_entropy h x y w
  have hn1 := almostEntropic_conditionalMutualInfo_nonneg hh a b w
  have hn2 := almostEntropic_conditionalMutualInfo_nonneg hh w a x
  have hn3 := almostEntropic_conditionalMutualInfo_nonneg hh w a y
  have hn4 := almostEntropic_conditionalMutualInfo_nonneg hh w b x
  have hn5 := almostEntropic_conditionalMutualInfo_nonneg hh w b y
  linarith

theorem star_subadditive_markov {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (x y a w : Coordinate ι) (hci : conditionalMutualInfo h w a (x ∪ y) = 0) :
    Star h x y (a ∪ w) ≤ Star h x y a + Star h x y w := by
  have h1 := almostEntropic_conditionalMutualInfo_nonneg hh w a x
  have h2 := almostEntropic_conditionalMutualInfo_nonneg hh w a y
  have hid : Star h x y a + Star h x y w - Star h x y (a ∪ w) =
      conditionalMutualInfo h w a x + conditionalMutualInfo h w a y -
        2*conditionalMutualInfo h w a (x ∪ y) := by
    simp only [Star, conditionalMutualInfo, Finset.union_left_comm, Finset.union_comm]
    ring
  linarith

theorem old_ing [Fintype ι] {h : Profile ι} {q : Profile (Option ι)}
    {v u : Coordinate ι} (hc : CopyProfileRelation v u h q)
    (x y a b : Coordinate ι) :
    Ing q (x.image some) (y.image some) (a.image some) (b.image some) =
      Ing h x y a b := by
  unfold Ing
  have ho (s t : Coordinate ι) : conditionalMutualInfo q (s.image some) (t.image some) ∅ =
      conditionalMutualInfo h s t ∅ := by
    simpa only [Finset.image_empty] using hc.old_conditionalMutualInfo s t ∅
  rw [ho, hc.old_conditionalMutualInfo, hc.old_conditionalMutualInfo, ho]

theorem old_star [Fintype ι] {h : Profile ι} {q : Profile (Option ι)}
    {v u : Coordinate ι} (hc : CopyProfileRelation v u h q)
    (x y a : Coordinate ι) :
    Star q (x.image some) (y.image some) (a.image some) = Star h x y a := by
  unfold Star
  rw [hc.old_conditionalMutualInfo, hc.old_conditionalMutualInfo]

theorem copy_star [Fintype ι] {h : Profile ι} {q : Profile (Option ι)}
    {v u : Coordinate ι} (hc : CopyProfileRelation v u h q)
    (x y : Coordinate ι) (hxy : x ∪ y ⊆ u) :
    Star q (x.image some) (y.image some) {none} = Star h x y v := by
  unfold Star
  rw [hc.copy_conditional_information_eq x y hxy,
    hc.copy_conditional_information_eq y x (by simpa only [Finset.union_comm] using hxy)]

theorem copy_conditioned_pair [Fintype ι] {h : Profile ι} {q : Profile (Option ι)}
    {v u : Coordinate ι} (hc : CopyProfileRelation v u h q)
    (x y w : Coordinate ι) (hxyw : x ∪ y ∪ w ⊆ u) :
    conditionalMutualInfo q (x.image some) (y.image some) (insert none (w.image some)) =
      conditionalMutualInfo h x y (v ∪ w) := by
  have hw : w ⊆ u := Finset.subset_union_right.trans hxyw
  have hxw : x ∪ w ⊆ u := by
    intro i hi
    apply hxyw
    simp only [Finset.mem_union] at *
    tauto
  have hyw : y ∪ w ⊆ u := by
    intro i hi
    apply hxyw
    simp only [Finset.mem_union] at *
    tauto
  simp only [conditionalMutualInfo, Finset.union_insert, ← Finset.image_union]
  rw [hc.2.1 (x ∪ w) hxw, hc.2.1 (y ∪ w) hyw, hc.2.1 w hw,
    hc.2.1 (x ∪ y ∪ w) hxyw]
  simp only [Finset.union_left_comm, Finset.union_comm]

theorem copy_appended_star [Fintype ι] {h : Profile ι} {q : Profile (Option ι)}
    {v u : Coordinate ι} (hc : CopyProfileRelation v u h q)
    (x y w : Coordinate ι) (hxyw : x ∪ y ∪ w ⊆ u) :
    Star q (x.image some) (y.image some) (insert none (w.image some)) =
      Star h x y (v ∪ w) := by
  have hw : w ⊆ u := Finset.subset_union_right.trans hxyw
  have hxw : x ∪ w ⊆ u := by
    intro i hi
    apply hxyw
    simp only [Finset.mem_union] at *
    tauto
  have hyw : y ∪ w ⊆ u := by
    intro i hi
    apply hxyw
    simp only [Finset.mem_union] at *
    tauto
  simp only [Star, conditionalMutualInfo, Finset.insert_union, Finset.union_insert,
    ← Finset.image_union]
  have hwx : w ∪ x ⊆ u := by simpa only [Finset.union_comm] using hxw
  have hwy : w ∪ y ⊆ u := by simpa only [Finset.union_comm] using hyw
  have hxwy : x ∪ w ∪ y ⊆ u := by
    simpa only [Finset.union_left_comm, Finset.union_comm] using hxyw
  have hywx : y ∪ w ∪ x ⊆ u := by
    simpa only [Finset.union_left_comm, Finset.union_comm] using hxyw
  rw [hc.1, hc.1, hc.2.1 (w ∪ y) hwy, hc.2.1 (x ∪ w ∪ y) hxwy,
    hc.1, hc.1, hc.2.1 (w ∪ x) hwx, hc.2.1 (y ∪ w ∪ x) hywx]
  simp only [Finset.union_left_comm, Finset.union_comm]

theorem copy_pair [Fintype ι] {h : Profile ι} {q : Profile (Option ι)}
    {v u : Coordinate ι} (hc : CopyProfileRelation v u h q)
    (x y : Coordinate ι) (hxy : x ∪ y ⊆ u) :
    conditionalMutualInfo q (x.image some) (y.image some) {none} =
      conditionalMutualInfo h x y v := by
  simpa using
    copy_conditioned_pair hc x y ∅ (by simpa only [Finset.union_empty] using hxy)

theorem common_bound [Fintype ι] {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (x y c d w : Coordinate ι) :
    0 ≤ Ing h x y c d + conditionalMutualInfo h x y w + Star h x y w := by
  obtain ⟨q,hq,hcopy⟩ := almostEntropic_conditional_copy hh w (x ∪ y)
  have hci := hcopy.conditional_independence
  have hz := ci_subset hq ({none} : Coordinate (Option ι)) ((x ∪ y).image some)
    (Finset.image_subset_image (Finset.subset_univ (c ∪ d))) hci
  simp only [Finset.image_union] at hz
  have hb := common_bound_markov hq (x.image some) (y.image some)
    (c.image some) (d.image some) {none} hz
  rwa [old_ing hcopy, copy_pair hcopy x y (Finset.Subset.refl _),
    copy_star hcopy x y (Finset.Subset.refl _)] at hb

/-- A two-copy induction. The auxiliary is unrestricted: it is first
replaced by an actual conditional copy over the common output pair.
Every remaining term depends only on retained old rows or that marginal. -/
theorem family_aux (n : ℕ) :
    ∀ {ι : Type u} [Fintype ι] {h : Profile ι}, h ∈ AlmostEntropic ι →
      ∀ x y a b c d w : Coordinate ι,
        0 ≤ ((2 : ℝ)^n-1)*Ing h x y a b + (2 : ℝ)^n*Ing h x y c d +
          conditionalMutualInfo h x y w +
          (((n : ℝ)-1)*(2 : ℝ)^n+1)*(Star h x y a+Star h x y b) +
          (2*(2 : ℝ)^n-1)*Star h x y w := by
  induction n with
  | zero =>
    intro ι _ h hh x y a b c d w
    convert common_bound hh x y c d w using 1
    norm_num
  | succ n ih =>
    intro ι _ h hh x y a b c d w
    obtain ⟨q,hq,hcopy⟩ := almostEntropic_conditional_copy hh w (x ∪ y)
    let xx := x.image some
    let yy := y.image some
    let aa := a.image some
    let bb := b.image some
    let cc := c.image some
    let dd := d.image some
    let ww : Coordinate (Option ι) := {none}
    have hci (s : Coordinate ι) : conditionalMutualInfo q ww (s.image some) (xx ∪ yy) = 0 := by
      have hz := ci_subset hq ({none} : Coordinate (Option ι)) ((x ∪ y).image some)
        (Finset.image_subset_image (Finset.subset_univ s)) hcopy.conditional_independence
      simpa only [ww,xx,yy,Finset.image_union] using hz
    have hpowAll : ∀ m : ℕ, (1 : ℝ) ≤ (2 : ℝ)^m := by
      intro m
      induction m with
      | zero => norm_num
      | succ m hm => rw [pow_succ]; nlinarith
    have hpow := hpowAll n
    have hdpos : 0 ≤ 2*(2 : ℝ)^n-1 := by linarith
    have branch (v : Coordinate (Option ι))
        (hcv : conditionalMutualInfo q ww v (xx ∪ yy) = 0) :
        0 ≤ ((2 : ℝ)^n-1)*Ing q xx yy aa bb + (2 : ℝ)^n*Ing q xx yy cc dd +
          conditionalMutualInfo q xx yy (v ∪ ww) +
          (((n : ℝ)-1)*(2 : ℝ)^n+1)*(Star q xx yy aa+Star q xx yy bb) +
          (2*(2 : ℝ)^n-1)*(Star q xx yy ww+Star q xx yy v) := by
      obtain ⟨p,hp,hpCopy⟩ := almostEntropic_conditional_copy hq v (xx ∪ yy ∪ ww)
      have hi := ih hp (xx.image some) (yy.image some) (aa.image some) (bb.image some)
        (cc.image some) (dd.image some) (insert none (ww.image some))
      rw [old_ing hpCopy, old_ing hpCopy,
        copy_conditioned_pair hpCopy xx yy ww (Finset.Subset.refl _),
        old_star hpCopy, old_star hpCopy,
        copy_appended_star hpCopy xx yy ww (Finset.Subset.refl _)] at hi
      have hs := star_subadditive_markov hq xx yy v ww hcv
      have hm := mul_le_mul_of_nonneg_left hs hdpos
      linarith
    have hA := branch aa (hci a)
    have hB := branch bb (hci b)
    have hcAB : conditionalMutualInfo q ww (aa ∪ bb) (xx ∪ yy) = 0 := by
      simpa only [aa,bb,Finset.image_union] using hci (a ∪ b)
    have hcontract := contraction_markov hq xx yy aa bb ww hcAB
    have hqresult :
        0 ≤ ((2 : ℝ)^(n+1)-1)*Ing q xx yy aa bb + (2 : ℝ)^(n+1)*Ing q xx yy cc dd +
          conditionalMutualInfo q xx yy ww +
          ((((n+1 : ℕ) : ℝ)-1)*(2 : ℝ)^(n+1)+1)*(Star q xx yy aa+Star q xx yy bb) +
          (2*(2 : ℝ)^(n+1)-1)*Star q xx yy ww := by
      simp only [pow_succ,Nat.cast_add,Nat.cast_one]
      nlinarith only [hA,hB,hcontract]
    dsimp only [xx,yy,aa,bb,cc,dd,ww] at hqresult
    rwa [old_ing hcopy, old_ing hcopy,
      copy_pair hcopy x y (Finset.Subset.refl _), old_star hcopy, old_star hcopy,
      copy_star hcopy x y (Finset.Subset.refl _)] at hqresult

/-- The unconditional exponential family on six arbitrary observed tuples. -/
theorem family [Fintype ι] {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (n : ℕ) (x y a b c d : Coordinate ι) :
    0 ≤ ((2 : ℝ)^n-1)*Ing h x y a b + (2 : ℝ)^n*Ing h x y c d +
      conditionalMutualInfo h x y ∅ +
      (((n : ℝ)-1)*(2 : ℝ)^n+1)*(Star h x y a+Star h x y b) := by
  have hi := family_aux n hh x y a b c d ∅
  have he : Star h x y ∅ = 0 := by
    simp only [Star,conditionalMutualInfo,Finset.empty_union,Finset.union_empty]
    ring
  simpa only [he,mul_zero,add_zero] using hi

theorem ing_base {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (x y a b : Coordinate ι) : 0 ≤ Ing h x y a b + conditionalMutualInfo h x y ∅ := by
  have h1 := almostEntropic_conditionalMutualInfo_nonneg hh x y a
  have h2 := almostEntropic_conditionalMutualInfo_nonneg hh x y b
  have h3 := almostEntropic_conditionalMutualInfo_nonneg hh a b ∅
  unfold Ing
  linarith

theorem family_equal_coeff [Fintype ι] {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (n : ℕ) (x y a b c d : Coordinate ι) :
    0 ≤ (2 : ℝ)^n*(Ing h x y a b+Ing h x y c d)+
      2*conditionalMutualInfo h x y ∅ +
      (((n : ℝ)-1)*(2 : ℝ)^n+1)*(Star h x y a+Star h x y b) := by
  have hi := family hh n x y a b c d
  have hs := ing_base hh x y a b
  nlinarith only [hi,hs]

theorem power_lower (n : ℕ) : (n : ℝ)+1 ≤ (2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n hn =>
    simp only [Nat.cast_add,Nat.cast_one,pow_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem sum_nonneg_of_star_zero [Fintype ι] {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (x y a b c d : Coordinate ι) (hE : Star h x y a+Star h x y b=0) :
    0 ≤ Ing h x y a b+Ing h x y c d := by
  by_contra hbad
  have hs : 0 < -(Ing h x y a b+Ing h x y c d) := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*conditionalMutualInfo h x y ∅ /
    (-(Ing h x y a b+Ing h x y c d)))
  have hp := power_lower n
  have hlarge : 2*conditionalMutualInfo h x y ∅ <
      (2 : ℝ)^n * (-(Ing h x y a b+Ing h x y c d)) := by
    have hr := (div_lt_iff₀ hs).mp hn
    nlinarith
  have hi := family_equal_coeff hh n x y a b c d
  rw [hE,mul_zero,add_zero] at hi
  nlinarith

/-- A universal homogeneous logarithmic estimate, including the zero-error
endpoint. The two Ingleton expressions must have the SAME output pair. -/
theorem logarithmic_bound [Fintype ι] {h : Profile ι} (hh : h ∈ AlmostEntropic ι)
    (x y a b c d : Coordinate ι) :
    -(5*(Star h x y a+Star h x y b)*
      Real.log (Real.exp 1+conditionalMutualInfo h x y ∅/(Star h x y a+Star h x y b))) ≤
      Ing h x y a b+Ing h x y c d := by
  let E := Star h x y a+Star h x y b
  let M := conditionalMutualInfo h x y ∅
  let G := Ing h x y a b+Ing h x y c d
  have hE : 0 ≤ E := by
    unfold E Star
    linarith [almostEntropic_conditionalMutualInfo_nonneg hh x a y,
      almostEntropic_conditionalMutualInfo_nonneg hh y a x,
      almostEntropic_conditionalMutualInfo_nonneg hh x b y,
      almostEntropic_conditionalMutualInfo_nonneg hh y b x]
  have hM : 0 ≤ M := almostEntropic_conditionalMutualInfo_nonneg hh x y ∅
  change -(5*E*Real.log (Real.exp 1+M/E)) ≤ G
  by_cases hEz : E=0
  · have hi := sum_nonneg_of_star_zero hh x y a b c d hEz
    simpa only [hEz,mul_zero,zero_mul,neg_zero] using hi
  have hEp : 0 < E := lt_of_le_of_ne hE (Ne.symm hEz)
  let r := M/E
  let L := Real.log (Real.exp 1+r)
  have hr : 0 ≤ r := div_nonneg hM hE
  have hL : 1 ≤ L := by
    have hi := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ Real.exp 1+r by linarith)
    simpa only [Real.log_exp] using hi
  change -(5*E*L) ≤ G
  by_cases hr1 : 1 ≤ r
  · have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by
      have hi := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ)<2 by norm_num)
      norm_num at hi ⊢
      exact hi
    have hlr : 0 ≤ Real.log r := Real.log_nonneg hr1
    let t := Real.log r / Real.log 2
    let n := Nat.ceil t
    have ht : 0 ≤ t := div_nonneg hlr h2.le
    have hnt : t ≤ (n : ℝ) := Nat.le_ceil t
    have htn : (n : ℝ) ≤ t+1 := (Nat.ceil_lt_add_one ht).le
    have hp : 0 < (2 : ℝ)^n := pow_pos (by norm_num) n
    have hpr : r ≤ (2 : ℝ)^n := by
      apply (Real.log_le_log_iff (by linarith : 0<r) hp).mp
      rw [Real.log_pow]
      exact (div_le_iff₀ h2).mp hnt
    have hME : M ≤ (2 : ℝ)^n*E := (div_le_iff₀ hEp).mp hpr
    have hp1 : 1 ≤ (2 : ℝ)^n := by linarith [power_lower n,Nat.cast_nonneg (α := ℝ) n]
    have hi := family_equal_coeff hh n x y a b c d
    change 0 ≤ (2 : ℝ)^n*G+2*M+(((n : ℝ)-1)*(2 : ℝ)^n+1)*E at hi
    have hcoef : (((n : ℝ)-1)*(2 : ℝ)^n+1)*E ≤ (n : ℝ)*(2 : ℝ)^n*E := by
      nlinarith
    have hGN : -((n : ℝ)+2)*E ≤ G := by
      apply (mul_le_mul_iff_of_pos_left hp).mp
      nlinarith only [hi,hcoef,hME]
    have hlog : Real.log r ≤ L := Real.log_le_log (by linarith : 0<r)
      (show r ≤ Real.exp 1+r by linarith [Real.exp_pos 1])
    have htL : t ≤ 2*L := by
      have ht2 : t ≤ 2*Real.log r := (div_le_iff₀ h2).mpr (by nlinarith)
      linarith
    have hnL : (n : ℝ)+2 ≤ 5*L := by linarith
    have hm := mul_le_mul_of_nonneg_right hnL hE
    nlinarith
  · have hsmall : M ≤ E := by
      have hi : r ≤ 1 := (lt_of_not_ge hr1).le
      simpa only [one_mul] using (div_le_iff₀ hEp).mp hi
    have hg := ing_base hh x y a b
    have hhg := ing_base hh x y c d
    change 0 ≤ Ing h x y a b+M at hg
    change 0 ≤ Ing h x y c d+M at hhg
    have hm := mul_le_mul_of_nonneg_left hL hE
    dsimp only [G]
    nlinarith

end DiscreteEntropy.Indexed.SumIngleton
