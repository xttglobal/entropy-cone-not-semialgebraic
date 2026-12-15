/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.InducedMatchingSharpStability

/-! Thin-shell induced-matching families in `ℤ^n`, as literal `InducedMatching.Family` values.

Shell `Sh_j = {a : jT ≤ |a|^2 < (j+1)T}`; colours `U`, pairwise `|u-u'|^2 ≥ T`, with
`2|u|^2 ≤ wT`; class `A_u = {a ∈ Sh_j : 4|<a,u>| ≤ wT}`; edge `(a-u, a+u)` of colour `u`.
Both sides lie in the lattice ball `|x|^2 < (j+1)T + wT`. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.ThinShell
open DiscreteEntropy.InducedMatching

/-- Lattice points of `ℤ^n`. -/
abbrev Pt (n : ℕ) := Fin n → ℤ

/-- Squared Euclidean norm. -/
def nsq {n : ℕ} (x : Pt n) : ℤ := ∑ i, x i ^ 2

/-- Euclidean inner product. -/
def dot {n : ℕ} (x y : Pt n) : ℤ := ∑ i, x i * y i

theorem nsq_nonneg {n : ℕ} (x : Pt n) : 0 ≤ nsq x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

theorem sq_le_nsq {n : ℕ} (x : Pt n) (i : Fin n) : x i ^ 2 ≤ nsq x :=
  Finset.single_le_sum (f := fun i => x i ^ 2) (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i)

theorem nsq_add {n : ℕ} (a u : Pt n) : nsq (a + u) = nsq a + 2 * dot a u + nsq u := by
  simp only [nsq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem nsq_sub {n : ℕ} (a u : Pt n) : nsq (a - u) = nsq a - 2 * dot a u + nsq u := by
  simp only [nsq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem nsq_sub_comm {n : ℕ} (a u : Pt n) : nsq (a - u) = nsq (u - a) := by
  simp only [nsq, Pi.sub_apply]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem nsq_zero (n : ℕ) : nsq (0 : Pt n) = 0 := by simp [nsq]

/-- Lattice points with `|x|^2 < S`. -/
def ball (n S : ℕ) : Finset (Pt n) :=
  (Fintype.piFinset fun _ : Fin n => Finset.Icc (-(S : ℤ)) S).filter (fun x => nsq x < S)

theorem mem_ball {n S : ℕ} (x : Pt n) : x ∈ ball n S ↔ nsq x < S := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), h⟩
    have h1 := sq_le_nsq x i
    have h2 : |x i| ≤ x i ^ 2 := by
      rw [← sq_abs]
      by_cases h0 : x i = 0
      · simp [h0]
      · have := Int.one_le_abs h0; nlinarith
    rw [Finset.mem_Icc]
    constructor <;> [linarith [neg_abs_le (x i)]; linarith [le_abs_self (x i)]]

/-- The shell `jT ≤ |x|^2 < (j+1)T`. -/
def shell (n T j : ℕ) : Finset (Pt n) := (ball n ((j + 1) * T)).filter (fun x => (j * T : ℤ) ≤ nsq x)

theorem mem_shell {n T j : ℕ} (x : Pt n) :
    x ∈ shell n T j ↔ (j * T : ℤ) ≤ nsq x ∧ nsq x < ((j + 1) * T : ℕ) := by
  unfold shell
  rw [Finset.mem_filter, mem_ball]
  tauto

/-! ### The second moment of `<a,u>` over a symmetric set -/

/-- Sign change of coordinate `i`. -/
def flip {n : ℕ} (i : Fin n) (a : Pt n) : Pt n := Function.update a i (-a i)

/-- Exchange of coordinates `i` and `k`. -/
def swapc {n : ℕ} (i k : Fin n) (a : Pt n) : Pt n := fun l => a (Equiv.swap i k l)

theorem flip_flip {n : ℕ} (i : Fin n) (a : Pt n) : flip i (flip i a) = a := by
  funext l
  by_cases h : l = i
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem swapc_swapc {n : ℕ} (i k : Fin n) (a : Pt n) : swapc i k (swapc i k a) = a := by
  funext l; simp [swapc]

theorem nsq_flip {n : ℕ} (i : Fin n) (a : Pt n) : nsq (flip i a) = nsq a := by
  unfold nsq
  refine Finset.sum_congr rfl (fun l _ => ?_)
  by_cases h : l = i
  · subst h; simp [flip]
  · simp [flip, Function.update_of_ne h]

theorem nsq_swapc {n : ℕ} (i k : Fin n) (a : Pt n) : nsq (swapc i k a) = nsq a := by
  unfold nsq swapc
  exact Equiv.sum_comp (Equiv.swap i k) (fun l => a l ^ 2)

theorem sum_invol {n : ℕ} (s : Finset (Pt n)) (φ : Pt n → Pt n) (hφ : ∀ a, φ (φ a) = a)
    (hs : ∀ a ∈ s, φ a ∈ s) (f : Pt n → ℤ) : ∑ a ∈ s, f (φ a) = ∑ a ∈ s, f a :=
  Finset.sum_nbij' φ φ hs hs (fun a _ => hφ a) (fun a _ => hφ a) (fun _ _ => rfl)

/-- For a set invariant under sign changes and coordinate exchanges,
`n Σ <a,u>^2 = |u|^2 Σ |a|^2`. -/
theorem second_moment {n : ℕ} (s : Finset (Pt n))
    (hflip : ∀ i, ∀ a ∈ s, flip i a ∈ s) (hswap : ∀ i k, ∀ a ∈ s, swapc i k a ∈ s)
    (u : Pt n) :
    (n : ℤ) * ∑ a ∈ s, dot a u ^ 2 = nsq u * ∑ a ∈ s, nsq a := by
  -- off-diagonal moments vanish
  have hoff : ∀ i k, i ≠ k → ∑ a ∈ s, a i * a k = 0 := by
    intro i k hik
    have h := sum_invol s (flip i) (flip_flip i) (hflip i) (fun a => a i * a k)
    have hk : ∀ a : Pt n, (flip i a) i * (flip i a) k = -(a i * a k) := by
      intro a
      simp [flip, Function.update_of_ne (Ne.symm hik)]
    simp only [hk, Finset.sum_neg_distrib] at h
    linarith
  -- diagonal moments are equal
  set M : Fin n → ℤ := fun i => ∑ a ∈ s, a i ^ 2 with hM
  have hdiag : ∀ i k, M i = M k := by
    intro i k
    have h := sum_invol s (swapc i k) (swapc_swapc i k) (hswap i k) (fun a => a k ^ 2)
    simp only [swapc, Equiv.swap_apply_right] at h
    simpa [hM] using h
  have hexp : ∀ a : Pt n, dot a u ^ 2 = ∑ i, ∑ k, (u i * u k) * (a i * a k) := by
    intro a
    simp only [dot, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))
  have hsum : ∑ a ∈ s, dot a u ^ 2 = ∑ i, u i ^ 2 * M i := by
    simp only [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · rw [← Finset.mul_sum]; simp [hM, sq]
    · intro k _ hki
      rw [← Finset.mul_sum, hoff i k (Ne.symm hki), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hnsq : ∑ a ∈ s, nsq a = ∑ i, M i := by
    simp only [nsq, hM]; exact Finset.sum_comm
  rw [hsum, hnsq, nsq, Finset.sum_mul, Finset.mul_sum]
  have : ∀ i, (n : ℤ) * (u i ^ 2 * M i) = ∑ k : Fin n, u i ^ 2 * M k := by
    intro i
    rw [Finset.sum_congr rfl (fun k _ => by rw [← hdiag i k])]
    simp
  rw [Finset.sum_congr rfl (fun i _ => this i)]
  exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])

theorem shell_flip {n T j : ℕ} (i : Fin n) (a : Pt n) (ha : a ∈ shell n T j) :
    flip i a ∈ shell n T j := by
  rw [mem_shell] at ha ⊢; rwa [nsq_flip]

theorem shell_swapc {n T j : ℕ} (i k : Fin n) (a : Pt n) (ha : a ∈ shell n T j) :
    swapc i k a ∈ shell n T j := by
  rw [mem_shell] at ha ⊢; rwa [nsq_swapc]

/-! ### The classes `A_u` and their size -/

/-- The class of colour `u`. -/
def cls (n T w j : ℕ) (u : Pt n) : Finset (Pt n) :=
  (shell n T j).filter (fun a => 4 * |dot a u| ≤ (w * T : ℤ))

/-- Chebyshev: `|A_u| w n ≥ (w n - 8(j+1)) |Sh_j|` whenever `2|u|^2 ≤ wT`. -/
theorem cls_card {n T w j : ℕ} (hT : 0 < T) (hw : 0 < w) (u : Pt n)
    (hu : 2 * nsq u ≤ (w * T : ℤ)) :
    ((w * n : ℕ) - 8 * (j + 1) : ℤ) * (shell n T j).card ≤
      ((cls n T w j u).card : ℤ) * (w * n : ℕ) := by
  set s := shell n T j
  set bad := s.filter (fun a => ¬ (4 * |dot a u| ≤ (w * T : ℤ)))
  have hsplit : (s.card : ℤ) = (cls n T w j u).card + bad.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := s) (fun a => 4 * |dot a u| ≤ (w * T : ℤ))
    unfold cls; exact_mod_cast this.symm
  -- the second moment
  have hmom := second_moment s (fun i a ha => shell_flip i a ha)
    (fun i k a ha => shell_swapc i k a ha) u
  have hnsq_le : ∑ a ∈ s, nsq a ≤ s.card * (((j + 1) * T : ℕ) : ℤ) := by
    have : ∀ a ∈ s, nsq a ≤ (((j + 1) * T : ℕ) : ℤ) := fun a ha =>
      ((mem_shell a).mp ha).2.le
    calc ∑ a ∈ s, nsq a ≤ ∑ _a ∈ s, (((j + 1) * T : ℕ) : ℤ) := Finset.sum_le_sum this
      _ = s.card * (((j + 1) * T : ℕ) : ℤ) := by simp
  have hbad : (bad.card : ℤ) * ((w * T : ℤ) ^ 2) ≤ 16 * ∑ a ∈ s, dot a u ^ 2 := by
    have h1 : ∀ a ∈ bad, (w * T : ℤ) ^ 2 ≤ 16 * dot a u ^ 2 := by
      intro a ha
      have h := (Finset.mem_filter.mp ha).2
      push Not at h
      have h0 : (0 : ℤ) ≤ w * T := by positivity
      have h2 : (w * T : ℤ) ^ 2 ≤ (4 * |dot a u|) ^ 2 := by nlinarith
      calc (w * T : ℤ) ^ 2 ≤ (4 * |dot a u|) ^ 2 := h2
        _ = 16 * dot a u ^ 2 := by rw [mul_pow, sq_abs]; ring
    have h3 : ∑ a ∈ bad, dot a u ^ 2 ≤ ∑ a ∈ s, dot a u ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => sq_nonneg _)
    calc (bad.card : ℤ) * ((w * T : ℤ) ^ 2) = ∑ _a ∈ bad, (w * T : ℤ) ^ 2 := by simp
      _ ≤ ∑ a ∈ bad, 16 * dot a u ^ 2 := Finset.sum_le_sum h1
      _ = 16 * ∑ a ∈ bad, dot a u ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 16 * ∑ a ∈ s, dot a u ^ 2 := by linarith
  have hu0 := nsq_nonneg u
  have hS0 : (0 : ℤ) ≤ ∑ a ∈ s, nsq a := Finset.sum_nonneg (fun a _ => nsq_nonneg a)
  -- bad·w²T²·n ≤ 16 |u|² Σ|a|² ≤ 8 wT · |s| (j+1) T
  have hkey : (bad.card : ℤ) * (w * n) * (w * T * T) ≤ 8 * (j + 1) * s.card * (w * T * T) := by
    have e1 : (bad.card : ℤ) * (w * n) * (w * T * T) = (n : ℤ) * ((bad.card : ℤ) * ((w * T : ℤ) ^ 2)) := by
      ring
    have e2 : (n : ℤ) * (16 * ∑ a ∈ s, dot a u ^ 2) = 16 * (nsq u * ∑ a ∈ s, nsq a) := by
      rw [← hmom]; ring
    have h4 : (n : ℤ) * ((bad.card : ℤ) * ((w * T : ℤ) ^ 2)) ≤ (n : ℤ) * (16 * ∑ a ∈ s, dot a u ^ 2) :=
      mul_le_mul_of_nonneg_left hbad (by positivity)
    have h5 : 16 * (nsq u * ∑ a ∈ s, nsq a) ≤ 8 * (w * T) * (s.card * (((j + 1) * T : ℕ) : ℤ)) := by
      have := mul_le_mul hu (hnsq_le) hS0 (by positivity)
      nlinarith
    rw [e1]
    calc (n : ℤ) * ((bad.card : ℤ) * ((w * T : ℤ) ^ 2)) ≤ (n : ℤ) * (16 * ∑ a ∈ s, dot a u ^ 2) := h4
      _ = 16 * (nsq u * ∑ a ∈ s, nsq a) := e2
      _ ≤ 8 * (w * T) * (s.card * (((j + 1) * T : ℕ) : ℤ)) := h5
      _ = 8 * (j + 1) * s.card * (w * T * T) := by push_cast; ring
  have hpos : (0 : ℤ) < w * T * T := by positivity
  have hkey' : (bad.card : ℤ) * (w * n) ≤ 8 * (j + 1) * s.card := le_of_mul_le_mul_right hkey hpos
  push_cast
  have h6 : ((w : ℤ) * n - 8 * (j + 1)) * (s.card : ℤ) =
      ((cls n T w j u).card : ℤ) * (w * n) + ((bad.card : ℤ) * (w * n) - 8 * (j + 1) * s.card) := by
    rw [hsplit]; ring
  linarith

/-! ### Colours: a maximal separated set -/

/-- Pairwise squared distances at least `T`. -/
def Separated {n : ℕ} (U : Finset (Pt n)) (T : ℤ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, u ≠ v → T ≤ nsq (u - v)

theorem exists_maximal_separated {n : ℕ} (D : Finset (Pt n)) (T : ℤ) (hT : 0 < T) :
    ∃ U ⊆ D, Separated U T ∧ ∀ v ∈ D, ∃ u ∈ U, nsq (v - u) < T := by
  set F := D.powerset.filter (fun U => Separated U T)
  have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset D,
    fun u hu => absurd hu (Finset.notMem_empty u)⟩⟩
  obtain ⟨U, hUF, hmax⟩ := Finset.exists_max_image F Finset.card hne
  obtain ⟨hUD, hUsep⟩ := Finset.mem_filter.mp hUF
  have hUD' := Finset.mem_powerset.mp hUD
  refine ⟨U, hUD', hUsep, ?_⟩
  intro v hv
  by_cases hvU : v ∈ U
  · exact ⟨v, hvU, by rw [sub_self, nsq_zero]; exact hT⟩
  · by_contra hcon
    push Not at hcon
    have hsep : Separated (insert v U) T := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · exact hcon b hb'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rw [nsq_sub_comm]; exact hcon a ha'
        · exact hUsep a ha' b hb' hab
    have hmem : insert v U ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv hUD'), hsep⟩
    have := hmax _ hmem
    rw [Finset.card_insert_of_notMem hvU] at this
    omega

/-- Covering: `|D| ≤ |U| · #{|x|^2 < T}`. -/
theorem card_le_cover {n : ℕ} (D U : Finset (Pt n)) (T : ℕ)
    (hcov : ∀ v ∈ D, ∃ u ∈ U, nsq (v - u) < T) :
    D.card ≤ U.card * (ball n T).card := by
  have hsub : D ⊆ U.biUnion (fun u => (ball n T).image (fun x => x + u)) := by
    intro v hv
    obtain ⟨u, hu, hd⟩ := hcov v hv
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr
      ⟨v - u, (mem_ball _).mpr hd, by abel⟩⟩
  calc D.card ≤ (U.biUnion (fun u => (ball n T).image (fun x => x + u))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ U, ((ball n T).image (fun x => x + u)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, (ball n T).card := Finset.sum_le_sum (fun u _ => Finset.card_image_le)
    _ = U.card * (ball n T).card := by simp

/-! ### The family -/

/-- Edges `(u, a)` with `a ∈ A_u`. -/
def edges (n T w j : ℕ) (U : Finset (Pt n)) : Finset (Pt n × Pt n) :=
  (U ×ˢ shell n T j).filter (fun p => 4 * |dot p.2 p.1| ≤ (w * T : ℤ))

theorem mem_edges {n T w j : ℕ} {U : Finset (Pt n)} (p : Pt n × Pt n) :
    p ∈ edges n T w j U ↔ p.1 ∈ U ∧ p.2 ∈ cls n T w j p.1 := by
  unfold edges cls
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto

theorem card_edges (n T w j : ℕ) (U : Finset (Pt n)) :
    (edges n T w j U).card = ∑ u ∈ U, (cls n T w j u).card := by
  have he : edges n T w j U = U.biUnion (fun u => (cls n T w j u).image (fun a => (u, a))) := by
    ext p
    rw [mem_edges, Finset.mem_biUnion]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨p.1, h1, Finset.mem_image.mpr ⟨p.2, h2, rfl⟩⟩
    · rintro ⟨u, hu, hp⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hu, ha⟩
  rw [he, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
  · intro u _ v _ huv
    refine Finset.disjoint_left.mpr (fun p hp1 hp2 => ?_)
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hp2
    exact huv (Prod.mk.inj hb).1.symm

/-- The radius of the side ball: `|x|^2 < (j+1)T + wT`. -/
def sideR (T w j : ℕ) : ℕ := (j + 1) * T + w * T

theorem endpoint_mem {n T w j : ℕ} {u a : Pt n} (hu : 2 * nsq u ≤ (w * T : ℤ))
    (ha : a ∈ cls n T w j u) :
    a - u ∈ ball n (sideR T w j) ∧ a + u ∈ ball n (sideR T w j) := by
  obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
  have ha3 := ((mem_shell a).mp ha1).2
  have habs := abs_le.mp (show |dot a u| ≤ |dot a u| from le_rfl)
  have hd1 : 2 * dot a u ≤ 2 * |dot a u| := by linarith [le_abs_self (dot a u)]
  have hd2 : -(2 * |dot a u|) ≤ 2 * dot a u := by linarith [neg_abs_le (dot a u)]
  constructor
  · rw [mem_ball, nsq_sub]; unfold sideR; push_cast at ha3 ⊢; nlinarith
  · rw [mem_ball, nsq_add]; unfold sideR; push_cast at ha3 ⊢; nlinarith

/-- The thin-shell family on the side ball. -/
def family (n T w j : ℕ) (U : Finset (Pt n)) (hU : ∀ u ∈ U, 2 * nsq u ≤ (w * T : ℤ))
    (hsep : Separated U T) :
    Family {p // p ∈ edges n T w j U} {x // x ∈ ball n (sideR T w j)}
      {x // x ∈ ball n (sideR T w j)} {u // u ∈ U} where
  x e := ⟨e.1.2 - e.1.1, (endpoint_mem (hU _ ((mem_edges _).mp e.2).1) ((mem_edges _).mp e.2).2).1⟩
  y e := ⟨e.1.2 + e.1.1, (endpoint_mem (hU _ ((mem_edges _).mp e.2).1) ((mem_edges _).mp e.2).2).2⟩
  z e := ⟨e.1.1, ((mem_edges _).mp e.2).1⟩
  xy_injective := by
    rintro ⟨⟨u, a⟩, he⟩ ⟨⟨u', a'⟩, he'⟩ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hu : u = u' := by
      funext i; have := congrFun h1 i; have := congrFun h2 i; simp at *; omega
    have ha : a = a' := by
      funext i; have := congrFun h1 i; have := congrFun h2 i; simp at *; omega
    subst hu; subst ha; rfl
  xz_injective := by
    rintro ⟨⟨u, a⟩, he⟩ ⟨⟨u', a'⟩, he'⟩ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    have ha : a = a' := by funext i; have := congrFun h1 i; simp at *; omega
    subst ha; rfl
  yz_injective := by
    rintro ⟨⟨u, a⟩, he⟩ ⟨⟨u', a'⟩, he'⟩ h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    have ha : a = a' := by funext i; have := congrFun h1 i; simp at *; omega
    subst ha; rfl
  induced := by
    rintro ⟨⟨u, a⟩, he⟩ ⟨⟨c, b⟩, hf⟩ ⟨⟨c', b'⟩, hg⟩ hx hy hz
    simp only [Subtype.mk.injEq] at hx hy hz ⊢
    subst hz
    by_contra hne
    have hsepu := hsep u ((mem_edges _).mp he).1 c ((mem_edges _).mp hf).1 hne
    have ha := (mem_shell a).mp (Finset.mem_filter.mp ((mem_edges _).mp he).2).1
    have hb := (mem_shell b).mp (Finset.mem_filter.mp ((mem_edges _).mp hf).2).1
    have hb' := (mem_shell b').mp (Finset.mem_filter.mp ((mem_edges _).mp hg).2).1
    set t : Pt n := c - u
    have hbt : b = a + t := by funext i; have := congrFun hx i; simp [t] at *; omega
    have hbt' : b' = a - t := by funext i; have := congrFun hy i; simp [t] at *; omega
    have hpar : nsq b + nsq b' = 2 * nsq a + 2 * nsq t := by
      rw [hbt, hbt', nsq_add a t, nsq_sub a t]; ring
    have ht : nsq (u - c) = nsq t := by rw [nsq_sub_comm]
    push_cast at ha hb hb'
    rw [ht] at hsepu
    nlinarith

end DiscreteEntropy.ThinShell
