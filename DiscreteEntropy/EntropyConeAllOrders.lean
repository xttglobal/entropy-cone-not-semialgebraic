/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.PaperGeometry
import DiscreteEntropy.IndexedCone
import Mathlib.Data.Fintype.Powerset

/-! The actual closed entropy cone in exactly `2^n-1` coordinates. Restricting
to four variables is onto: additional variables can repeat the first variable. All alphabets and real probability weights remain unrestricted. -/
noncomputable section
open scoped Classical
open Set
namespace DiscreteEntropy.AllOrders
open Indexed PaperGeometry

abbrev NonemptySubset (n : ℕ) := {s : Finset (Fin n) // s.Nonempty}

theorem card_nonemptySubset (n : ℕ) : Fintype.card (NonemptySubset n) = 2^n-1 := by
  unfold NonemptySubset
  rw [Fintype.card_of_subtype (Finset.univ.erase ∅)
    (by simp [Finset.nonempty_iff_ne_empty])]
  simp [Finset.card_erase_of_mem, Fintype.card_finset]

def subsetEquiv (n : ℕ) : NonemptySubset n ≃ Fin (2^n-1) :=
  Fintype.equivFinOfCardEq (card_nonemptySubset n)

def encode (n : ℕ) (h : Indexed.Profile (Fin n)) : Fin (2^n-1) → ℝ :=
  fun i => h ((subsetEquiv n).symm i).val

def decode (n : ℕ) (h : Fin (2^n-1) → ℝ) : Indexed.Profile (Fin n) :=
  fun s => if hs : s.Nonempty then h (subsetEquiv n ⟨s, hs⟩) else 0

/-- Closure of actual finite-law profiles, with the empty coordinate omitted. -/
def Cone (n : ℕ) : Set (Fin (2^n-1) → ℝ) :=
  closure (encode n '' Indexed.Entropic (Fin n))

theorem continuous_encode (n : ℕ) : Continuous (encode n) := by
  exact continuous_pi fun _ => continuous_apply _

theorem continuous_decode (n : ℕ) : Continuous (decode n) := by
  apply continuous_pi
  intro s
  by_cases hs : s.Nonempty <;> simp only [decode, hs, ↓reduceDIte]
  · exact continuous_apply _
  · exact continuous_const

@[simp] theorem encode_decode (n : ℕ) (h : Fin (2^n-1) → ℝ) :
    encode n (decode n h) = h := by
  ext i
  simp [encode, decode, ((subsetEquiv n).symm i).property]

theorem decode_encode {n : ℕ} {h : Indexed.Profile (Fin n)} (he : h ∅ = 0) :
    decode n (encode n h) = h := by
  ext s
  by_cases hs : s.Nonempty
  · simp [decode, encode, hs]
  · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    simp [decode, he]

theorem encode_mem {n : ℕ} {h : Indexed.Profile (Fin n)}
    (hh : h ∈ Indexed.AlmostEntropic (Fin n)) : encode n h ∈ Cone n :=
  image_closure_subset_closure_image (continuous_encode n) ⟨h, hh, rfl⟩

theorem decode_mem {n : ℕ} {h : Fin (2^n-1) → ℝ} (hh : h ∈ Cone n) :
    decode n h ∈ Indexed.AlmostEntropic (Fin n) := by
  apply (closure_minimal (s := encode n '' Indexed.Entropic (Fin n))
    (t := decode n ⁻¹' Indexed.AlmostEntropic (Fin n)) ?_
    (Indexed.isClosed_almostEntropic.preimage (continuous_decode n))) hh
  rintro _ ⟨x, hx, rfl⟩
  have ha := Indexed.entropic_subset_almostEntropic hx
  change decode n (encode n x) ∈ Indexed.AlmostEntropic (Fin n)
  rw [decode_encode (Indexed.almostEntropic_empty ha)]
  exact ha

theorem mem_iff {n : ℕ} (h : Fin (2^n-1) → ℝ) :
    h ∈ Cone n ↔ decode n h ∈ Indexed.AlmostEntropic (Fin n) := by
  constructor
  · exact decode_mem
  · intro hh
    simpa using encode_mem hh

theorem cone_four_eq : Cone 4 = AlmostEntropicCone := rfl

def restriction {n : ℕ} (hn : 4 ≤ n) :
    (Fin (2^n-1) → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) where
  toFun h := encode 4 (Indexed.project (Fin.castLE hn) (decode n h))
  map_add' x y := by
    ext i
    simp [encode, Indexed.project, decode]
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    simp [encode, Indexed.project, decode]

theorem restriction_image {n : ℕ} (hn : 4 ≤ n) :
    restriction hn '' Cone n = AlmostEntropicCone := by
  rw [← cone_four_eq]
  apply Subset.antisymm
  · rintro _ ⟨h, hh, rfl⟩
    exact encode_mem (Indexed.almostEntropic_project _ (decode_mem hh))
  · intro h hh
    let f : Fin n → Fin 4 := fun i => if hi : i.val < 4 then ⟨i.val, hi⟩ else 0
    have hf (i : Fin 4) : f (Fin.castLE hn i) = i := by
      simp [f, i.isLt]
    let g := Indexed.project f (decode 4 h)
    have hg : g ∈ Indexed.AlmostEntropic (Fin n) :=
      Indexed.almostEntropic_project f (decode_mem hh)
    refine ⟨encode n g, encode_mem hg, ?_⟩
    change encode 4 (Indexed.project (Fin.castLE hn) (decode n (encode n g))) = h
    rw [decode_encode (Indexed.almostEntropic_empty hg)]
    have he : Indexed.project (Fin.castLE hn) g = decode 4 h := by
      ext s
      simp [g, Indexed.project, Finset.image_image, Function.comp_def, hf]
    rw [he, encode_decode]

/-- Literal all-orders nonsemialgebraicity, over arbitrary real coefficients. -/
theorem not_semialgebraic {n : ℕ} (hn : 4 ≤ n) :
    ¬ Entropy.IsSemialgebraic (Cone n) := by
  intro hs
  apply almostEntropicCone_not_semialgebraic
  rw [← restriction_image hn]
  exact semialgebraic_linear_image hs (restriction hn)

/-- A finite intersection of closed affine halfspaces. -/
def IsPolyhedral {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ m : ℕ, ∃ L : Fin m → ((Fin n → ℝ) →ₗ[ℝ] ℝ), ∃ b : Fin m → ℝ,
    S = {x | ∀ i, b i ≤ L i x}

theorem IsPolyhedral.semialgebraic {n : ℕ} {S : Set (Fin n → ℝ)}
    (hs : IsPolyhedral S) : Entropy.IsSemialgebraic S := by
  obtain ⟨m, L, b, rfl⟩ := hs
  have h := Entropy.IsSemialgebraic.iInter
    (fun i : Fin m => {x | b i ≤ L i x}) (fun i => by
      convert Entropy.isSemialgebraic_nonnegative
        (linearPolynomial (L i) - MvPolynomial.C (b i)) using 1
      ext x
      simp [eval_linearPolynomial])
  convert h using 1
  ext x
  simp

theorem not_polyhedral {n : ℕ} (hn : 4 ≤ n) : ¬ IsPolyhedral (Cone n) :=
  fun hs => not_semialgebraic hn hs.semialgebraic

end DiscreteEntropy.AllOrders
