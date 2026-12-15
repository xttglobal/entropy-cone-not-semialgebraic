/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.IndexedConditioning

/-! Conditioning identities for the Ingleton deficit on actual indexed
almost-entropic profiles. These are Shannon/entropy-algebra consequences;
no non-Shannon inequality or auxiliary-existence hypothesis is introduced. -/
noncomputable section
open scoped Classical
namespace DiscreteEntropy.Indexed
variable {ι : Type*}

theorem conditionalMutualInfo_le_conditionalEntropy {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (s t u : Coordinate ι) :
    conditionalMutualInfo x s t u ≤ x (s ∪ u) - x u := by
  have hm : x (t ∪ u) ≤ x (s ∪ t ∪ u) :=
    almostEntropic_mono hx (by intro i hi; simp only [Finset.mem_union] at *; tauto)
  unfold conditionalMutualInfo
  linarith

theorem conditionalEntropy_conditioning_union_le {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (s t u : Coordinate ι) :
    x (s ∪ (t ∪ u)) - x (t ∪ u) ≤ x (s ∪ u) - x u := by
  have hm := almostEntropic_conditionalMutualInfo_nonneg hx s t u
  unfold conditionalMutualInfo at hm
  simpa only [Finset.union_assoc] using (show
    x (s ∪ t ∪ u) - x (t ∪ u) ≤ x (s ∪ u) - x u by linarith)

theorem conditionalMutualInfo_eq_zero_of_functional {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) {s u : Coordinate ι}
    (hs : x (s ∪ u) - x u = 0) (t : Coordinate ι) :
    conditionalMutualInfo x s t u = 0 := by
  have hlo := almostEntropic_conditionalMutualInfo_nonneg hx s t u
  have hhi := conditionalMutualInfo_le_conditionalEntropy hx s t u
  linarith

def ingletonDeficit (x : Profile ι) (a b c d : Coordinate ι) : ℝ :=
  conditionalMutualInfo x c d ∅ - conditionalMutualInfo x c d a -
    conditionalMutualInfo x c d b - conditionalMutualInfo x a b ∅

theorem conditionalMutualInfo_comm (x : Profile ι) (s t u : Coordinate ι) :
    conditionalMutualInfo x s t u = conditionalMutualInfo x t s u := by
  simp only [conditionalMutualInfo, Finset.union_left_comm, Finset.union_comm]
  ring

theorem ingletonDeficit_eq_conditional_information (x : Profile ι)
    (hx0 : x ∅ = 0) (a b c d : Coordinate ι) :
    ingletonDeficit x a b c d = conditionalMutualInfo x a b (c ∪ d) -
      conditionalMutualInfo x a b c - conditionalMutualInfo x a b d -
      conditionalMutualInfo x c d (a ∪ b) := by
  simp only [ingletonDeficit, conditionalMutualInfo, Finset.union_empty,
    hx0, Finset.union_left_comm, Finset.union_comm]
  ring

theorem ingletonDeficit_le_conditionalEntropy {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d : Coordinate ι) :
    ingletonDeficit x a b c d ≤ x (b ∪ (c ∪ d)) - x (c ∪ d) := by
  rw [ingletonDeficit_eq_conditional_information x (almostEntropic_empty hx)]
  have h1 := conditionalMutualInfo_le_conditionalEntropy hx b a (c ∪ d)
  rw [conditionalMutualInfo_comm x b a] at h1
  have h2 := almostEntropic_conditionalMutualInfo_nonneg hx a b c
  have h3 := almostEntropic_conditionalMutualInfo_nonneg hx a b d
  have h4 := almostEntropic_conditionalMutualInfo_nonneg hx c d (a ∪ b)
  linarith

/-- Supplying a decoder q bounds H(B|C) by its leakage to C and its
remaining uncertainty about B. There is no functional-dependence premise. -/
theorem conditionalEntropy_le_decoder_error {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (b c q : Coordinate ι) :
    x (b ∪ c) - x c ≤ (x (q ∪ c) - x c) + (x (b ∪ q) - x q) := by
  have hm : x (b ∪ c) ≤ x (b ∪ q ∪ c) :=
    almostEntropic_mono hx (by intro i hi; simp only [Finset.mem_union] at *; tauto)
  have hc := conditionalEntropy_conditioning_union_le hx b c q
  simp only [Finset.union_left_comm, Finset.union_comm] at *
  linarith

/-- A direct decoder bound on the Ingleton deficit uses only Shannon
inequalities, for any genuine extension. Non-Shannon inequalities are
needed for the sharper square-root residual bound, not for this bound. -/
theorem ingletonDeficit_le_decoder_error {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d q : Coordinate ι) :
    ingletonDeficit x a b c d ≤
      (x (q ∪ c) - x c) + (x (b ∪ q) - x q) := by
  have h1 := ingletonDeficit_le_conditionalEntropy hx a b c d
  have h2 := conditionalEntropy_conditioning_union_le hx b d c
  rw [Finset.union_comm d c] at h2
  exact (h1.trans h2).trans (conditionalEntropy_le_decoder_error hx b c q)

theorem twoCI_deficit_le_decoder_error {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d q : Coordinate ι)
    (ha : conditionalMutualInfo x c d a = 0)
    (hb : conditionalMutualInfo x c d b = 0) :
    conditionalMutualInfo x c d ∅ - conditionalMutualInfo x a b ∅ ≤
      (x (q ∪ c) - x c) + (x (b ∪ q) - x q) := by
  simpa only [ingletonDeficit, ha, hb, sub_zero] using
    ingletonDeficit_le_decoder_error hx a b c d q

/-- Keeping C,D as decoder side information gives a smaller residual.
No functional relation between the auxiliary and the original tuple is
needed for this actual-cone inequality. -/
theorem ingletonDeficit_le_conditional_decoder_error {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d q : Coordinate ι) :
    ingletonDeficit x a b c d ≤ (x (q ∪ c) - x c) +
      (x (b ∪ q ∪ (c ∪ d)) - x (q ∪ (c ∪ d))) := by
  have h1 := ingletonDeficit_le_conditionalEntropy hx a b c d
  have hm : x (b ∪ (c ∪ d)) ≤ x (b ∪ q ∪ (c ∪ d)) :=
    almostEntropic_mono hx (by intro i hi; simp only [Finset.mem_union] at *; tauto)
  have hc := conditionalEntropy_conditioning_union_le hx q d c
  rw [Finset.union_comm d c] at hc
  linarith

/-- An unconditional entropy-coordinate identity, including all correction
terms when the conditioning variable is not a function of b. -/
theorem conditioned_ingletonDeficit_identity (x : Profile ι)
    (hx0 : x ∅ = 0) (a b c d v : Coordinate ι) :
    ingletonDeficit (conditioned x v) a b c d - ingletonDeficit x a b c d =
      conditionalMutualInfo x v a c + conditionalMutualInfo x v a d -
      conditionalMutualInfo x v a (c ∪ d) +
      conditionalMutualInfo x v c b + conditionalMutualInfo x v d b -
      conditionalMutualInfo x v (c ∪ d) b - conditionalMutualInfo x v a b := by
  simp only [ingletonDeficit, conditionalMutualInfo, conditioned,
    Finset.union_empty, hx0, Finset.union_left_comm, Finset.union_comm]
  ring

/-- The conditioning identity used by the one-statistic reduction needs
only functional dependence on b, not the original recovery or CI rows. -/
theorem conditioned_ingletonDeficit_of_functional {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d v : Coordinate ι)
    (hv : x (v ∪ b) - x b = 0) :
    ingletonDeficit (conditioned x v) a b c d - ingletonDeficit x a b c d =
      conditionalMutualInfo x v a c + conditionalMutualInfo x v a d -
      conditionalMutualInfo x v a (c ∪ d) := by
  rw [conditioned_ingletonDeficit_identity x (almostEntropic_empty hx)]
  simp only [conditionalMutualInfo_eq_zero_of_functional hx hv, add_zero, sub_zero]

/-- A genuine almost-entropic conditioning step loses at most H(V|C)
in the Ingleton deficit. The conditioned profile is itself almost entropic
by almostEntropic_conditioned; no finite exact-face density is needed. -/
theorem ingletonDeficit_le_conditioned_add_error {x : Profile ι}
    (hx : x ∈ AlmostEntropic ι) (a b c d v : Coordinate ι)
    (hv : x (v ∪ b) - x b = 0) :
    ingletonDeficit x a b c d ≤
      ingletonDeficit (conditioned x v) a b c d + (x (v ∪ c) - x c) := by
  have hid := conditioned_ingletonDeficit_of_functional hx a b c d v hv
  have h1 := almostEntropic_conditionalMutualInfo_nonneg hx v a c
  have h2 := almostEntropic_conditionalMutualInfo_nonneg hx v a d
  have h3 := conditionalMutualInfo_le_conditionalEntropy hx v a (c ∪ d)
  have h4 := conditionalEntropy_conditioning_union_le hx v d c
  rw [Finset.union_comm d c] at h4
  linarith

end DiscreteEntropy.Indexed
