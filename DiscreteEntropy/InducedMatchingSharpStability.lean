/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.InducedMatchingPalette
import DiscreteEntropy.StabilityDyadicUpper

/-! Conditional sharp stability. IF simple bipartite graphs whose colour classes are
induced matchings of linear average size, with polynomially many colours, exist at every
large scale, THEN the literal finite-law stability modulus has the exact order
epsilon*log(1/epsilon). The premise `Supplier` is NOT proved here. It is an explicit
hypothesis; whether it holds is a well-known open extremal problem (Ruzsa--Szemeredi
graphs with linear-size induced matchings and N^(1/2+delta) of them). The contrapositive
is also recorded: any o(epsilon*log(1/epsilon)) upper would refute every such supplier. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.InducedMatching
open Foundations.Entropy Foundations.Entropy.FiniteLaw RSPalette RSUniform GMMCone Stability

/-- One induced-matching colouring at scale `N`: at most `N` vertices on each side,
average colour class size at least `α N`, and at least `N^(1/2+δ)` colours. -/
structure Witness (N : ℕ) (α δ : ℝ) where
  E : Type
  L : Type
  R : Type
  C : Type
  [fE : Fintype E]
  [fL : Fintype L]
  [fR : Fintype R]
  [fC : Fintype C]
  F : Family E L R C
  card_L : Fintype.card L ≤ N
  card_R : Fintype.card R ≤ N
  average : α*(N : ℝ)*(Fintype.card C : ℝ) ≤ (Fintype.card E : ℝ)
  colors : (N : ℝ)^((1 : ℝ)/2+δ) ≤ (Fintype.card C : ℝ)

attribute [instance] Witness.fE Witness.fL Witness.fR Witness.fC

/-- The unproved extremal premise: a witness at EVERY scale `N ≥ N₀`. -/
def Supplier (α δ : ℝ) (N₀ : ℕ) : Prop := ∀ N : ℕ, N₀ ≤ N → Nonempty (Witness N α δ)

/-- At scale `N`, one actual finite law with bounded errors, deficit at least
`2δ log N - 3 log(1/α)`, and principal information at most `N log 2/α`. -/
theorem witness_law {N : ℕ} {α δ : ℝ} (hα : 0<α) (hN : 1≤N) (W : Witness N α δ) :
    ∃ (β : Fin 4 → Type) (p : FiniteLaw ((i : Fin 4) → β i)),
      let h := encode15 (entropyProfile p)
      (∀ i, errorAt i h ≤ Real.log α⁻¹) ∧
      2*δ*Real.log (N : ℝ)-3*Real.log α⁻¹ ≤ deficit h ∧
      principal h ≤ (N : ℝ)*Real.log 2/α := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hC : (0 : ℝ) < Fintype.card W.C :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) W.colors
  have hE : (0 : ℝ) < Fintype.card W.E :=
    lt_of_lt_of_le (by positivity) W.average
  haveI : Nonempty W.E := Fintype.card_pos_iff.mp (by exact_mod_cast hE)
  haveI : Nonempty W.L := ⟨W.F.x (Classical.arbitrary W.E)⟩
  haveI : Nonempty W.R := ⟨W.F.y (Classical.arbitrary W.E)⟩
  have hL0 : (0 : ℝ) < Fintype.card W.L := by exact_mod_cast Fintype.card_pos
  have hR0 : (0 : ℝ) < Fintype.card W.R := by exact_mod_cast Fintype.card_pos
  have hL : (Fintype.card W.L : ℝ) ≤ N := by exact_mod_cast W.card_L
  have hR : (Fintype.card W.R : ℝ) ≤ N := by exact_mod_cast W.card_R
  have hEle : (Fintype.card W.E : ℝ) ≤ (N : ℝ)*N := by
    have hh : (Fintype.card W.E : ℝ) ≤ (Fintype.card W.L : ℝ)*Fintype.card W.R := by
      exact_mod_cast card_edges_le W.F
    calc (Fintype.card W.E : ℝ) ≤ (Fintype.card W.L : ℝ)*Fintype.card W.R := hh
      _ ≤ (N : ℝ)*N := mul_le_mul hL hR hR0.le hN0.le
  have hlogE_lo : Real.log α+Real.log (N : ℝ)+Real.log (Fintype.card W.C : ℝ) ≤
      Real.log (Fintype.card W.E : ℝ) := by
    have hh := Real.log_le_log (by positivity) W.average
    rwa [Real.log_mul (by positivity) hC.ne',Real.log_mul hα.ne' hN0.ne'] at hh
  have hlogC : ((1 : ℝ)/2+δ)*Real.log (N : ℝ) ≤ Real.log (Fintype.card W.C : ℝ) := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) W.colors
    rwa [Real.log_rpow hN0] at hh
  have hlogL := Real.log_le_log hL0 hL
  have hlogR := Real.log_le_log hR0 hR
  have hinv : Real.log α⁻¹ = -Real.log α := Real.log_inv α
  refine ⟨Alphabet W.L W.R W.C,RSPalette.law (incidence W.F) (flat W.E),?_,?_,?_⟩
  · intro i
    have hh := error_le W.F i
    have hmax : max (Real.log (Fintype.card W.L : ℝ)) (Real.log (Fintype.card W.R : ℝ)) ≤
        Real.log (N : ℝ) := max_le hlogL hlogR
    linarith
  · have hh := deficit_ge W.F
    linarith
  · have hh := principal_le W.F
    have hC_le : (Fintype.card W.C : ℝ) ≤ (N : ℝ)/α := by
      rw [le_div_iff₀ hα]
      have h1 : (N : ℝ)*((Fintype.card W.C : ℝ)*α) ≤ (N : ℝ)*N := by
        calc (N : ℝ)*((Fintype.card W.C : ℝ)*α) = α*(N : ℝ)*(Fintype.card W.C : ℝ) := by ring
          _ ≤ (Fintype.card W.E : ℝ) := W.average
          _ ≤ (N : ℝ)*N := hEle
      exact le_of_mul_le_mul_left h1 hN0
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc principal (encode15 (entropyProfile (RSPalette.law (incidence W.F) (flat W.E))))
        ≤ (Fintype.card W.C : ℝ)*Real.log 2 := hh
      _ ≤ ((N : ℝ)/α)*Real.log 2 := mul_le_mul_of_nonneg_right hC_le hlog2
      _ = (N : ℝ)*Real.log 2/α := by ring

/-- Under the supplier premise, every sufficiently small error has an actual finite law
whose normalized deficit is at least a fixed multiple of epsilon*log(1/epsilon). -/
theorem every_small_error_lower_of_supplier {α δ : ℝ} {N₀ : ℕ} (hα : 0<α) (hα1 : α<1)
    (hδ : 0<δ) (hS : Supplier α δ N₀) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ε₀≤1 ∧ ∀ ε : ℝ, 0<ε → ε≤ε₀ →
      ∃ (β : Fin 4 → Type) (p : FiniteLaw ((i : Fin 4) → β i)),
        let h := encode15 (entropyProfile p)
        0<principal h ∧ (∀ i, errorAt i h ≤ ε*principal h) ∧
        δ/(2*Real.log α⁻¹)*ε*Real.log ε⁻¹ ≤ deficit h/principal h := by
  set t := Real.log α⁻¹ with ht_def
  have ht : 0<t := Real.log_pos ((one_lt_inv₀ hα).mpr hα1)
  have hthr : (0 : ℝ) < Real.exp (-(4+6*t/δ)) := Real.exp_pos _
  have hthr1 : Real.exp (-(4+6*t/δ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 6*t/δ := by positivity
    linarith
  refine ⟨min (min (Real.exp (-(4+6*t/δ))) ((α*t)^2)) (1/((N₀ : ℝ)+1)^2),
    lt_min (lt_min hthr (by positivity)) (by positivity),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hthr1,?_⟩
  intro ε hε hε₀
  have hε1 : ε ≤ Real.exp (-(4+6*t/δ)) := hε₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ (α*t)^2 := hε₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε ≤ 1/((N₀ : ℝ)+1)^2 := hε₀.trans (min_le_right _ _)
  set L := Real.log ε⁻¹ with hL_def
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
  have hL : 4+6*t/δ ≤ L := by
    have hh := Real.log_le_log hε hε1
    rw [Real.log_exp] at hh
    rw [hL_def,Real.log_inv]
    linarith
  set s := Real.sqrt ε⁻¹ with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2 = ε⁻¹ := Real.sq_sqrt hεinv.le
  have hlogs : Real.log s = L/2 := by rw [hs_def,Real.log_sqrt hεinv.le]
  have hexpL : Real.exp L = ε⁻¹ := Real.exp_log hεinv
  have h5 : (5 : ℝ) ≤ ε⁻¹ := by
    rw [← hexpL]
    have h6 : (0 : ℝ) ≤ 6*t/δ := by positivity
    calc (5 : ℝ) = 4+1 := by norm_num
      _ ≤ Real.exp 4 := Real.add_one_le_exp 4
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
  have hs2' : 2 ≤ s := by nlinarith [hs2,hs0,h5]
  have hN0sq : ((N₀ : ℝ)+1)^2 ≤ ε⁻¹ :=
    (le_inv_comm₀ (by positivity) hε).mpr (by rwa [one_div] at hε3)
  have hsN0 : (N₀ : ℝ)+1 ≤ s := by nlinarith [hs2,hs0,hN0sq]
  set N := ⌊s⌋₊ with hN_def
  have hNs : (N : ℝ) ≤ s := Nat.floor_le hs0
  have hsN : s < (N : ℝ)+1 := Nat.lt_floor_add_one s
  have hN₀ : N₀ ≤ N := Nat.le_floor (by linarith)
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hNhalf : s/2 ≤ N := by linarith
  have hlogN : L/2-Real.log 2 ≤ Real.log (N : ℝ) := by
    have hh := Real.log_le_log (by positivity) hNhalf
    rw [Real.log_div (by positivity) (by norm_num),hlogs] at hh
    exact hh
  obtain ⟨W⟩ := hS N hN₀
  obtain ⟨β,p,he,hD,hM⟩ := witness_law hα hN1 W
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hDlo : δ*L/2 ≤ deficit (encode15 (entropyProfile p)) := by
    have h1 : δ*(4+6*t/δ) ≤ δ*L := mul_le_mul_of_nonneg_left hL hδ.le
    have h2 : δ*(4+6*t/δ) = 4*δ+6*t := by field_simp
    have h3 := mul_le_mul_of_nonneg_left hlogN (show 0 ≤ 2*δ by positivity)
    have h4 : δ*Real.log 2 ≤ δ := by nlinarith [hlog2,hδ.le]
    nlinarith [hD,h1,h2,h3,h4]
  have hpad : principal (encode15 (entropyProfile p)) ≤ t/ε := by
    have hsε : s*ε ≤ α*t := by
      have hsq : (s*ε)^2 = ε := by
        calc (s*ε)^2 = s^2*ε^2 := by ring
          _ = ε⁻¹*ε^2 := by rw [hs2]
          _ = ε := by field_simp
      have hαt : 0 ≤ α*t := by positivity
      nlinarith [hsq,hε2,hαt,mul_nonneg hs0 hε.le]
    calc principal (encode15 (entropyProfile p)) ≤ (N : ℝ)*Real.log 2/α := hM
      _ ≤ s/α := by
        apply div_le_div_of_nonneg_right _ hα.le
        nlinarith [hNs,hlog2,hlog2',hN0]
      _ ≤ t/ε := by
        rw [div_le_div_iff₀ hα hε]
        linarith [hsε]
  obtain ⟨γ,q,hqe,hqD,hqM⟩ := exists_principal_adjustment p (t/ε) hpad
  have hMpos : 0 < principal (encode15 (entropyProfile q)) := by rw [hqM]; positivity
  refine ⟨γ,q,hMpos,?_,?_⟩
  · intro i
    rw [hqe i,hqM]
    have hid : ε*(t/ε) = t := by field_simp
    rw [hid]
    exact he i
  · rw [hqD,hqM,le_div_iff₀ (by positivity : 0 < t/ε)]
    have hid : δ/(2*t)*ε*L*(t/ε) = δ*L/2 := by field_simp
    rw [hid]
    exact hDlo

/-- Conditional sharp LOWER: under the supplier premise the literal finite-law modulus is at
least `δ/(2 log(1/α))` times epsilon*log(1/epsilon) for every sufficiently small epsilon. -/
theorem modulus_lower_of_supplier {α δ : ℝ} {N₀ : ℕ} (hα : 0<α) (hα1 : α<1) (hδ : 0<δ)
    (hS : Supplier α δ N₀) :
    ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε : ℝ, 0<ε → ε≤ε₀ →
      δ/(2*Real.log α⁻¹)*ε*Real.log ε⁻¹ ≤ modulus ε := by
  obtain ⟨ε₀,hε₀,hε₀1,hlaw⟩ := every_small_error_lower_of_supplier hα hα1 hδ hS
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε hεε₀
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hbdd : BddAbove (ratios ε) :=
    ⟨10*ε*Real.log ((Real.exp 1+1)/ε),ratios_upper ε hε hε1⟩
  obtain ⟨β,p,hM,he,hlo⟩ := hlaw ε hε hεε₀
  obtain ⟨q,hq⟩ := entropyProfile_mem_entropic p
  have hmem : deficit (encode15 (entropyProfile p))/principal (encode15 (entropyProfile p)) ∈
      ratios ε := by
    refine ⟨q,?_,?_,?_⟩
    · rwa [hq]
    · intro i
      rw [hq]
      exact he i
    · rw [hq]
  exact hlo.trans (le_csSup hbdd hmem)

/-- Conditional SHARP law: under the supplier premise, the modulus is bracketed between two
constant multiples of epsilon*log(1/epsilon) for every sufficiently small epsilon. The upper
is the already checked unconditional dyadic bound. -/
theorem sharp_bracket_of_supplier {α δ : ℝ} {N₀ : ℕ} (hα : 0<α) (hα1 : α<1) (hδ : 0<δ)
    (hS : Supplier α δ N₀) :
    ∃ c : ℝ, 0<c ∧ ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε : ℝ, 0<ε → ε≤ε₀ →
      c*ε*Real.log ε⁻¹ ≤ modulus ε ∧
      modulus ε ≤ (2/Real.log 2)*ε*Real.log ε⁻¹+ε+2*ε^2 := by
  obtain ⟨ε₀,hε₀,hlow⟩ := modulus_lower_of_supplier hα hα1 hδ hS
  have ht : 0 < Real.log α⁻¹ := Real.log_pos ((one_lt_inv₀ hα).mpr hα1)
  refine ⟨δ/(2*Real.log α⁻¹),by positivity,min ε₀ (Real.exp (-6000)),
    lt_min hε₀ (Real.exp_pos _),?_⟩
  intro ε hε hεm
  refine ⟨hlow ε hε (hεm.trans (min_le_left _ _)),?_⟩
  exact (modulus_improved_bracket ε hε (hεm.trans (min_le_right _ _))).2

/-- Contrapositive: a proof that the modulus is below EVERY constant multiple of
epsilon*log(1/epsilon) at arbitrarily small errors refutes every supplier, for all
parameters. Thus an order-improving universal upper is at least as hard as the
corresponding extremal nonexistence statement. -/
theorem no_supplier_of_sublinear
    (hsub : ∀ c : ℝ, 0<c → ∀ ε₀ : ℝ, 0<ε₀ →
      ∃ ε : ℝ, 0<ε ∧ ε≤ε₀ ∧ modulus ε < c*ε*Real.log ε⁻¹)
    {α δ : ℝ} {N₀ : ℕ} (hα : 0<α) (hα1 : α<1) (hδ : 0<δ) : ¬Supplier α δ N₀ := by
  intro hS
  obtain ⟨ε₀,hε₀,hlow⟩ := modulus_lower_of_supplier hα hα1 hδ hS
  have ht : 0 < Real.log α⁻¹ := Real.log_pos ((one_lt_inv₀ hα).mpr hα1)
  obtain ⟨ε,hε,hεε₀,hlt⟩ := hsub (δ/(2*Real.log α⁻¹)) (by positivity) ε₀ hε₀
  exact absurd (hlow ε hε hεε₀) (not_le.mpr hlt)

/-- Witnesses at dyadic scales only, as extremal constructions are usually stated. -/
def DyadicSupplier (α δ : ℝ) (k₀ : ℕ) : Prop :=
  ∀ k : ℕ, k₀ ≤ k → Nonempty (Witness (2^k) α δ)

/-- A dyadic witness just below `N` is a witness at `N` with halved constants, once
`N ≥ 2^((1+2δ)/δ)`. -/
def witness_of_dyadic {k N : ℕ} {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ)
    (hlo : 2^k ≤ N) (hhi : N < 2^(k+1)) (hbig : (2 : ℝ)^((1+2*δ)/δ) ≤ N)
    (W : Witness (2^k) α δ) : Witness N (α/2) (δ/2) where
  E := W.E
  L := W.L
  R := W.R
  C := W.C
  F := W.F
  card_L := W.card_L.trans hlo
  card_R := W.card_R.trans hlo
  average := by
    have h := W.average
    have hN : (N : ℝ) ≤ 2*(2 : ℝ)^k := by
      have hh : (N : ℝ) < (2 : ℝ)^(k+1) := by exact_mod_cast hhi
      rw [pow_succ] at hh
      linarith
    have hC : (0 : ℝ) ≤ Fintype.card W.C := by positivity
    have h2k : ((2^k : ℕ) : ℝ) = (2 : ℝ)^k := by push_cast; ring
    rw [h2k] at h
    have hα2 : 0 ≤ α/2 := by positivity
    calc α/2*(N : ℝ)*(Fintype.card W.C : ℝ)
        ≤ α/2*(2*(2 : ℝ)^k)*(Fintype.card W.C : ℝ) := by gcongr
      _ = α*(2 : ℝ)^k*(Fintype.card W.C : ℝ) := by ring
      _ ≤ (Fintype.card W.E : ℝ) := h
  colors := by
    have h := W.colors
    have h2k : ((2^k : ℕ) : ℝ) = (2 : ℝ)^k := by push_cast; ring
    rw [h2k] at h
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hbig
    have hhalf : (N : ℝ)/2 ≤ (2 : ℝ)^k := by
      have hh : (N : ℝ) < (2 : ℝ)^(k+1) := by exact_mod_cast hhi
      rw [pow_succ] at hh
      linarith
    set a : ℝ := (1 : ℝ)/2+δ with ha_def
    have ha0 : 0 ≤ a := by positivity
    have hexp : (2 : ℝ)^a ≤ (N : ℝ)^(δ/2) := by
      calc (2 : ℝ)^a = ((2 : ℝ)^((1+2*δ)/δ))^(δ/2) := by
            rw [← Real.rpow_mul (by norm_num)]
            congr 1
            rw [ha_def]
            field_simp
        _ ≤ (N : ℝ)^(δ/2) := Real.rpow_le_rpow (by positivity) hbig (by positivity)
    have hsplit : (N : ℝ)^((1 : ℝ)/2+δ/2) = (N : ℝ)^a/(N : ℝ)^(δ/2) := by
      rw [← Real.rpow_sub hNpos]
      congr 1
      rw [ha_def]
      ring
    have h2a : (0 : ℝ) < (2 : ℝ)^a := by positivity
    have hNa : (0 : ℝ) ≤ (N : ℝ)^a := by positivity
    calc (N : ℝ)^((1 : ℝ)/2+δ/2) = (N : ℝ)^a/(N : ℝ)^(δ/2) := hsplit
      _ ≤ (N : ℝ)^a/(2 : ℝ)^a := div_le_div_of_nonneg_left hNa h2a hexp
      _ = ((N : ℝ)/2)^a := by rw [Real.div_rpow hNpos.le (by norm_num)]
      _ ≤ ((2 : ℝ)^k)^a := Real.rpow_le_rpow (by positivity) hhalf ha0
      _ ≤ (Fintype.card W.C : ℝ) := h

/-- Dyadic witnesses from some scale on give witnesses at EVERY large scale. -/
theorem supplier_of_dyadic {α δ : ℝ} {k₀ : ℕ} (hα : 0 ≤ α) (hδ : 0 < δ)
    (hS : DyadicSupplier α δ k₀) : ∃ N₀ : ℕ, Supplier (α/2) (δ/2) N₀ := by
  refine ⟨max (2^k₀) ⌈(2 : ℝ)^((1+2*δ)/δ)⌉₊,?_⟩
  intro N hN
  have h1 : 2^k₀ ≤ N := le_of_max_le_left hN
  have h2 : (2 : ℝ)^((1+2*δ)/δ) ≤ N := Nat.ceil_le.mp (le_of_max_le_right hN)
  have hNpos : N ≠ 0 := by
    have hh : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h2
    exact_mod_cast hh.ne'
  have hlo : 2^(Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 hNpos
  have hhi : N < 2^(Nat.log 2 N+1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hk : k₀ ≤ Nat.log 2 N := by
    have hh := Nat.log_mono_right (b := 2) h1
    rwa [Nat.log_pow (by norm_num)] at hh
  obtain ⟨W⟩ := hS (Nat.log 2 N) hk
  exact ⟨witness_of_dyadic hα hδ hlo hhi h2 W⟩

/-- The conditional sharp law from dyadic-scale witnesses alone. -/
theorem sharp_bracket_of_dyadic {α δ : ℝ} {k₀ : ℕ} (hα : 0<α) (hα1 : α<1) (hδ : 0<δ)
    (hS : DyadicSupplier α δ k₀) :
    ∃ c : ℝ, 0<c ∧ ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε : ℝ, 0<ε → ε≤ε₀ →
      c*ε*Real.log ε⁻¹ ≤ modulus ε ∧
      modulus ε ≤ (2/Real.log 2)*ε*Real.log ε⁻¹+ε+2*ε^2 := by
  obtain ⟨N₀,hS'⟩ := supplier_of_dyadic hα.le hδ hS
  exact sharp_bracket_of_supplier (by positivity) (by linarith) (by positivity) hS'

end DiscreteEntropy.InducedMatching
