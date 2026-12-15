/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSPaletteEntropy
import DiscreteEntropy.RSUniformEdges
import DiscreteEntropy.RSBehrendFamily
import Mathlib.Tactic

/-! Actual finite palette-parity laws violate every proposed universal
four-CMI Ingleton stability coefficient. No compression premise is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.RSUniversalStabilityLower
open Foundations.Entropy Foundations.Entropy.FiniteLaw
open RSCyclic RSUniform

theorem cyclic_functionals {G : Type} [AddCommGroup G] [Fintype G]
    (R : Finset G) [Nonempty {r // r ∈ R}] (hf : ThreeAPFree (R : Set G))
    (hd : Function.Injective (fun a : G => a+a)) :
    deficit (encode15 (entropyProfile (RSPalette.law (incidence R hf) (flat (Edge R)))))=
      3*Real.log (R.card : ℝ)-2*Real.log (Fintype.card G : ℝ) ∧
    penaltyA (encode15 (entropyProfile (RSPalette.law (incidence R hf) (flat (Edge R)))))+
      penaltyB (encode15 (entropyProfile (RSPalette.law (incidence R hf) (flat (Edge R)))))=
      4*(Real.log (Fintype.card G : ℝ)-Real.log (R.card : ℝ)) := by
  obtain ⟨hD,hS⟩ := RSPalette.functionals (incidence R hf) (flat (Edge R))
  have hx : entropy (map (incidence R hf).x (flat (Edge R)))=Real.log (Fintype.card G : ℝ) := by
    change entropy (map (x R) (flat (Edge R)))=_
    rw [map_x,flat_entropy]
  have hy : entropy (map (incidence R hf).y (flat (Edge R)))=Real.log (Fintype.card G : ℝ) := by
    change entropy (map (y R) (flat (Edge R)))=_
    rw [map_y,flat_entropy]
  have hz : entropy (map (incidence R hf).z (flat (Edge R)))=Real.log (Fintype.card G : ℝ) := by
    change entropy (map (z R) (flat (Edge R)))=_
    rw [map_z R hd,flat_entropy]
  rw [edge_entropy,hx,hy,hz] at hD hS
  constructor <;> linarith

theorem log_margin (K : ℝ) (hK : 0≤K) (d n k : ℕ)
    (hd : 24*K+18<(d : ℝ)) (hn : 0<n) (hk : 0<k)
    (hl : 2^(d*d)≤n) (hu : n≤k*2^(6*d)) :
    K*(4*(Real.log (n : ℝ)-Real.log (k : ℝ)))<
      3*Real.log (k : ℝ)-2*Real.log (n : ℝ) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hkR : (0 : ℝ)<k := by exact_mod_cast hk
  have htwo : (0 : ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have hdR : (0 : ℝ)<d := by linarith
  have hlo : (d : ℝ)^2*Real.log 2≤Real.log (n : ℝ) := by
    have hpow : (2 : ℝ)^(d*d)≤(n : ℝ) := by exact_mod_cast hl
    have hh := Real.log_le_log (by positivity : (0 : ℝ)<2^(d*d)) hpow
    rw [Real.log_pow] at hh
    convert hh using 1; push_cast; ring
  have hhi : Real.log (n : ℝ)-Real.log (k : ℝ)≤6*(d : ℝ)*Real.log 2 := by
    have hpow : (n : ℝ)≤(k : ℝ)*(2 : ℝ)^(6*d) := by exact_mod_cast hu
    have hh := Real.log_le_log hnR hpow
    rw [Real.log_mul hkR.ne' (by positivity),Real.log_pow] at hh
    push_cast at hh
    linarith
  have hscale := mul_le_mul_of_nonneg_left hhi (show 0≤4*K+3 by linarith)
  have hpositive : (0 : ℝ)<(d : ℝ)*((d : ℝ)-24*K-18)*Real.log 2 :=
    mul_pos (mul_pos hdR (by linarith)) htwo
  nlinarith

theorem exists_finite_witness (K : ℝ) (hK : 0≤K) :
    ∃ (α : Fin 4 → Type) (p : FiniteLaw ((i : Fin 4) → α i)),
      K*(penaltyA (encode15 (entropyProfile p))+penaltyB (encode15 (entropyProfile p)))<
        deficit (encode15 (entropyProfile p)) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (24*K+18)
  have hdpos : 0<d := by
    have hh : (0 : ℝ)<d := by linarith
    exact_mod_cast hh
  obtain ⟨M,T,hT,hfree,hpos,hl,hu⟩ := RSBehrend.exists_nat_family d hdpos
  letI : NeZero (2*M+1) := ⟨by omega⟩
  let G := ZMod (2*M+1)
  let R : Finset G := T.image (fun a : ℕ => (a : ZMod (2*M+1)))
  have hcard : R.card=T.card := Finset.card_image_of_injOn
    ((RSBehrend.natCast_injOn_range M).mono hT)
  have hr : R.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hpos)
  letI : Nonempty {r // r ∈ R} := by
    obtain ⟨r,hr⟩ := hr
    exact ⟨⟨r,hr⟩⟩
  have hf : ThreeAPFree (R : Set G) := RSBehrend.natCast_threeAPFree M T hT hfree
  let I := incidence R hf
  let p := RSPalette.law I (flat (Edge R))
  refine ⟨RSPalette.Alphabet G G G,p,?_⟩
  obtain ⟨hD,hS⟩ := cyclic_functionals R hf (double_injective M)
  have hcG : Fintype.card G=2*M+1 := ZMod.card _
  rw [hD,hS,hcard,hcG]
  exact log_margin K hK d (2*M+1) T.card hd (by omega) hpos hl hu

theorem universal_lower (K : ℝ) (hK : 0≤K) : ¬DiscreteValid K K := by
  obtain ⟨α,p,hp⟩ := exists_finite_witness K hK
  intro hv
  have hh := discreteValid_arbitrary_alphabet hv p
  rw [penaltyFunctional_apply] at hh
  nlinarith

theorem no_universal_coefficient : ¬∃ K : ℝ, 0≤K ∧ DiscreteValid K K := by
  rintro ⟨K,hK,hv⟩
  exact universal_lower K hK hv

end DiscreteEntropy.RSUniversalStabilityLower
