/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.RSQuantitativeFamily
import DiscreteEntropy.RSPaperStatements
import DiscreteEntropy.AlgebraicApproximation

/-! Quantitative locations of actual finite-law entropy witnesses.
The alphabet sizes are explicit before normalization in the almost-entropic cone. -/
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.RSQuantitative
open Foundations.Entropy Foundations.Entropy.FiniteLaw RSCyclic RSUniform GMMCone

theorem cyclic_resources {G : Type} [AddCommGroup G] [Fintype G]
    (R : Finset G) [Nonempty {r // r ∈ R}] (hf : ThreeAPFree (R : Set G))
    (hd : Function.Injective (fun a : G => a+a)) :
    let h := encode15 (entropyProfile (RSPalette.law (incidence R hf) (flat (Edge R))))
    total h = (Fintype.card G : ℝ)*Real.log 2 + Real.log (Fintype.card G : ℝ) + Real.log (R.card : ℝ) ∧
    principal h = (Fintype.card G : ℝ)*Real.log 2 - Real.log (Fintype.card G : ℝ) := by
  dsimp only
  let p := RSPalette.law (incidence R hf) (flat (Edge R))
  have he := entropyProfile_empty p
  have hfull := RSPalette.profile_full_row (incidence R hf) (flat (Edge R)) Finset.univ (by decide)
  have hsingle := RSPalette.profile_singletons (incidence R hf) (flat (Edge R))
  have hpair := RSPalette.profile_principal_pair (incidence R hf) (flat (Edge R))
  have hz : entropy (map (incidence R hf).z (flat (Edge R))) = Real.log (Fintype.card G : ℝ) := by
    change entropy (map (z R) (flat (Edge R))) = _
    rw [map_z R hd,flat_entropy]
  rw [RSPaperStatements.mask_entropy,edge_entropy] at hfull
  rw [RSPaperStatements.mask_entropy] at hsingle hpair
  rw [hz] at hpair
  constructor
  · change entropyCoordinate Finset.univ (encode15 (entropyProfile p)) = _
    rw [entropyCoordinate_apply,decode15_encode15 he]
    exact hfull.trans (by ring)
  · change mutualInformation {0} {1} (encode15 (entropyProfile p)) = _
    simp only [mutualInformation,_root_.add_apply,_root_.sub_apply,
      entropyCoordinate_apply,decode15_encode15 he]
    have hu : ({0} ∪ {1} : Coordinate) = {0,1} := by decide
    rw [hu]
    change entropyProfile p {0}+entropyProfile p {1}-entropyProfile p {0,1} = _
    rw [hsingle.1,hsingle.2,hpair]
    ring

/-- One actual law with all resource identities and both ambient-size bounds. -/
theorem exists_resource_witness (d : ℕ) (hd : 0 < d) :
    ∃ (n k : ℕ) (α : Fin 4 → Type) (p : FiniteLaw ((i : Fin 4) → α i)),
      0 < k ∧ 2*k < n ∧ 2^(d*d) ≤ n ∧ n ≤ k*2^(6*d) ∧
      n ≤ 3*2^(d*(d+1)) ∧
      let h := encode15 (entropyProfile p)
      deficit h = 3*Real.log (k : ℝ)-2*Real.log (n : ℝ) ∧
      error h = 4*(Real.log (n : ℝ)-Real.log (k : ℝ)) ∧
      total h = (n : ℝ)*Real.log 2+Real.log (n : ℝ)+Real.log (k : ℝ) ∧
      principal h = (n : ℝ)*Real.log 2-Real.log (n : ℝ) := by
  obtain ⟨M,T,hT,hfree,hpos,hl,hu,hn,hsize⟩ := RSBehrend.exists_bounded_family d hd
  letI : NeZero (2*M+1) := ⟨by omega⟩
  let G := ZMod (2*M+1)
  let R : Finset G := T.image (fun a : ℕ => (a : ZMod (2*M+1)))
  have hcard : R.card = T.card := Finset.card_image_of_injOn
    ((RSBehrend.natCast_injOn_range M).mono hT)
  have hr : R.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hpos)
  letI : Nonempty {r // r ∈ R} := by obtain ⟨r,hr⟩ := hr; exact ⟨⟨r,hr⟩⟩
  have hf : ThreeAPFree (R : Set G) := RSBehrend.natCast_threeAPFree M T hT hfree
  let p := RSPalette.law (incidence R hf) (flat (Edge R))
  refine ⟨2*M+1,T.card,RSPalette.Alphabet G G G,p,hpos,by omega,hl,hu,hn,?_⟩
  obtain ⟨hD,hJ⟩ := RSUniversalStabilityLower.cyclic_functionals R hf (double_injective M)
  obtain ⟨hTotal,hPrincipal⟩ := cyclic_resources R hf (double_injective M)
  have hcG : Fintype.card G = 2*M+1 := ZMod.card _
  simp only [hcard,hcG] at hD hJ hTotal hPrincipal
  exact ⟨hD,hJ,hTotal,hPrincipal⟩

/-- A steep frontier witness with an explicit lower bound on its horizontal
coordinate. No arbitrary-alphabet upper or boundary supplier is assumed. -/
theorem effective_steep_frontier (R : ℕ) (hR : 1 ≤ R) :
    ∃ z ∈ GMMCone.projection, z ∈ frontier GMMCone.projection ∧
      ((2 : ℝ)^(4096*R*R))⁻¹ ≤ z 0 ∧ 0 < z 0 ∧
      z 0 ≤ z 1 ∧ z 1 ≤ 1 ∧ (R : ℝ)*z 0 < z 1 := by
  let d := 6*R+24
  obtain ⟨n,k,α,p,hk,hnk,hl,hu,hn,hD,hJ,hT,hM⟩ :=
    exists_resource_witness d (by dsimp [d]; omega)
  let h := encode15 (entropyProfile p)
  let t := Real.log (n : ℝ)-Real.log (k : ℝ)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog2 : (1/2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ht : 1/2 < t := by
    have hnkR : 2*(k : ℝ) < n := by exact_mod_cast hnk
    have hlk := Real.log_lt_log (by positivity : (0 : ℝ) < 2*(k : ℝ)) hnkR
    rw [Real.log_mul (by norm_num) hkR.ne'] at hlk
    dsimp [t]
    linarith
  have hc : h ∈ AlmostEntropicCone :=
    subset_closure ⟨entropyProfile p,entropyProfile_mem_entropic p,rfl⟩
  have htotal : total h ≤ 3*(n : ℝ) := by
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hln := Real.log_le_sub_one_of_pos hnR
    have hlk := Real.log_le_sub_one_of_pos hkR
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    have hs := mul_le_mul_of_nonneg_left h2 hnR.le
    change total h = _ at hT
    rw [hT]
    nlinarith only [hln,hlk,hkn,hs]
  have hmargin : (R : ℝ)*t < deficit h := by
    have hh := RSUniversalStabilityLower.log_margin ((R : ℝ)/4)
      (by positivity) d n k (by dsimp [d]; push_cast; linarith) (by omega) hk hl hu
    rw [hD]
    dsimp [t]
    nlinarith only [hh]
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hdpos : 0 < deficit h :=
    (mul_pos (show (0 : ℝ) < R by linarith) (show 0 < t by linarith)).trans hmargin
  have htotalpos : 0 < total h :=
    hdpos.trans_le ((deficit_le_principal hc).trans (principal_bounds hc).2)
  have hsize : 6*n ≤ 2^(4096*R*R) := by
    have hRRn : R ≤ R*R := by simpa using Nat.mul_le_mul_left R hR
    calc
      6*n ≤ 18*2^(d*(d+1)) := by omega
      _ ≤ 32*2^(d*(d+1)) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^(5+d*(d+1)) := by rw [pow_add]; norm_num
      _ ≤ 2^(4096*R*R) := by
        apply Nat.pow_le_pow_right (by norm_num)
        dsimp [d]
        nlinarith only [hR,hRRn]
  let g := (total h)⁻¹ • h
  have hgC : g ∈ AlmostEntropicCone := almostEntropicCone_smul hc (by positivity)
  have hgT : total g = 1 := by simp [g,htotalpos.ne']
  have hgD : 0 < deficit g := by
    change 0 < deficit ((total h)⁻¹ • h)
    simp only [map_smul,smul_eq_mul]
    positivity
  have hg : g ∈ normalized := ⟨hgC,hgT,hgD.le⟩
  let z := project g
  have hz : z ∈ projection := ⟨g,hg,rfl⟩
  have hxid : z 0 = t/total h := by
    change error ((total h)⁻¹ • h)/4 = t/total h
    rw [map_smul]
    change (total h)⁻¹*error h/4 = _
    rw [hJ]
    dsimp [t]
    ring
  have hyid : z 1 = deficit h/total h := by
    change deficit ((total h)⁻¹ • h) = _
    simp [div_eq_mul_inv,mul_comm]
  have hx : 0 < z 0 := by rw [hxid]; positivity
  have hsteep : (R : ℝ)*z 0 < z 1 := by
    rw [hxid,hyid,← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right htotalpos).mpr hmargin
  have hxlower : ((2 : ℝ)^(4096*R*R))⁻¹ ≤ z 0 := by
    have hsizeR : 6*(n : ℝ) ≤ (2 : ℝ)^(4096*R*R) := by exact_mod_cast hsize
    have h6n : (0 : ℝ) < 6*n := mul_pos (by norm_num) hnR
    have hmid : (1 : ℝ)/(6*n) ≤ t/total h := by
      apply (div_le_div_iff₀ h6n htotalpos).mpr
      have hh := mul_lt_mul_of_pos_left ht h6n
      nlinarith only [hh,htotal]
    rw [hxid]
    simpa only [one_div] using (one_div_le_one_div_of_le h6n hsizeR).trans hmid
  obtain ⟨w,hw,hfront,hzero,hzw⟩ :=
    IsCompact.exists_vertical_fibre_frontier GMMCone.isCompact_projection hz
  refine ⟨w,hw,hfront,?_,?_,?_,(box_bounds hw).2.2.2,?_⟩
  · rwa [hzero]
  · rwa [hzero]
  · rw [hzero]
    have hh := mul_le_mul_of_nonneg_right hRR hx.le
    nlinarith only [hh,hsteep,hzw]
  · rw [hzero]
    exact hsteep.trans_le hzw

end DiscreteEntropy.RSQuantitative
