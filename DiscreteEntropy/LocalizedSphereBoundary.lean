/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DiscreteEntropy.LocalizedSphereResources
import DiscreteEntropy.EntropySeparatedPoints

/-! Localized finite laws give actual boundary points of height O(R log R).
The shared-bit rank ray and normalization are operations in the actual cone.
No sharp finite-law stability or approximation endpoint is assumed. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped Classical
namespace DiscreteEntropy.LocalizedSphere
open Foundations.Entropy Foundations.Entropy.FiniteLaw RSPalette RSUniform GMMCone

theorem total_upper {d m b : ℕ} (R : Finset (Fin d → ℕ))
    (hR : R ⊆ Behrend.box d m) [NeZero b] [Nonempty {r // r ∈ R}]
    (hf : ThreeAPFree (R : Set (Fin d → ℕ))) :
    total (encode15 (entropyProfile (RSPalette.law (incidence R hR hf)
      (flat (Edge R b))))) ≤
      (b : ℝ)^d*Real.log 2+(d : ℝ)*Real.log (b : ℝ)+(d : ℝ)*Real.log (m : ℝ) := by
  let p := RSPalette.law (incidence R hR hf) (flat (Edge R b))
  have he := entropyProfile_empty p
  have hh := RSPalette.profile_full_row (incidence R hR hf)
    (flat (Edge R b)) Finset.univ (by decide)
  have hk : R.card ≤ m^d := by
    simpa [Behrend.box] using Finset.card_le_card hR
  have hk0 : 0<R.card := Finset.card_pos.mpr (by
    obtain ⟨r⟩ := ‹Nonempty {r // r ∈ R}›
    exact ⟨r.val,r.property⟩)
  have hr := Real.log_le_log (show (0 : ℝ)<R.card by exact_mod_cast hk0)
    (show (R.card : ℝ)≤(m : ℝ)^d by exact_mod_cast hk)
  rw [Real.log_pow] at hr
  change entropyCoordinate Finset.univ (encode15 (entropyProfile p)) ≤ _
  rw [entropyCoordinate_apply,decode15_encode15 he]
  rw [hh,edge_entropy]
  have hp : padEntropy (Color d b)=(b : ℝ)^d*Real.log 2 := by
    simp [padEntropy,Mask,Bit,Color,Real.log_pow]
  change padEntropy (Color d b)+_ ≤ _
  rw [hp]
  linarith only [hr]

/-- The resource bound retains total entropy, needed for the normalized base. -/
theorem exists_total_resources (d : ℕ) (hd : 32≤d) :
    ∃ h ∈ AlmostEntropicCone,
      error h ≤ 40*Real.log (d : ℝ) ∧
      (d : ℝ)*Real.log (d : ℝ) ≤ deficit h ∧
      total h ≤ 8*(d : ℝ)^(3*d) := by
  have hd0 : 0<d := by omega
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd0
  have hd1 : (1 : ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have hl := log_dimension d hd
  have he := endpoint_box_bound d hd0
  obtain ⟨R,hR,hf,hk,hsize⟩ := exists_sphere (d := d) (m := d^4) hd0 (by positivity)
  letI : NeZero (d^3) := ⟨by positivity⟩
  letI : Nonempty {r // r ∈ R} := by
    obtain ⟨r,hr⟩ := Finset.card_pos.mp hk
    exact ⟨⟨r,hr⟩⟩
  have hr := sphere_log_bound d hd0 R hk hsize
  let p := RSPalette.law (incidence (b := d^3) R hR hf) (flat (Edge R (d^3)))
  let h := encode15 (entropyProfile p)
  have hc : h ∈ AlmostEntropicCone :=
    subset_closure ⟨entropyProfile p,entropyProfile_mem_entropic p,rfl⟩
  have hei (i : Fin 4) : Stability.errorAt i h ≤ 10*Real.log (d : ℝ) := by
    have hi := error_upper (b := d^3) R hR hf i
    change Stability.errorAt i h ≤ _ at hi
    nlinarith only [hi,he,hr,hl]
  refine ⟨h,hc,?_,?_,?_⟩
  · have h0 := hei 0; have h1 := hei 1; have h2 := hei 2; have h3 := hei 3
    change conditionalMutualInformation {2} {0} {1} h≤_ at h0
    change conditionalMutualInformation {2} {1} {0} h≤_ at h1
    change conditionalMutualInformation {3} {0} {1} h≤_ at h2
    change conditionalMutualInformation {3} {1} {0} h≤_ at h3
    simp only [error,penaltyA,penaltyB,_root_.add_apply]
    linarith only [h0,h1,h2,h3]
  · have hi := deficit_lower (b := d^3) R hR hf
    change _ ≤ deficit h at hi
    simp only [Nat.cast_pow,Real.log_pow] at hi
    norm_num only [Nat.cast_ofNat] at hi
    have hd32 : (32 : ℝ)≤d := by exact_mod_cast hd
    have hh := mul_nonneg (show 0≤(d : ℝ)-32 by linarith only [hd32])
      (show 0≤Real.log (d : ℝ) by linarith only [hl])
    nlinarith only [hi,he,hr,hl,hh]
  · have ht := total_upper (b := d^3) R hR hf
    change total h ≤ _ at ht
    simp only [Nat.cast_pow,Real.log_pow,← pow_mul] at ht
    norm_num only [Nat.cast_ofNat] at ht
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    have hln := Real.log_le_sub_one_of_pos hdR
    have hpow : (d : ℝ)^2≤(d : ℝ)^(3*d) :=
      pow_le_pow_right₀ hd1 (by omega)
    have hmul := mul_le_mul_of_nonneg_left hln hdR.le
    have hn := mul_le_mul_of_nonneg_left h2
      (show (0 : ℝ)≤(d : ℝ)^(3*d) by positivity)
    nlinarith only [ht,hpow,hmul,hn]

def errorRay : Fin 15 → ℝ := encode15
  (fun s => if (s ∩ ({0,2} : Coordinate)).Nonempty then 1 else 0)

theorem errorRay_mem : errorRay ∈ AlmostEntropicCone := by
  let p : FiniteLaw Bool := uniform Finset.univ (by simp)
  let q : FiniteLaw (Fin 4 → Bool) := map (fun b i => if i ∈ ({0,2} : Coordinate) then b else false) p
  have hp : entropy p=Real.log 2 := by simp [p]
  have he : entropyProfile q = Real.log 2 •
      (fun s => if (s ∩ ({0,2} : Coordinate)).Nonempty then (1 : ℝ) else 0) := by
    funext s
    simp only [entropyProfile,marginal,q,map_comp,Function.comp_def]
    by_cases hs : (s ∩ ({0,2} : Coordinate)).Nonempty
    · obtain ⟨i,hi⟩ := hs
      rw [entropy_map_of_injective]
      · simp [hp,show (s ∩ ({0,2} : Coordinate)).Nonempty from ⟨i,hi⟩]
      · intro a b hab
        have hv := congrFun hab (⟨i,(Finset.mem_inter.mp hi).1⟩ : s)
        simpa [(Finset.mem_inter.mp hi).2] using hv
    · have hc : (fun (b : Bool) (i : s) =>
          if i.val ∈ ({0,2} : Coordinate) then b else false) =
          (fun _ _ => false) := by
        funext b i
        have hi : i.val ∉ ({0,2} : Coordinate) := fun hi =>
          hs ⟨i.val,Finset.mem_inter.mpr ⟨i.property,hi⟩⟩
        simp [hi]
      rw [hc,entropy_map_const]
      simp [hs]
  have hh : encode15 (entropyProfile q) ∈ AlmostEntropicCone :=
    subset_closure ⟨entropyProfile q,entropyProfile_mem_entropic q,rfl⟩
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hz := almostEntropicCone_smul hh (inv_nonneg.mpr hlog.le)
  have hid : encode15 (entropyProfile q)=Real.log 2 • errorRay := by
    rw [he]; rfl
  rw [hid,smul_smul,inv_mul_cancel₀ hlog.ne',one_smul] at hz
  exact hz

theorem errorRay_scores : error errorRay=1 ∧ deficit errorRay=0 ∧ total errorRay=1 := by
  norm_num [error,deficit,total,penaltyA,penaltyB,mutualInformation,
    conditionalMutualInformation,entropyCoordinate,errorRay,decode15,extend15,encode15]
  all_goals simp +decide
  all_goals norm_num

/-- Actual frontier points; their horizontal coordinate is retained when
taking the top of a compact vertical fibre. -/
theorem effective_frontier (R : ℕ) (hR : 1≤R) :
    ∃ z ∈ projection, z ∈ frontier projection ∧
      (64*(32*(R : ℝ))^(3*(32*R)))⁻¹ ≤ z 0 ∧
      0<z 0 ∧ z 0≤z 1 ∧ z 1≤1 ∧ (R : ℝ)*z 0<z 1 := by
  let d := 32*R
  have hd : 32≤d := by dsimp [d]; omega
  have hdR : (1 : ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  have hl := log_dimension d hd
  obtain ⟨h,hc,he,hD,hT⟩ := exists_total_resources d hd
  let g := h+errorRay
  have hg : g ∈ AlmostEntropicCone := almostEntropicCone_add hc errorRay_mem
  have hgJ : error g=error h+1 := by simp [g,errorRay_scores.1]
  have hgD : deficit g=deficit h := by simp [g,errorRay_scores.2.1]
  have hgT : total g=total h+1 := by simp [g,errorRay_scores.2.2]
  have hJ : 1≤error g := by rw [hgJ]; linarith only [error_nonneg hc]
  have hsteep : (R : ℝ)*(error g/4)<deficit g := by
    rw [hgJ,hgD]
    have hRR : (1 : ℝ)≤R := by exact_mod_cast hR
    have hmul := mul_le_mul_of_nonneg_left he (show (0 : ℝ)≤R by positivity)
    have hrlog := mul_le_mul_of_nonneg_left hl (show (0 : ℝ)≤R by positivity)
    have hdid : (d : ℝ)=32*(R : ℝ) := by simp [d]
    rw [hdid] at hD hmul hrlog
    nlinarith only [hD,hmul,hrlog,hRR]
  have hgD0 : 0<deficit g := by
    have hR0 : (0 : ℝ)<R := by exact_mod_cast (show 0<R by omega)
    nlinarith only [hsteep,hJ,mul_pos hR0 (show 0<error g by linarith only [hJ])]
  have ht : 0<total g := hgD0.trans_le ((deficit_le_principal hg).trans (principal_bounds hg).2)
  have hn : (1 : ℝ)≤(d : ℝ)^(3*d) := one_le_pow₀ hdR
  have htotal : total g≤9*(d : ℝ)^(3*d) := by rw [hgT]; linarith only [hT,hn]
  let f := (total g)⁻¹ • g
  have hfC : f ∈ AlmostEntropicCone := almostEntropicCone_smul hg (by positivity)
  have hfT : total f=1 := by simp [f,ht.ne']
  have hfD : 0<deficit f := by simp only [f,map_smul,smul_eq_mul]; positivity
  have hf : f ∈ normalized := ⟨hfC,hfT,hfD.le⟩
  let z := project f
  have hz : z ∈ projection := ⟨f,hf,rfl⟩
  have hxid : z 0=(error g/4)/total g := by
    change error ((total g)⁻¹ • g)/4 = _
    simp only [map_smul,smul_eq_mul]
    ring
  have hyid : z 1=deficit g/total g := by
    change deficit ((total g)⁻¹ • g) = _
    simp [div_eq_mul_inv,mul_comm]
  have hx : 0<z 0 := by rw [hxid]; positivity
  have hs : (R : ℝ)*z 0<z 1 := by
    rw [hxid,hyid,← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right ht).mpr hsteep
  have hbeta : (64*(d : ℝ)^(3*d))⁻¹≤z 0 := by
    rw [hxid,← one_div]
    apply (div_le_div_iff₀ (by positivity) ht).mpr
    have hh := mul_le_mul_of_nonneg_right hJ
      (show 0≤(d : ℝ)^(3*d) by positivity)
    nlinarith only [htotal,hh,hn]
  obtain ⟨w,hw,hfront,hzero,hzw⟩ :=
    IsCompact.exists_vertical_fibre_frontier GMMCone.isCompact_projection hz
  refine ⟨w,hw,hfront,?_,?_,?_,(box_bounds hw).2.2.2,?_⟩
  · rw [hzero]
    simpa only [d,Nat.cast_mul,Nat.cast_ofNat] using hbeta
  · rwa [hzero]
  · rw [hzero]
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ)≤R by exact_mod_cast hR) hx.le
    nlinarith only [hh,hs,hzw]
  · rw [hzero]; exact hs.trans_le hzw

open Approximation.Separated in
theorem boundary_log_bounds (R : ℕ) (hR : 1≤R) :
    ∃ z ∈ projection, z ∈ frontier projection ∧
      0<z 0 ∧ z 0≤z 1 ∧ z 1≤1 ∧
      0≤height z ∧ height z≤512*(R : ℝ)*(1+Real.log (R : ℝ)) ∧
      (R : ℝ)/10-3≤height z ∧
      0≤tilt z ∧ Real.log (R : ℝ)≤tilt z ∧
      z 1/z 0≤10*(3+height z) := by
  obtain ⟨z,hz,hfront,hbeta,hx,hxy,hy,hs⟩ := effective_frontier R hR
  have hr : (1 : ℝ)≤R := by exact_mod_cast hR
  have hr0 : (0 : ℝ)<R := by linarith only [hr]
  have hlogR : 0≤Real.log (R : ℝ) := Real.log_nonneg hr
  have hlog2 : Real.log 2≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith only [hh]
  have ha0 : 0≤height z := neg_nonneg.mpr (Real.log_nonpos hx.le (hxy.trans hy))
  have ha : height z≤512*(R : ℝ)*(1+Real.log (R : ℝ)) := by
    have hh := Real.log_le_log (by positivity : (0 : ℝ)<
      (64*(32*(R : ℝ))^(3*(32*R)))⁻¹) hbeta
    rw [Real.log_inv,Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_mul (by norm_num) hr0.ne'] at hh
    have hl64 : Real.log (64 : ℝ)=6*Real.log 2 := by
      rw [show (64 : ℝ)=2^6 by norm_num,Real.log_pow]; norm_num
    have hl32 : Real.log (32 : ℝ)=5*Real.log 2 := by
      rw [show (32 : ℝ)=2^5 by norm_num,Real.log_pow]; norm_num
    rw [hl64,hl32] at hh
    push_cast at hh
    have hm := mul_le_mul_of_nonneg_left hlog2 hr0.le
    have hn := mul_nonneg hr0.le hlogR
    dsimp [height]
    nlinarith only [hh,hm,hn,hlog2,hr]
  have hlogc : Real.log (Real.exp 1+1)≤3 := by
    have hh := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ)<Real.exp 1+1)
    linarith [Real.exp_one_lt_three]
  have hu : z 1/z 0≤10*(3+height z) := by
    apply (div_le_iff₀ hx).mpr
    have hh := logarithmic_projection hz hx
    rw [Real.log_div (by positivity) hx.ne'] at hh
    have hp := mul_le_mul_of_nonneg_left hlogc (by positivity : 0≤10*z 0)
    dsimp [height]
    nlinarith only [hh,hp]
  have hratio : (R : ℝ)≤z 1/z 0 := (le_div_iff₀ hx).mpr hs.le
  refine ⟨z,hz,hfront,hx,hxy,hy,ha0,ha,?_,?_,?_,hu⟩
  · linarith only [hratio,hu]
  · exact Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hxy))
  · exact Real.log_le_log hr0 hratio

end DiscreteEntropy.LocalizedSphere
