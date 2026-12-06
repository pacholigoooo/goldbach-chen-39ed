import Chen39MovingShiftUnion
import Chen39UniformShiftOverlap

/-! Uniform distinct-target amplification for the actual supplied right
endpoints in [0,X]. Both rough forms on each of the two left endpoints enter
the common-target collision bound. -/
namespace Chen39RightInventoryGrowth

open Finset Filter ChenSquareSample Chen39NextPositive ChenCommonRoughLeft
open ChenFiniteShiftCounting Chen39MovingRightRows Chen39MovingShiftUnion
open Chen39UniformShiftOverlap Sol39ChenObstruction
open scoped Classical Topology
noncomputable section
open private ChenSeventeenProgressions.scaleLog_le_five_log from ChenSeventeenProgressions

def inventory (X : ℕ) : Finset ℕ := (range (X+1)).filter (fun q => q∈validRightEndpoints)

def translates (P : ℕ → Finset ℕ) (q : ℕ) : Finset ℕ := (P q).image (fun p => p+q)

theorem translated_intersection {X q r : ℕ} {P : ℕ → Finset ℕ} {α : ℝ} (hα : 0≤α) (hqr : q<r)
    (hq : P q ⊆ rightRoughChens (leftScale X q) α)
    (hr : P r ⊆ rightRoughChens (leftScale X r) α) :
    (translates P q ∩ translates P r).card ≤ (roughFour (leftScale X r) α (r-q)).card := by
  have hscale : leftScale X r ≤ leftScale X q := by unfold leftScale; omega
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hscale) hα
  apply card_le_card_of_injOn (fun n : ℕ => n-r)
  · intro n hn
    obtain ⟨hsmall,hlarg⟩ := mem_inter.mp hn
    obtain ⟨p,hp,hpn⟩ := mem_image.mp hsmall
    obtain ⟨b,hb,hbn⟩ := mem_image.mp hlarg
    change p+q=n at hpn
    change b+r=n at hbn
    have hpClean := (mem_rightRoughChens.mp (hq hp)).2.2.2
    obtain ⟨hwin,_,_,hbClean⟩ := mem_rightRoughChens.mp (hr hb)
    have hi := mem_Icc.mp hwin
    have hadd : b+(r-q)=p := by omega
    change n-r∈roughFour (leftScale X r) α (r-q)
    rw [show n-r=b by omega]
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hi.2⟩,?_⟩
    intro ℓ hℓ hcut
    rw [hadd]
    exact ⟨(hbClean ℓ hℓ hcut).1,(hbClean ℓ hℓ hcut).2,
      hpClean ℓ hℓ (hcut.trans hpow)⟩
  · intro n hn m hm he
    obtain ⟨b,_,hbn⟩ := mem_image.mp (mem_inter.mp hn).2
    obtain ⟨b',_,hbm⟩ := mem_image.mp (mem_inter.mp hm).2
    change b+r=n at hbn
    change b'+r=m at hbm
    change n-r=m-r at he
    omega

theorem moving_intersection {X k q r : ℕ} {α : ℝ} (hα : 0≤α) (hqr : q<r)
    (hq : rightBlockSupport (leftScale X q) k ⊆ rightRoughChens (leftScale X q) α)
    (hr : rightBlockSupport (leftScale X r) k ⊆ rightRoughChens (leftScale X r) α) :
    (targets X k q ∩ targets X k r).card ≤ (roughFour (leftScale X r) α (r-q)).card :=
  translated_intersection (P:=fun s => rightBlockSupport (leftScale X s) k) hα hqr hq hr

private theorem common_scale {X N : ℕ} (hn : 1≤Real.log (N:ℝ)) (hNX : N≤X)
    (hsq : X≤N^2) {K : ℝ} (hK : 0≤K) :
    K*(N:ℝ)*logLogScale N^2/Real.log (N:ℝ)^4 ≤
    (10000*K)*(X:ℝ)*logLogScale X^2/scaleLog X^4 := by
  have hnp : (0:ℝ)<N := by
    by_contra! hzero
    have he : (N:ℝ)=0 := le_antisymm hzero (Nat.cast_nonneg _)
    rw [he,Real.log_zero] at hn
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) hn
  have hxp := hnp.trans_le (Nat.cast_le.mpr hNX)
  have hlogs := Real.log_le_log hnp (Nat.cast_le.mpr hNX)
  have hhigh := Real.log_le_log hxp (show (X:ℝ)≤(N:ℝ)^2 by exact_mod_cast hsq)
  rw [Real.log_pow] at hhigh
  norm_num at hhigh
  have hscale : scaleLog X≤10*Real.log (N:ℝ) := by
    linarith only [ChenSeventeenProgressions.scaleLog_le_five_log (hn.trans hlogs), hhigh]
  have hll : logLogScale N ≤ logLogScale X := by
    unfold logLogScale
    exact add_le_add le_rfl (Real.log_le_log (by linarith) (add_le_add hlogs le_rfl))
  have hnum : K*(N:ℝ)*logLogScale N^2 ≤ K*(X:ℝ)*logLogScale X^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNX) hK)
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_logLogScale N)) hll 2)
      (sq_nonneg _) (mul_nonneg hK hxp.le)
  calc
    _ ≤ K*(X:ℝ)*logLogScale X^2/Real.log (N:ℝ)^4 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = (10000*K)*(X:ℝ)*logLogScale X^2/(10*Real.log (N:ℝ))^4 := by
      rw [mul_pow]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos (scale_log_pos X) 4)
      (pow_le_pow_left₀ (scale_log_pos X).le hscale 4)

/-- One may select a different left sample for each right endpoint and keep
only a specified target progression. The common cutoff does not depend on these choices. -/
theorem pooled_rows {α c : ℝ} (hα : 0<α) (hc : 0<c) :
    ∃ K : ℝ, 0<K ∧ ∃ X₀ : ℕ, ∀ X≥X₀, ∀ (F : Finset ℕ) (P : ℕ → Finset ℕ) (U : Finset ℕ),
      (∀ q∈F, q≤X ∧ q%6=5 ∧ P q ⊆ rightRoughChens (leftScale X q) α ∧
        translates P q ⊆ U ∧ c*(X:ℝ)/scaleLog X^2 ≤ ((translates P q).card:ℝ)) →
      c*(F.card:ℝ)*(X:ℝ)/(scaleLog X^2+K*(F.card:ℝ)*logLogScale X^2)
        ≤ (U.card:ℝ) := by
  obtain ⟨K,hK,hOverlap⟩ := eventually_card_roughFour_le_log_four hα
  obtain ⟨T₂,hBound⟩ := eventually_atTop.mp hOverlap
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨T₃,hLogs⟩ := eventually_atTop.mp (hLog.eventually_ge_atTop 1)
  let K' := 10000*K
  have hK' : 0<K' := by dsimp [K']; positivity
  refine ⟨K'/c,div_pos hK' hc, 2*(T₂+T₃)+10,?_⟩
  intro X hX F P U hrows
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  let S := translates P
  let L := scaleLog X
  let W := logLogScale X
  have hL : 0<L := scale_log_pos X
  have hW : 0<W := zero_lt_one.trans_le (one_le_logLogScale X)
  have hpair {q r : ℕ} (hq : q∈F) (hr : r∈F) (hqr : q<r) :
      ((S q∩S r).card:ℝ)≤K'*(X:ℝ)*W^2/L^4 := by
    let N := leftScale X r
    have hrX := (hrows r hr).1
    have hs : T₂≤N ∧ T₃≤N ∧ N≤X ∧ X≤3*N ∧ 3≤N ∧ X≤2*N+1 := by
      dsimp only [N,leftScale]; omega
    have hsquare : X≤N^2 := by nlinarith only [hs.2.2.2.2.1,hs.2.2.2.2.2]
    have hq6 := (hrows q hq).2.1
    have hr6 := (hrows r hr).2.1
    have h6 : 6∣r-q := Nat.dvd_of_mod_eq_zero (by omega)
    have hlocal := hBound N hs.1 (r-q) (Nat.sub_pos_of_lt hqr) h6 (by omega)
    exact (Nat.cast_le.mpr (translated_intersection hα.le hqr (hrows q hq).2.2.1 (hrows r hr).2.2.1)).trans
      (hlocal.trans (common_scale (hLogs N hs.2.1) hs.2.2.1 hsquare hK.le))
  have hall : ∀ q∈F, ∀ r∈F, q≠r → ((S q∩S r).card:ℝ)≤K'*(X:ℝ)*W^2/L^4 := by
    intro q hq r hr hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hpair hq hr h
    · simpa only [inter_comm] using hpair hr hq h
  have hcauchy := finite_family_bound F S (A:=c*(X:ℝ)/L^2)
    (B:=K'*(X:ℝ)*W^2/L^4) (by positivity) (by positivity)
    (fun q hq => (hrows q hq).2.2.2.2) hall
  have hU : F.biUnion S ⊆ U := by
    intro n hn
    obtain ⟨q,hq,hqhit⟩ := mem_biUnion.mp hn
    exact (hrows q hq).2.2.2.1 hqhit
  have hf : 0≤(F.card:ℝ) := Nat.cast_nonneg _
  have hcoef : 0≤c*(X:ℝ)/L^2+(F.card:ℝ)*(K'*(X:ℝ)*W^2/L^4) := by positivity
  have hs := hcauchy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hU)) hcoef)
  change c*(F.card:ℝ)*(X:ℝ)/(L^2+K'/c*(F.card:ℝ)*W^2) ≤ _
  apply (div_le_iff₀ (show 0<L^2+K'/c*(F.card:ℝ)*W^2 by positivity)).mpr
  apply le_of_mul_le_mul_right (a:=c*(X:ℝ)/L^4) _ (by positivity)
  convert hs using 1 <;> field_simp [hL.ne',hc.ne']

/-- The right inventory may vary arbitrarily with the scale. -/
theorem distinct_targets :
    ∃ c K : ℝ, 0<c ∧ 0<K ∧ ∃ X₀ : ℕ, ∀ X≥X₀, ∀ F⊆inventory X,
      c*(F.card:ℝ)*(X:ℝ)/(scaleLog X^2+K*(F.card:ℝ)*logLogScale X^2)
        ≤ ((RightWindowHits X).card:ℝ) := by
  obtain ⟨k,hα,c,hc,T₁,hFamily⟩ := genuine_moving_family
  obtain ⟨K,hK,T₂,hPool⟩ := pooled_rows hα hc
  refine ⟨c,K,hc,hK,max T₁ T₂,?_⟩
  intro X hX F hF
  apply hPool X ((le_max_right ..).trans hX) F (fun s => rightBlockSupport (leftScale X s) k)
  intro q hq
  obtain ⟨hs,hqr⟩ := mem_filter.mp (hF hq)
  have hqX := Nat.le_of_lt_succ (mem_range.mp hs)
  exact ⟨hqX,hqr.1,hFamily X ((le_max_left ..).trans hX) q hqX hqr⟩

#print axioms moving_intersection
#print axioms pooled_rows
#print axioms distinct_targets

end
end Chen39RightInventoryGrowth
