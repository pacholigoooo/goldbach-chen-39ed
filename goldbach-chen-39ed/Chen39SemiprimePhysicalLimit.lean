import Chen39SemiprimePhysical
import Chen39SemiprimeLower

namespace Chen39SemiprimePhysicalLimit

open Finset Filter Chen39ScaledPrimeBands Chen39SemiprimeWeight Chen39SemiprimeInventory
open Chen39SwitchedPrimeInterval Chen39SemiprimePhysical Chen39SemiprimeLower
open private Chen39SemiprimeInventory.lower_half Chen39SemiprimeInventory.upper_le
  from Chen39SemiprimeInventory
open private Chen39SemiprimePhysical.sorted_unique from Chen39SemiprimePhysical
open scoped Topology Classical
noncomputable section

private theorem clear_middle {t : ℝ} (ht : t<1/2) :
    ∀ᶠ X : ℕ in atTop, 2*((X:ℝ)^t*(X:ℝ)^t) ≤ X := by
  have hs : 0<1-(t+t) := by linarith
  have hg := (tendsto_rpow_atTop hs).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),hg.eventually_ge_atTop 2] with X hx h
  have hx₀ : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  change 2≤(X:ℝ)^(1-(t+t)) at h
  rw [← Real.rpow_add hx₀]
  calc _ ≤ (X:ℝ)^(1-(t+t))*(X:ℝ)^(t+t) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx₀.le _)
    _ = _ := by rw [← Real.rpow_add hx₀,sub_add_cancel,Real.rpow_one]

private theorem unshifted_to_sorted {a t b : ℝ} (ht : t<1/2) (htb : t≤b) :
    ∀ᶠ X : ℕ in atTop, (inventory X a t).card ≤ (sorted X a b).card+12 := by
  filter_upwards [clear_middle ht,eventually_ge_atTop (480:ℕ)] with X hmid hx
  let S := inventory X a t
  let good (z : ℕ × ℕ) := 5*X/6+6<z.1*z.2
  have hpart := card_filter_add_card_filter_not (s:=S) good
  have hdata (z : ℕ × ℕ) (hz : z∈S) :
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ (X:ℝ)^a<z.1 ∧ (z.1:ℝ)≤(X:ℝ)^t := by
    obtain ⟨hmem,hL,_⟩ := mem_filter.mp hz
    obtain ⟨hr,hs⟩ := mem_product.mp hmem
    obtain ⟨hrp,hra,hrt⟩ := (mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
      (Real.rpow_nonneg (Nat.cast_nonneg X) t)).mp hr
    refine ⟨hrp,(Nat.mem_primesLE.mp hs).2,?_,hra,hrt⟩
    by_contra! hn
    have hs' : (z.2:ℝ)≤(X:ℝ)^t := (Nat.cast_le.mpr hn.le).trans hrt
    have hprod := mul_le_mul hrt hs' (Nat.cast_nonneg z.2) (Real.rpow_nonneg (Nat.cast_nonneg X) t)
    have hlow : (lower X:ℝ)<(z.1:ℝ)*z.2 := by exact_mod_cast hL
    linarith only [hprod,hmid,Chen39SemiprimeInventory.lower_half hx,hlow]
  have hgood : S.filter good ⊆ sorted X a b := by
    intro z hz
    obtain ⟨hS,hL⟩ := mem_filter.mp hz
    obtain ⟨hbox,_,hU⟩ := mem_filter.mp hS
    obtain ⟨hrp,hsp,hord,hra,hrt⟩ := hdata z hS
    have hrX := (Nat.le_mul_of_pos_right z.1 hsp.pos).trans
      (hU.trans (Chen39SemiprimeInventory.upper_le X))
    have hU' : upper X≤7*X/8+6 := by unfold upper; omega
    have hx₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hrX,hrp⟩,(mem_product.mp hbox).2⟩,
      hord,hra.le,hrt.trans (Real.rpow_le_rpow_of_exponent_le hx₁ htb),hL,hU.trans hU'⟩
  have hbad : (S.filter fun z => ¬good z).card ≤ (Ioc (lower X) (lower X+12)).card := by
    apply card_le_card_of_injOn (fun z => z.1*z.2)
    · intro z hz
      obtain ⟨hS,hn⟩ := mem_filter.mp hz
      have hlow : 5*X/6+6 ≤ lower X+12 := by unfold lower; omega
      exact mem_Ioc.mpr ⟨(mem_filter.mp hS).2.1,(le_of_not_gt hn).trans hlow⟩
    · rintro ⟨r,s⟩ hz ⟨u,v⟩ hw he
      obtain ⟨hr,hs,hrs,_,_⟩ := hdata _ (mem_filter.mp hz).1
      obtain ⟨hu,hv,huv,_,_⟩ := hdata _ (mem_filter.mp hw).1
      exact Chen39SemiprimePhysical.sorted_unique hr hs hu hv hrs huv he
  have hB : (S.filter fun z => ¬good z).card ≤ 12 := by simpa using hbad
  exact hpart ▸ Nat.add_le_add (card_le_card hgood) hB

private theorem contract {a b ε : ℝ} (ha : 0<a) (hab : a<b) (hb : b<1) (hε : 0<ε) :
    ∃ t : ℝ, t<b ∧ a<t ∧ (Real.log (b/a)+Real.log ((1-a)/(1-b)))/24-ε ≤
      (Real.log (t/a)+Real.log ((1-a)/(1-t)))/24 := by
  let f := fun t : ℝ => (Real.log (t/a)+Real.log ((1-a)/(1-t)))/24
  have hba := (div_pos (ha.trans hab) ha).ne'
  have hden := (sub_pos.mpr hb).ne'
  have hab' := (div_pos (show 0<1-a by linarith) (sub_pos.mpr hb)).ne'
  have hf : ContinuousAt f b := by
    dsimp only [f]
    fun_prop (disch := first | exact hba | exact hab' | exact hden | exact ha.ne' | positivity)
  have h := (frequently_lt_nhds b).and_eventually
    ((eventually_gt_nhds hab).and (hf.tendsto.eventually_const_lt (show f b-ε<f b by linarith)))
  obtain ⟨t,ht,ht₀,hf'⟩ := h.exists
  exact ⟨t,ht,ht₀,hf'.le⟩

theorem sorted_band_lower {a b ε : ℝ} (ha : 0<a) (hab : a<b) (hb : b≤1/2) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ((Real.log (b/a)+Real.log ((1-a)/(1-b)))/24-ε)*(X:ℝ)/Real.log X ≤
      ((sorted X a b).card:ℝ) := by
  let δ := ε/3
  have hδ : 0<δ := div_pos hε (by norm_num)
  obtain ⟨t,ht,ht₀,htC⟩ := contract ha hab (by linarith) hδ
  have hsmall := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0<δ/12 by positivity)
  filter_upwards [band_lower ha ht₀ (show t<1 by linarith) hδ,hsmall,
    unshifted_to_sorted (a:=a) (ht.trans_le hb) ht.le,eventually_ge_atTop (2:ℕ)] with X hraw hL hc hx
  have hx₁ : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hlog := Real.log_pos hx₁
  have hx₀ : (0:ℝ) ≤ X := Nat.cast_nonneg X
  have hL' : Real.log (X:ℝ) ≤ δ/12*(X:ℝ) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg hlog.le,
      abs_of_nonneg hx₀] using hL
  have h12 : (12:ℝ)≤δ*(X:ℝ)/Real.log X := (le_div_iff₀ hlog).mpr (by nlinarith only [hL'])
  have hc' : ((inventory X a t).card:ℝ) ≤ ((sorted X a b).card:ℝ)+12 := by exact_mod_cast hc
  have hfactor : (Real.log (b/a)+Real.log ((1-a)/(1-b)))/24-ε+δ ≤
      (Real.log (t/a)+Real.log ((1-a)/(1-t)))/24-δ := by
    dsimp only [δ] at htC ⊢
    linarith only [htC]
  have H := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor hx₀) hlog.le).trans
    (hraw.trans hc')
  rw [add_mul,add_div] at H
  linarith only [h12,H]

/-- The exact leading constant for sorted, unweighted, actual prime pairs on
the closed smaller-factor band in the shifted window of the task. -/
theorem sorted_band_limit {a b : ℝ} (ha : 0<a) (hab : a<b) (hb : b≤1/2) :
    Tendsto (fun X : ℕ => ((sorted X a b).card:ℝ)*Real.log X/X) atTop
      (𝓝 ((Real.log (b/a)+Real.log ((1-a)/(1-b)))/24)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [sorted_band_upper ha hab.le (by linarith : b<1) (half_pos hε),
    sorted_band_lower ha hab hb (half_pos hε),eventually_ge_atTop (2:ℕ)] with X hhi hlo hx
  have hx₁ : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hx₀ := zero_lt_one.trans hx₁
  have hlog := Real.log_pos hx₁
  have H := (le_div_iff₀ hx₀).mpr ((div_le_iff₀ hlog).mp hlo)
  have H' := (div_le_iff₀ hx₀).mpr ((le_div_iff₀ hlog).mp hhi)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [H,H',hε]

#print axioms sorted_band_lower
#print axioms sorted_band_limit

end
end Chen39SemiprimePhysicalLimit
