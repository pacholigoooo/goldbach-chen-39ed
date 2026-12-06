import Chen39PhysicalLogMoment
import Chen39MobiusLogMoments
import Chen39SemiprimePhysicalLimit

namespace Chen39ActualSecondMoment

open Finset Filter Chen39ScaledPrimeBands Chen39PhysicalLogMoment Chen39MobiusLogMoments
open private Chen39MobiusLogMoments.two_raw from Chen39MobiusLogMoments
open private Chen39SemiprimePhysicalLimit.clear_middle from Chen39SemiprimePhysicalLimit
open scoped Classical Topology
noncomputable section

private theorem two_value {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (h : r ≠ s) :
    moment 2 (r*s)=2*weight (r,s)/Real.log ((r*s:ℕ):ℝ)^2 := by
  rw [moment,Chen39MobiusLogMoments.two_raw hr hs h (by decide)]
  unfold weight
  congr 1
  ring

private theorem bounds {a b : ℝ} (hb : b<1/2) (sets : ℕ→Finset (ℕ×ℕ))
    (hsets : ∀ X, sets X ⊆ stock X a b) :
    ∀ᶠ X : ℕ in atTop,
      let L := Real.log (X:ℝ)
      let e := 1-Real.log 2/L
      let S := sets X
      let W := ∑ z∈S,weight z
      let J := ∑ z∈S,moment 2 (z.1*z.2)
      2/L^2*W≤J ∧ J≤2/(e*L)^2*W := by
  filter_upwards [Chen39SemiprimePhysicalLimit.clear_middle hb,eventually_ge_atTop (120:ℕ)]
    with X hmid hX
  let L := Real.log (X:ℝ)
  let e := 1-Real.log 2/L
  have hx : (2:ℝ)<X := by exact_mod_cast (show 2<X by omega)
  have hx₂ : Real.log 2<L := Real.log_lt_log (by norm_num) hx
  have hL : 0<L := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans hx₂
  have he : e*L=L-Real.log 2 := by dsimp only [e]; field_simp
  have hel : 0<e*L := by rw [he]; linarith
  let S := sets X
  have point (z : ℕ×ℕ) (hz : z∈S) :
      2/L^2*weight z ≤ moment 2 (z.1*z.2) ∧ moment 2 (z.1*z.2)≤2/(e*L)^2*weight z := by
    obtain ⟨hbox,hlo,hhi⟩ := mem_filter.mp (hsets X hz)
    obtain ⟨hR,hS⟩ := mem_product.mp hbox
    obtain ⟨hr,_,hrb⟩ := (mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
      (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp hR
    have hs := (Nat.mem_primesLE.mp hS).2
    have htw : X<2*(z.1*z.2) := by omega
    have htw' : (X:ℝ)<2*((z.1:ℝ)*z.2) := by exact_mod_cast htw
    have hrs : z.1<z.2 := by
      by_contra! hh
      have hg := mul_le_mul hrb ((Nat.cast_le.mpr hh).trans hrb) (Nat.cast_nonneg z.2)
        (Real.rpow_nonneg (Nat.cast_nonneg X) b)
      linarith only [hg,hmid,htw']
    let P := ((z.1*z.2:ℕ):ℝ)
    have hP : 0<P := Nat.cast_pos.mpr (mul_pos hr.pos hs.pos)
    have hloghigh : Real.log P≤L := Real.log_le_log hP
      (Nat.cast_le.mpr (hhi.trans (by omega : 7*X/8+6≤X)))
    have hloglow : e*L≤Real.log P := by
      have hh := Real.log_le_log (by linarith only [hx] : (0:ℝ)<X)
        (show (X:ℝ)≤2*P by dsimp only [P]; exact_mod_cast htw.le)
      rw [Real.log_mul (by norm_num) hP.ne'] at hh
      rw [he]
      dsimp only [L]
      linarith only [hh]
    have hp := hel.trans_le hloglow
    have hw : 0≤2*weight z := mul_nonneg (by norm_num)
      (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
    rw [two_value hr hs hrs.ne]
    constructor
    · calc _ = 2*weight z/L^2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_left hw (sq_pos_of_pos hp)
          (pow_le_pow_left₀ hp.le hloghigh 2)
    · calc _ ≤ 2*weight z/(e*L)^2 := div_le_div_of_nonneg_left hw (sq_pos_of_pos hel)
            (pow_le_pow_left₀ hel.le hloglow 2)
        _ = _ := by ring
  change 2/L^2*(∑ z∈S,weight z) ≤ _ ∧ _ ≤ 2/(e*L)^2*(∑ z∈S,weight z)
  rw [mul_sum,mul_sum]
  exact ⟨sum_le_sum (fun z hz => (point z hz).1),sum_le_sum (fun z hz => (point z hz).2)⟩

theorem second_moment_of_weight {a b C : ℝ} (hb : b<1/2) (sets : ℕ→Finset (ℕ×ℕ))
    (hsets : ∀ X, sets X ⊆ stock X a b)
    (hM : Tendsto (fun X : ℕ => (∑ z∈sets X,weight z)/((X:ℝ)*Real.log X)) atTop (𝓝 C)) :
    Tendsto (fun X : ℕ => (∑ z∈sets X,moment 2 (z.1*z.2))*Real.log X/X)
      atTop (𝓝 (2*C)) := by
  let L (X : ℕ) := Real.log (X:ℝ)
  let W (X : ℕ) := ∑ z∈sets X,weight z
  let J (X : ℕ) := ∑ z∈sets X,moment 2 (z.1*z.2)
  let e (X : ℕ) := 1-Real.log 2/L X
  have hlow : Tendsto (fun X : ℕ => 2*(W X/((X:ℝ)*L X))) atTop (𝓝 (2*C)) :=
    (tendsto_const_nhds (x:=(2:ℝ))).mul hM
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hinv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp hg
  have hd : Tendsto e atTop (𝓝 1) := by
    simpa only [e,L,div_eq_mul_inv,mul_zero,sub_zero,Function.comp_apply] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=Real.log 2)).mul hinv)
  have hhi : Tendsto (fun X : ℕ => 2*(W X/((X:ℝ)*L X))/(e X)^2) atTop (𝓝 (2*C)) := by
    simpa only [Pi.div_def,one_pow,div_one] using hlow.div (hd.pow 2) (by norm_num)
  have both : ∀ᶠ X : ℕ in atTop,
      2*(W X/((X:ℝ)*L X)) ≤ J X*L X/X ∧ J X*L X/X ≤ 2*(W X/((X:ℝ)*L X))/(e X)^2 := by
    filter_upwards [bounds hb sets hsets,eventually_ge_atTop (120:ℕ)] with X h hX
    have hx : (2:ℝ)<X := by exact_mod_cast (show 2<X by omega)
    have hL : 0<L X := Real.log_pos (by linarith only [hx])
    have he : 0<e X := sub_pos.mpr ((div_lt_one hL).mpr (Real.log_lt_log (by norm_num) hx))
    have hx₀ : (0:ℝ)<X := by linarith only [hx]
    change 2/(L X)^2*W X≤J X ∧ J X≤2/(e X*L X)^2*W X at h
    constructor
    · calc _ = (2/(L X)^2*W X)*L X/X := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.1 hL.le) hx₀.le
    · calc _ ≤ (2/(e X*L X)^2*W X)*L X/X :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.2 hL.le) hx₀.le
        _ = _ := by field_simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi
    (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)

/-- The second Möbius logarithmic moment on true, sorted semiprimes in the
exact physical window. The constant relative to the prime count is 2(b-a). -/
theorem second_moment_limit {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1/2) :
    Tendsto (fun X : ℕ => (∑ z∈stock X a b,moment 2 (z.1*z.2))*Real.log X/X)
      atTop (𝓝 ((b-a)/12)) := by
  convert second_moment_of_weight hb _ (fun _ => Subset.rfl) (physical_weight_limit ha hab
    (show b<1 by linarith)) using 1
  ring_nf

#print axioms second_moment_limit

end
end Chen39ActualSecondMoment
