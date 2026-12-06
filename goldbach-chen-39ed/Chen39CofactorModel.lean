import Chen39SeparatedCofactor
import Chen39SignedFourier

/-! The actual calibrated left Chen sieve against the separated,
    nonnegative right arithmetic function in the middle-cofactor reduction. -/

namespace Chen39CofactorModel

open Finset Filter Sol39Chen ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open Chen39SignedFourier Chen39SeparatedCofactor
open scoped Classical Topology
open private ChenPrescribedProgressions.range_pair_comm ChenPrescribedProgressions.l2_conv_bound
  ChenPrescribedProgressions.mask from Conjectures.Goldbach.ChenPrescribedProgressions
open private Chen39SignedFourier.card_abs_le_of_l2 from Chen39SignedFourier
open private ChenRoughQuantitativeBox39.masked_rough_logarithmic_block from ChenRoughQuantitativeBox39
open private ChenPowerRows.scale ChenPowerRows.scale_tendsto from ChenPowerRows
noncomputable section

abbrev box (X : ℕ) := 3 * X / 5

def limitError (N : ℕ) (κ : ℝ) : ℝ := (4 * blockLog N ^ 4) * (N : ℝ) ^ (1 - κ / 2)

def modelValue (X z n : ℕ) (β : ℝ) (m v : ℕ → ℝ) : ℝ :=
  pairValue n (fun p => m p - v p) (rightFactor X z β)

structure Calibrated (N : ℕ) (β κ c J : ℝ) (ν m u v : ℕ → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ ν t ∧ 0 ≤ m t ∧ 0 ≤ v t
  support : ∀ t, ν t ≠ 0 → 3 < t ∧ IsChen t ∧
    Clean (ChenRoughQuantitativeBox39.roughCutoff N β) t ∧
    Clean (ChenRoughQuantitativeBox39.roughCutoff N β) (t + 2)
  pointwise : ∀ t, m t + u t - v t ≤ ν t
  outside : ∀ t, t ∉ Ioc N (2 * N) → u t = 0 ∧ ν t = 0 ∧ m t = 0
  fourier : FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ))
  bounded : ∀ t, ν t ≤ blockLog N
  rows : ∀ d a b T : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
    Nat.Coprime (a * (a + 2) * b * (b + 2)) d → 5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) →
    T % 6 = 4 → T % d = (a + b) % d →
    c * blockLog N ^ 2 * (((3 * N : ℕ) : ℝ) / d) / (J * Chen39NextPositive.scaleLog N) ^ 4 +
      pairValue T (ChenPrescribedProgressions.mask d a v) (ChenPrescribedProgressions.mask d b ν) +
      pairValue T (ChenPrescribedProgressions.mask d b v) (ChenPrescribedProgressions.mask d a m) ≤
      pairValue T (ChenPrescribedProgressions.mask d a m) (ChenPrescribedProgressions.mask d b m)

theorem actual_calibrations :
    ∃ β κ c J : ℝ, 0 < β ∧ β < 1 / 262144 ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ J ∧
      ∀ᶠ N : ℕ in atTop, ∃ ν m u v, Calibrated N β κ c J ν m u v := by
  obtain ⟨β, κ, c, J, hβ, hβ', hκ, hκ', hc, hJ, h⟩ :=
    ChenRoughQuantitativeBox39.masked_rough_logarithmic_block
  refine ⟨β, κ, c, J, hβ, hβ', hκ, hκ', hc, hJ, ?_⟩
  filter_upwards [h 1 zero_lt_one] with N hN
  obtain ⟨ν, m, u, v, hpos, hs, hp, ho, _, hf, hb, hr⟩ := hN
  exact ⟨ν, m, u, v, hpos, hs, hp, ho, hf, hb, hr⟩

theorem right_nonnegative (X z q : ℕ) (β : ℝ) : 0 ≤ rightFactor X z β q := by
  unfold rightFactor
  split_ifs
  · exact (weight_range (le_refl q) _ _).1
  · exact le_rfl

theorem right_bounded {X q : ℕ} (hN : 8 ≤ box X) (z : ℕ) (β : ℝ)
    (hq : q ∈ Ioc (box X) (2 * box X)) : rightFactor X z β q ≤ 4 * blockLog (box X) ^ 4 := by
  unfold rightFactor
  split_ifs
  · have hm : q ≤ 3 * box X - 8 := by have := (mem_Ioc.mp hq).2; omega
    have hh := (weight_range hm (Chen39CofactorLowerTail.subpowerCut X)
      (ChenHighBandAsymptotic.highCut X (Chen39CofactorLowerTail.subpowerCut X))).2
    rw [Nat.sub_add_cancel (by omega : 8 ≤ 3 * box X)] at hh
    exact hh
  · positivity

theorem weighted_true_upper {X z n : ℕ} {β κ c J : ℝ} {ν m u v : ℕ → ℝ}
    (h : Calibrated (box X) β κ c J ν m u v) :
    modelValue X z n β m v + pairValue n u (rightFactor X z β) ≤
      blockLog (box X) * convolution X z n β := by
  let N := box X
  let g := rightFactor X z β
  have hcap (p : ℕ) : ν p ≤ blockLog N * leftFactor X β p := by
    by_cases ha : anchor X β p
    · simpa only [leftFactor, ite_eq_left ha, mul_one] using h.bounded p
    · have hz : ν p = 0 := by
        by_contra hν
        obtain ⟨_, hChen, h₀, h₂⟩ := h.support p hν
        have hi : p ∈ Ioc N (2 * N) := by
          by_contra ho
          exact hν (h.outside p ho).2.1
        exact ha ⟨hi, hChen, h₀, h₂⟩
      simp [leftFactor, ha, hz]
  have hc : pairValue n (leftFactor X β) g = convolution X z n β := by
    rw [ChenPrescribedProgressions.range_pair_comm]
    apply sum_congr rfl
    intro q _
    exact mul_comm _ _
  rw [← hc]
  simp only [modelValue, pairValue, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  calc
    _ = (m p + u p - v p) * g (n - p) := by dsimp only [g]; ring
    _ ≤ (blockLog N * leftFactor X β p) * g (n - p) :=
      mul_le_mul_of_nonneg_right ((h.pointwise p).trans (hcap p)) (right_nonnegative ..)
    _ = _ := by ring

def largeErrors (X z : ℕ) (β κ : ℝ) (u : ℕ → ℝ) : Finset ℕ :=
  (range (4 * box X + 1)).filter fun n =>
    limitError (box X) κ ≤ |pairValue n u (rightFactor X z β)|

theorem errors_card {X : ℕ} (hN : 8 ≤ box X) (z : ℕ) {β κ c J : ℝ} {ν m u v : ℕ → ℝ}
    (h : Calibrated (box X) β κ c J ν m u v) :
    ((largeErrors X z β κ u).card : ℝ) ≤ (box X : ℝ) ^ (1 - κ) := by
  let N := box X
  let g := rightFactor X z β
  let M := 4 * blockLog N ^ 4
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr (by dsimp [N]; omega)
  have hL : 0 < blockLog N := Real.log_pos (Nat.one_lt_cast.mpr (by dsimp [N]; omega))
  have hM : 0 < M := by dsimp [M]; positivity
  have hg (q : ℕ) (ho : q ∉ Ioc N (2 * N)) : g q = 0 := by
    have hn : ¬rightSupport X z β q := fun hh => ho hh.1.1
    exact ite_eq_right hn
  have hsum : (∑ q ∈ Ioc N (2 * N), g q ^ 2) ≤ (N : ℝ) * M ^ 2 := calc
    _ ≤ ∑ _q ∈ Ioc N (2 * N), M ^ 2 := sum_le_sum fun q hq =>
      pow_le_pow_left₀ (right_nonnegative X z q β) (right_bounded hN z β hq) 2
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc]; congr 2; omega
  have hL2 := (ChenPrescribedProgressions.l2_conv_bound N u g (Real.rpow_nonneg hx.le _)
    (fun q ho => (h.outside q ho).1) hg h.fourier).trans
      (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  have ht : 0 < limitError N κ := mul_pos hM (Real.rpow_pos_of_pos hx _)
  apply (Chen39SignedFourier.card_abs_le_of_l2 ht hL2).trans
  apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
  have hpow : ((N : ℝ) ^ (1 - κ)) ^ 2 * N =
      (N : ℝ) ^ (1 - κ) * ((N : ℝ) ^ (1 - κ / 2)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast hx.le,
      ← Real.rpow_add hx, ← Real.rpow_add_one hx.ne']
    congr 1
    push_cast
    ring
  change _ ≤ (N : ℝ) ^ (1 - κ) * (M * (N : ℝ) ^ (1 - κ / 2)) ^ 2
  exact le_of_eq (calc
    _ = (((N : ℝ) ^ (1 - κ)) ^ 2 * N) * M ^ 2 := by ring
    _ = _ := by rw [hpow]; ring)

def highFailed (X z : ℕ) (β κ ε : ℝ) (m v : ℕ → ℝ) : Finset ℕ :=
  (ChenPowerRows.window X).filter fun n => ¬HasRepresentation n ∧
    blockLog (box X) * (ε * X / Real.log X ^ 2) + limitError (box X) κ ≤ modelValue X z n β m v

theorem uniform_high_failures {β κ ε : ℝ} (hb : 0 < β) (hb' : β ≤ 2) (hk' : κ ≤ 1)
    (hε : 0 < ε) : ∀ᶠ X : ℕ in atTop, ∀ c J : ℝ, ∀ ν m u v : ℕ → ℝ,
      Calibrated (box X) β κ c J ν m u v → ∀ z,
        ((highFailed X z β κ ε m v).card : ℝ) ≤ (X : ℝ) ^ (1 - κ) := by
  filter_upwards [failure_convolution_small hb hb' hε, eventually_ge_atTop (120 : ℕ)] with X hfail hX
  intro c J ν m u v hw z
  have hN : 8 ≤ box X := by dsimp [box]; omega
  have hL : 0 ≤ blockLog (box X) := Real.log_natCast_nonneg _
  have hsub : highFailed X z β κ ε m v ⊆ largeErrors X z β κ u := by
    intro n hn
    obtain ⟨hwnd, hf, hhi⟩ := mem_filter.mp hn
    obtain ⟨r, _⟩ := mem_filter.mp hwnd
    obtain ⟨hl, hh⟩ := mem_Icc.mp r
    have hupper := mul_le_mul_of_nonneg_left (hfail n (by omega) hh z hf) hL
    have hs := (weighted_true_upper hw (z := z) (n := n)).trans hupper
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp [box]; omega), ?_⟩
    exact le_trans (by linarith only [hs, hhi]) (neg_le_abs (pairValue n u (rightFactor X z β)))
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans ((errors_card hN z hw).trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show box X ≤ X by dsimp [box]; omega))
      (by linarith only [hk'])))

theorem calibrated_high_failures :
    ∃ β κ c J : ℝ, 0 < β ∧ β < 1 / 262144 ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ J ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∃ ν m u v, Calibrated (box X) β κ c J ν m u v ∧
        ∀ z, ((highFailed X z β κ ε m v).card : ℝ) ≤ (X : ℝ) ^ (1 - κ) := by
  obtain ⟨β, κ, c, J, hb, hb', hk, hk', hc, hJ, h⟩ := actual_calibrations
  refine ⟨β, κ, c, J, hb, hb', hk, hk', hc, hJ, ?_⟩
  intro ε hε
  have hbox : Tendsto box atTop atTop := ChenPowerRows.scale_tendsto
  filter_upwards [hbox.eventually h, uniform_high_failures hb (by linarith only [hb'])
    (show κ ≤ 1 by linarith only [hk']) hε] with X hmodel hunif
  obtain ⟨ν, m, u, v, hw⟩ := hmodel
  exact ⟨ν, m, u, v, hw, hunif c J ν m u v hw⟩

def lowModel (X z : ℕ) (β κ ε : ℝ) (m v : ℕ → ℝ) : Finset ℕ :=
  (ChenPowerRows.window X).filter fun n =>
    modelValue X z n β m v < blockLog (box X) * (ε * X / Real.log X ^ 2) + limitError (box X) κ

def ModelLowerTail (z : ℕ → ℕ) (β κ c J ε : ℝ) : Prop :=
  ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T, ∃ ν m u v : ℕ → ℝ,
    Calibrated (box X) β κ c J ν m u v ∧
      ((lowModel X (z X) β κ ε m v).card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

/-- The estimate for high failures is uniform in the chosen calibrated data.
    Thus an existential low-tail estimate may use its own witnesses. -/
theorem frozen_of_model_lower_tail {β κ c J ε : ℝ} {z : ℕ → ℕ}
    (hb : 0 < β) (hb' : β ≤ 2) (hk : 0 < κ) (hk' : κ < 1) (hε : 0 < ε)
    (h : ModelLowerTail z β κ c J ε) : FrozenRightBound := by
  obtain ⟨η, C, hη, hC, T, hT⟩ := h
  obtain ⟨U, hU⟩ := eventually_atTop.mp (uniform_high_failures hb hb' hk'.le hε)
  let δ := min κ η
  have hδκ : δ ≤ κ := min_le_left ..
  have hδη : δ ≤ η := min_le_right ..
  refine ⟨δ, C + 1, lt_min hk hη, hδκ.trans_lt hk', by positivity, max 1 (max T U), ?_⟩
  intro X hX
  have hTU := (le_max_right 1 (max T U)).trans hX
  obtain ⟨ν, m, u, v, hw, hlow⟩ := hT X ((le_max_left ..).trans hTU)
  have hhigh := hU X ((le_max_right ..).trans hTU) c J ν m u v hw (z X)
  let L := lowModel X (z X) β κ ε m v
  let H := highFailed X (z X) β κ ε m v
  have hsub : ((Icc (X + X / 2 + 1) (2 * X)).filter
      (fun n => n % 6 = 4 ∧ ¬HasRepresentation n)) ⊆ L ∪ H := by
    intro n hn
    obtain ⟨hr, hm, hf⟩ := mem_filter.mp hn
    have hwnd : n ∈ ChenPowerRows.window X := mem_filter.mpr ⟨hr, hm⟩
    by_cases hl : modelValue X (z X) n β m v <
        blockLog (box X) * (ε * X / Real.log X ^ 2) + limitError (box X) κ
    · exact mem_union_left _ (mem_filter.mpr ⟨hwnd, hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hwnd, hf, le_of_not_gt hl⟩)
  have hn := (card_le_card hsub).trans (card_union_le L H)
  apply (Nat.cast_le.mpr hn).trans
  rw [Nat.cast_add]
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr ((le_max_left ..).trans hX)
  have hηpow := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left hδη 1)
  have hκpow := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left hδκ 1)
  exact (add_le_add (hlow.trans (mul_le_mul_of_nonneg_left hηpow hC.le)) (hhigh.trans hκpow)).trans_eq (by ring)

#print axioms actual_calibrations
#print axioms weighted_true_upper
#print axioms errors_card
#print axioms calibrated_high_failures
#print axioms frozen_of_model_lower_tail

end
end Chen39CofactorModel
