import Conjectures.Goldbach.ChenPrescribedProgressions
import Chen39NextPositive

/-!
The logarithmic construction combines the masked block in
Conjectures.Goldbach.ChenPrescribedProgressions (Goldbach snapshot
699543eacb362c94bdbd646993d3e2e702ee1109) with the two-logarithm
mass estimates in Chen39NextPositive. The upstream proof is Apache-2.0.
-/

namespace ChenSeventeenProgressions

open Finset Filter
open ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open Chen39NextPositive
open scoped BigOperators Classical Topology

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.physical_presieve_mod
  ChenPrescribedProgressions.model_pair_lower_mod ChenPrescribedProgressions.square_density_mod
  ChenPrescribedProgressions.small_cut_mod_bound ChenPrescribedProgressions.coprime_of_prod
  ChenPrescribedProgressions.density_nonneg ChenPrescribedProgressions.debit_pair_mod
  ChenPrescribedProgressions.ind_nonneg ChenPrescribedProgressions.errorWeight_nonneg
  ChenPrescribedProgressions.tendsto_triple_nat
  ChenPrescribedProgressions.affine_admissible ChenPrescribedProgressions.admissible
  ChenPrescribedProgressions.pair_margin_mod ChenPrescribedProgressions.density_le_affine
  ChenPrescribedProgressions.lower_sieve_pair_asym ChenPrescribedProgressions.l2_conv_bound
  ChenPrescribedProgressions.fourier_mask from Conjectures.Goldbach.ChenPrescribedProgressions
open ChenPrescribedProgressions

open private Chen39NextPositive.convolution_as_pairs Chen39NextPositive.scale_log_le_three_block_log
  Chen39NextPositive.eventually_scale_ratio_ge from Chen39NextPositive

set_option maxHeartbeats 800000 in
private theorem masked_logarithmic_block :
    ∃ κ c J G : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ J ∧ 0 < G ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
        ∃ ν m u v : ℕ → ℝ,
          (∀ n, 0 ≤ ν n ∧ 0 ≤ m n ∧ 0 ≤ v n) ∧
          (∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n) ∧
          (∀ n, m n + u n - v n ≤ ν n) ∧
          (∀ n, n ∉ Ioc N (2 * N) → u n = 0 ∧ ν n = 0 ∧ m n = 0) ∧
          (∀ n ∈ Ioc N (2 * N), |u n| ≤ (N : ℝ) ^ e ∧ |ν n + m n| ≤ (N : ℝ) ^ e) ∧
          FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
          (∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
          (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N ∧
          ∀ d a b T : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
            Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
            5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) →
            T % 6 = 4 → T % d = (a + b) % d →
            c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) /
                (J * scaleLog N) ^ 4 +
              pairValue T (ChenPrescribedProgressions.mask d a v) (ChenPrescribedProgressions.mask d b ν) +
              pairValue T (ChenPrescribedProgressions.mask d b v) (ChenPrescribedProgressions.mask d a m) ≤
              pairValue T (ChenPrescribedProgressions.mask d a m) (ChenPrescribedProgressions.mask d b m) := by
  obtain ⟨c₀, η, τ, K, hc₀, hη, hη', hτ, hτ', hpositive⟩ := positive_parameters
  obtain ⟨Cw, c, hCw, hc, hwindows⟩ := physical_block
  obtain ⟨C₀, D, hC₀, hphys⟩ := ChenPrescribedProgressions.physical_presieve_mod 2
  obtain ⟨U, s, hU, hmeans⟩ := mean_parameters
  let σ := τ / 32
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσ' : σ ≤ 1 / 32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ, hκ, hκ', hmedium⟩ := medium_fourier hσ hσ'
  let b := D + 3
  let A := U + Cw
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCw, hU]
  let j := min (κ / 4) (min (η / 16) (τ / 16))
  have hj : 0 < j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨q, rank⟩ := (choose_rank hc hCw hc₀ (show 0 < 2 * C₀ by positivity) hA hj b s D).exists
  obtain ⟨hq, hθ, hθloss, hθ₁, hα, hα', hℓ, hℓγ, hℓj, hC, hδ, hδ', hbudget⟩ := rank
  let θ := rankTheta q
  let α := rankAlpha q
  let ℓ := rankExtent b q
  let C := A * (q : ℝ) ^ s
  let G := 5 * C ^ 3
  let a₀ := c₀ * α ^ 2
  let δ := rankError Cw c q
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hG : 0 < G := by dsimp only [G]; positivity
  have ha : 0 < a₀ := mul_pos hc₀ (sq_pos_of_pos hα)
  have hα₁ : α ≤ 1 := by change 2 * α < 1 / 262144 at hα'; linarith only [hα']
  have hℓκ : ℓ < κ / 4 := hℓj.trans_le (min_le_left ..)
  have hℓη : ℓ < η / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hℓτ : ℓ < τ / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_right ..))
  let ρ := min (α / 2) (min (η / 32) (τ / 32))
  have hρ : 0 < ρ := lt_min (half_pos hα) (lt_min (by positivity) (by positivity))
  have hρα : ρ < α := (min_le_left ..).trans_lt (half_lt_self hα)
  have hρη : ρ ≤ η / 32 := (min_le_right ..).trans (min_le_left ..)
  have hρτ : ρ ≤ τ / 32 := (min_le_right ..).trans (min_le_right ..)
  have hρ' : ρ ≤ 1 / 32 := by linarith only [hρη, hη']
  obtain ⟨W₀, hcore⟩ := hwindows hq hθloss hθ₁
  let W := max W₀ K
  have hW : W₀ ≤ W := le_max_left ..
  have hWK : K ≤ W := le_max_right ..
  have hinc : U * (q : ℝ) ^ s ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw ≤ C :=
    (le_add_of_nonneg_left (zero_le_one.trans hU)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q := q) (b := b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k, hk, hk', hrows⟩ := fourier_rows (q := q) (b := b) (η := η) (τ := τ) hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hγ : 0 < arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q ≤ 1 / 128 := by
    unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q ≤ 1 / 32 := by linarith only [hα']
  obtain ⟨v, hv, hv', hfour⟩ := block_fourier (q := q) (b := b) (η := η) (τ := τ) hk hk' hC hγ hγ' hα hα₂
  obtain ⟨J, hJ, hDensity⟩ := ChenSquareSample.ChenMinor.uniform_log_density_four
  obtain ⟨G₁, hG₁, hMass⟩ := genuine_block_mass hα
  refine ⟨v, a₀ ^ 2 / 128, J, G₁, hv, hv', by positivity, hJ, hG₁, ?_⟩
  intro e he
  let ε := a₀ ^ 2 / (512 * (G + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W, ChenPrescribedProgressions.tendsto_triple_nat.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q := q) hη hη' hτ hτ' hα' K, hnum, hcore, hrows, hfour,
    block_energy (η := η) (τ := τ) (b := b) (q := q) he hC hδ hδ',
    ChenPrescribedProgressions.tendsto_triple_nat.eventually hphys, ChenPrescribedProgressions.model_pair_lower_mod,
    ChenPrescribedProgressions.tendsto_triple_nat.eventually (ChenPrescribedProgressions.square_density_mod hε),
    ChenPrescribedProgressions.small_cut_mod_bound hα', eventually_ge_atTop (5 : ℕ), hMass]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hcutm hN mass
  let B := 3 * N
  let w := smallCut B q
  let z := roughCut B η
  let y := middleCut B τ
  let m := modelScalar B q η τ
  let L := Real.log B
  have hB : 1 < B := by dsimp only [B]; omega
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hBN : B ≤ 4 * N := by dsimp only [B]; omega
  have hNB : N ≤ B := by dsimp only [B]; omega
  have hBplus : 2 * N + 2 ≤ B := by dsimp only [B]; omega
  have sb : SieveBounds N B q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hq hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have co : CoreBounds N B q b η τ C δ := physical b W K η τ C hW sm sc sb hCW hδ' hA' hU' hV'
  have hf := fft W K δ sm sb co hA' hU' hV'
    (rows W K C sm sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  have hm : a₀ * L ≤ m := hpositive hB hα sm sc sb
  have hm' := (mul_nonneg ha.le hL).trans hm
  have hegy := energy W sm hm' co
  let ν := onBlock N (genuine B w)
  let gm := fun n => m * roughWeight (2 * N) w n
  let u := onBlock N (fun n => blockRaw B q b η τ n - blockCore B q b η τ n)
  let debit' := onBlock N (debit B z w b q C δ)
  have hw : 2 ≤ w := (show 2 ≤ max W 3 from (by decide : 2 ≤ 3).trans (le_max_right W 3)).trans sm.lower
  have hz : 0 < z := (show 0 < w by omega).trans_le sb.w_z
  refine ⟨ν, gm, u, debit', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, mul_nonneg hm' (rough_weight_bounds ..).1, ?_⟩
    · by_cases hn : n ∈ Ioc N (2 * N)
      · exact (genuine_bounds hL w n).1.trans_eq (show ν n = genuine B w n from ite_eq_left hn).symm
      · change 0 ≤ onBlock N (genuine B w) n; rw [onBlock, ite_eq_right hn]
    · by_cases hn : n ∈ Ioc N (2 * N)
      · rw [show debit' n = debit B z w b q C δ n from ite_eq_left hn]
        unfold debit squares
        exact add_nonneg (mul_nonneg (by positivity) (ChenPrescribedProgressions.errorWeight_nonneg hδ ..)) (mul_nonneg hL (ChenPrescribedProgressions.ind_nonneg _))
      · change 0 ≤ onBlock N (debit B z w b q C δ) n; rw [onBlock, ite_eq_right hn]
  · intro n hn
    have hg : genuine B w n ≠ 0 := by
      intro h; apply hn; by_cases h' : n ∈ Ioc N (2 * N) <;> simp [ν, onBlock, h', h]
    exact ⟨(genuine_support hg).1, (genuine_support hg).2.1⟩
  · intro n
    exact lower_on_block N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) _ _ co.lower co.approx n
  · intro n hn
    have hν : ν n = 0 := ite_eq_right hn
    have hgm : roughWeight (2 * N) w n = 0 := (rough_on_block N w n).trans (ite_eq_right hn)
    exact ⟨ite_eq_right hn, hν, by dsimp only [gm]; rw [hgm, mul_zero]⟩
  · intro n hn
    change |onBlock N _ n| ≤ _ ∧ _
    rw [onBlock, ite_eq_left hn]
    exact hegy n hn
  · exact hf.congr (fun n hn => (ite_eq_left hn).symm)
  · intro n
    change onBlock N (genuine B w) n ≤ L
    by_cases hn : n ∈ Ioc N (2 * N)
    · simpa only [onBlock, ite_eq_left hn] using (genuine_bounds hL w n).2
    · simpa only [onBlock, ite_eq_right hn] using hL
  · refine (le_of_eq ?_).trans (mass w hw sm.cutoff sm.small_log)
    exact sum_congr rfl (fun n hn => ite_eq_left hn)
  · intro d a b' T hd hdN ha' hb' hcop hlow hhigh hT hTd
    obtain ⟨hca, hca2, hcb, hcb2⟩ := ChenPrescribedProgressions.coprime_of_prod hcop
    have hdB32 : (d : ℝ) ≤ (B : ℝ) ^ (1 / 32 : ℝ) :=
      hdN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNB) (by norm_num))
    have hdB4 : (d : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) :=
      hdB32.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num))
    have hdz : d ≤ z := Nat.cast_le.mp ((hdB32.trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num : (1 : ℝ) / 32 ≤ 1 / 16))).trans sb.z_min)
    obtain ⟨hcut2N, hcutB⟩ := hcutm d hd hdN
    let Vd := density (affineForbidden (forbidden T) a d) w
    have hV : 0 ≤ Vd := ChenPrescribedProgressions.density_nonneg _ _ (fun p hp => (ChenPrescribedProgressions.affine_admissible (forbidden T) a d (ChenPrescribedProgressions.admissible hT) p hp).2)
    have hmodel := hm₀ d a b' T w m hd hdN ha' hb' hcop hcut2N hlow hhigh hT hTd
    have hdebita := hb₀ d a T w b q ((partners B T w).filter (fun n => Nat.mod n d = a)) α δ
      hd hdB4 hca hca2 hT hw hcutB (le_refl b) Subset.rfl hα hα₁ sm.small_log hδ
    have hdebitb := hb₀ d b' T w b q ((partners B T w).filter (fun n => Nat.mod n d = b')) α δ
      hd hdB4 hcb hcb2 hT hw hcutB (le_refl b) Subset.rfl hα hα₁ sm.small_log hδ
    have hsquare := hs₀ d a T z w hd hdB32 hT (sb.w_z.trans sb.z_B) sb.z_min
    have hmargin := ChenPrescribedProgressions.pair_margin_mod (N := N) (B := B) (T := T) (w := w) (z := z) (b := b) (K := q) (D := D)
      (d := d) (a := a) (b' := b') C C₀ G a₀ δ α m
      hBplus hBN hz hd hdz hL hCp.le hC₀.le hG.le ha.le hδ hα hm co.scalar hV hmodel hdebita hdebitb hsquare hbudget
    have hden := hDensity B w T (sb.w_z.trans sb.z_B) hT
    change 1 / (J * scaleLog N) ^ 4 ≤ density (forbidden T) w at hden
    have hden' : 1 / (J * scaleLog N) ^ 4 ≤ Vd :=
      hden.trans (ChenPrescribedProgressions.density_le_affine (forbidden T) a d w (fun p hp => (ChenPrescribedProgressions.admissible hT p hp).2))
    have hgain : a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) / (J * scaleLog N) ^ 4 ≤
        a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) * Vd := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hden'
          (show 0 ≤ a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) by positivity)
    linarith only [hgain, hmargin]


private def upperBand (N d a : ℕ) : Finset ℕ :=
  (range (N / (4 * d))).image fun j => d * (3 * N / d + 1 + j) + (a + a) % d

private theorem upperBand_card {N d a : ℕ} (hd : 0 < d) :
    (upperBand N d a).card = N / (4 * d) := by
  unfold upperBand
  rw [card_image_of_injOn]
  · simp
  · intro j _ k _ heq
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel heq))

private theorem upperBand_size {N d a : ℕ} (hd : 0 < d) (hN : 8 * d ≤ N) :
    (N : ℝ) / (8 * (d : ℝ)) ≤ ((upperBand N d a).card : ℝ) := by
  have hDiv := Nat.lt_mul_div_succ N (show 0 < 4 * d by positivity)
  have hBound : N ≤ 8 * d * (N / (4 * d)) := by nlinarith only [hDiv, hN]
  rw [upperBand_card hd, div_le_iff₀ (by positivity : 0 < 8 * (d : ℝ))]
  have hCast : (N : ℝ) ≤ (8 : ℝ) * (d : ℝ) * ((N / (4 * d) : ℕ) : ℝ) := by
    exact_mod_cast hBound
  simpa only [mul_comm (((N / (4 * d) : ℕ) : ℝ))] using hCast

private theorem upperBand_geometry {N d a T : ℕ} (hd : 0 < d) (hN : 8 * d ≤ N)
    (hT : T ∈ upperBand N d a) :
    3 * N < T ∧ 4 * T ≤ 7 * (2 * N) ∧ T % d = (a + a) % d := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
  have hIdx := mem_range.mp hj
  have hLo := Nat.lt_mul_div_succ (3 * N) hd
  have hHi := Nat.mul_div_le (3 * N) d
  have hStep : (4 * d) * (j + 1) ≤ N :=
    (Nat.mul_le_mul_left (4 * d) (by omega : j + 1 ≤ N / (4 * d))).trans (Nat.mul_div_le N (4 * d))
  have hRem := Nat.mod_lt (a + a) hd
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [hLo, Nat.zero_le (d * j), Nat.zero_le ((a + a) % d)]
  · nlinarith only [hHi, hStep, hRem, hN]
  · simp [Nat.add_mod]

private theorem masked_error_energy {N d a : ℕ} {κ e : ℝ} {S : Finset ℕ}
    (hS : S ⊆ range (4 * N + 1)) (hd : 0 < d) (ha : a < d)
    (u w : ℕ → ℝ)
    (hu : ∀ n ∉ Ioc N (2 * N), u n = 0)
    (hw : ∀ n ∉ Ioc N (2 * N), w n = 0)
    (hPt : ∀ n ∈ Ioc N (2 * N), 0 ≤ w n ∧ w n ≤ (N : ℝ) ^ e)
    (hF : FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ))) :
    (∑ T ∈ S, (pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a w)) ^ 2) ≤
      ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ e) ^ 2) := by
  have out (f : ℕ → ℝ) (hf : ∀ n ∉ Ioc N (2 * N), f n = 0) :
      ∀ n ∉ Ioc N (2 * N), ChenPrescribedProgressions.mask d a f n = 0 := by
    intro n hn
    simp [ChenPrescribedProgressions.mask, hf n hn]
  have hL2 := ChenPrescribedProgressions.l2_conv_bound N (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a w) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    (out u hu) (out w hw) (ChenPrescribedProgressions.fourier_mask hd ha hF)
  have hSum : (∑ n ∈ Ioc N (2 * N), (ChenPrescribedProgressions.mask d a w n) ^ 2) ≤
      (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by
    calc
      _ ≤ ∑ _n ∈ Ioc N (2 * N), ((N : ℝ) ^ e) ^ 2 := by
        apply sum_le_sum
        intro n hn
        unfold ChenPrescribedProgressions.mask
        split_ifs
        · exact pow_le_pow_left₀ (hPt n hn).1 (hPt n hn).2 2
        · simpa using (sq_nonneg ((N : ℝ) ^ e))
      _ = _ := by
        have hCard : (Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
        simp [hCard]
  exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)).trans
    (hL2.trans (mul_le_mul_of_nonneg_left hSum (sq_nonneg _)))

private theorem sum_abs_le_quarter {N d : ℕ} {κ e : ℝ} {S : Finset ℕ}
    (hN : 0 < N) (hd : 0 < d)
    (hCard : (N : ℝ) / (8 * (d : ℝ)) ≤ (S.card : ℝ))
    (hGap : 128 * (d : ℝ) ≤ (N : ℝ) ^ (2 * κ - 4 * e))
    (E : ℕ → ℝ)
    (hEnergy : (∑ T ∈ S, E T ^ 2) ≤
      ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) * ((N : ℝ) ^ e) ^ 2)) :
    (∑ T ∈ S, |E T|) ≤ (S.card : ℝ) * (N : ℝ) ^ (1 - e) / 4 := by
  let x : ℝ := N
  let B : ℝ := x ^ (1 - e)
  let A : ℝ := (x ^ (1 - κ)) ^ 2 * (x * (x ^ e) ^ 2)
  let P : ℝ := x ^ (2 * κ - 4 * e)
  have hx : 0 < x := Nat.cast_pos.mpr hN
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hB : 0 < B := Real.rpow_pos_of_pos hx _
  have hP : 0 < P := Real.rpow_pos_of_pos hx _
  have hAP : A * P = x * B ^ 2 := by
    dsimp only [A, P, B]
    simp only [← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat]
    calc
      _ = x * (x ^ ((1 - κ) * 2) * x ^ (e * 2) * x ^ (2 * κ - 4 * e)) := by ring
      _ = x * x ^ ((1 - e) * 2) := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        congr 2
        ring
  have hPad : (∑ T ∈ S, E T ^ 2) ≤ (S.card : ℝ) * B ^ 2 / 16 := by
    calc
      _ ≤ A := hEnergy
      _ = x * B ^ 2 / P := (eq_div_iff hP.ne').mpr hAP
      _ ≤ x * B ^ 2 / (128 * (d : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hGap
      _ = (x / (8 * (d : ℝ))) * B ^ 2 / 16 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCard (sq_nonneg _)) (by norm_num)
  have hCS : (∑ T ∈ S, |E T|) ^ 2 ≤ (S.card : ℝ) * ∑ T ∈ S, E T ^ 2 := by
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) S
      (r := fun T => |E T|) (f := fun _ => 1) (g := fun T => E T ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun T _ => by simp [sq_abs])
  change (∑ T ∈ S, |E T|) ≤ (S.card : ℝ) * B / 4
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
  calc
    _ ≤ (S.card : ℝ) * ∑ T ∈ S, E T ^ 2 := hCS
    _ ≤ (S.card : ℝ) * ((S.card : ℝ) * B ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left hPad (by positivity)
    _ = _ := by ring

noncomputable def rightClassChens (N d a : ℕ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter fun p => IsChen p ∧ p % d = a

private theorem sum_convolution_le_right_class (N d a : ℕ) (S : Finset ℕ) {G : ℝ}
    (hT : ∀ T ∈ S, 3 * N < T) (ν : ℕ → ℝ)
    (hν₀ : ∀ n, 0 ≤ ν n) (hνOut : ∀ n, n ∉ Ioc N (2 * N) → ν n = 0)
    (hChen : ∀ n, ν n ≠ 0 → IsChen n ∧ n % d = a)
    (hWeight : ∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ))
    (hMass : (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N) :
    (∑ T ∈ S, pairValue T ν ν) ≤ 2 * G * (N : ℝ) * ((rightClassChens N d a).card : ℝ) := by
  let I := Ioc N (2 * N)
  let R := rightClassChens N d a
  let rightWeight : ℕ → ℝ := fun n => if n ∈ R then ν n else 0
  have hNonneg (p : ℕ) : 0 ≤ rightWeight p := by
    dsimp [rightWeight]
    split_ifs <;> first | exact hν₀ p | exact le_rfl
  have hPair (p q : ℕ) (hp : p ∈ I) (hq : q ∈ I) :
      (if p + q ∈ S then ν p * ν q else 0) ≤ rightWeight p * ν q + ν p * rightWeight q := by
    by_cases hs : p + q ∈ S
    · rw [ite_eq_left hs]
      by_cases hpZero : ν p = 0
      · simp [rightWeight, hpZero]
      by_cases hqZero : ν q = 0
      · simp [rightWeight, hqZero]
      have hsum := hT (p + q) hs
      by_cases hpRight : N + N / 2 < p
      · have hmem : p ∈ R := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp hp).2⟩, hChen p hpZero⟩
        rw [show rightWeight p = ν p from ite_eq_left hmem]
        exact le_add_of_nonneg_right (mul_nonneg (hν₀ p) (hNonneg q))
      · have hmem : q ∈ R := mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp hq).2⟩, hChen q hqZero⟩
        rw [show rightWeight q = ν q from ite_eq_left hmem]
        exact le_add_of_nonneg_left (mul_nonneg (hNonneg p) (hν₀ q))
    · rw [ite_eq_right hs]
      exact add_nonneg (mul_nonneg (hNonneg p) (hν₀ q)) (mul_nonneg (hν₀ p) (hNonneg q))
  have hReindex : (∑ T ∈ S, pairValue T ν ν) =
      ∑ p ∈ I, ∑ q ∈ I, if p + q ∈ S then ν p * ν q else 0 := by
    simp_rw [← Chen39NextPositive.convolution_as_pairs _ I ν ν hνOut hνOut]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    simp
  have hRightMass : (∑ p ∈ I, rightWeight p) ≤ scaleLog N * (R.card : ℝ) := by
    unfold rightWeight
    rw [← sum_filter]
    have hSubset : I.filter (· ∈ R) ⊆ R := fun p hp => (mem_filter.mp hp).2
    calc
      _ ≤ ∑ _p ∈ I.filter (· ∈ R), scaleLog N :=
        sum_le_sum fun p _ => (hWeight p).trans (scale_log_ge_block_log N)
      _ = ((I.filter (· ∈ R)).card : ℝ) * scaleLog N := by simp
      _ ≤ _ := by
        rw [mul_comm (scaleLog N)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSubset)) (scale_log_pos N).le
  calc
    _ = ∑ p ∈ I, ∑ q ∈ I, if p + q ∈ S then ν p * ν q else 0 := hReindex
    _ ≤ ∑ p ∈ I, ∑ q ∈ I, (rightWeight p * ν q + ν p * rightWeight q) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => hPair p q hp hq
    _ = 2 * ((∑ p ∈ I, rightWeight p) * ∑ q ∈ I, ν q) := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
      ring
    _ ≤ 2 * ((scaleLog N * (R.card : ℝ)) * (G * (N : ℝ) / scaleLog N)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hRightMass hMass (sum_nonneg fun n _ => hν₀ n)
        (mul_nonneg (scale_log_pos N).le (Nat.cast_nonneg _))
    _ = _ := by field_simp [(scale_log_pos N).ne']; ring

set_option maxHeartbeats 800000 in
/-- Every fixed admissible residue class modulo a multiple of six contains
Chen primes at the two-logarithm scale in the original right-hand window. -/
theorem right_chens_log_two {d a : ℕ} (hd : 0 < d) (h6d : 6 ∣ d)
    (ha : a < d) (ha6 : a % 6 = 5) (hcop : (a * (a + 2)).Coprime d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((rightClassChens N d a).card : ℝ) := by
  obtain ⟨κ, c, J, G, hκ, _, hc, hJ, hG, hBlock⟩ := masked_logarithmic_block
  let e : ℝ := κ / 8
  have he : 0 < e := by dsimp [e]; positivity
  have hGap : 0 < 2 * κ - 4 * e := by dsimp [e]; linarith
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hJPos : 0 < J := zero_lt_one.trans_le hJ
  let b : ℝ := c / (3 * (d : ℝ) * J ^ 4)
  have hb : 0 < b := by dsimp [b]; positivity
  let c' : ℝ := b / (32 * (d : ℝ) * G)
  have hc' : 0 < c' := by dsimp [c']; positivity
  refine ⟨c', hc', eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hMod :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hErrors :=
    (tendsto_rpow_atTop hGap).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBlock e he, eventually_ge_atTop (8 * d), hLog.eventually_ge_atTop 1,
    hMod.eventually_ge_atTop (d : ℝ), hErrors.eventually_ge_atTop (128 * (d : ℝ)),
    eventually_scale_log_pow_le 2 he hb] with N hData hN hLogN hModN hErrorsN hSmall
  obtain ⟨ν, m, u, v, hPos, hChen, hMinor, hOut, hPoint, hFourier, hWeight, hMass, hMain⟩ := hData
  let S := upperBand N d a
  let D := scaleLog N
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let H := b * (N : ℝ) / D ^ 2
  let E₁ := fun T : ℕ => pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a ν)
  let E₂ := fun T : ℕ => pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a m)
  have hNPos : 0 < N := by omega
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hNPos
  have hD : 0 < D := scale_log_pos N
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hL : 1 ≤ L := (show 1 ≤ Real.log (N : ℝ) from hLogN).trans
    (Real.log_le_log hx (Nat.cast_le.mpr (by omega)))
  have hFloor : H ≤ c * L ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * D) ^ 4 := by
    have hDLe : D ≤ 3 * L := Chen39NextPositive.scale_log_le_three_block_log hL
    have hD₂ : D ^ 2 / 9 ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ hD.le hDLe 2
      nlinarith only [h]
    calc
      _ = c * (D ^ 2 / 9) * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * D) ^ 4 := by
        dsimp only [H, b]
        push_cast
        field_simp [hdR.ne', hJPos.ne', hD.ne']
        ring
      _ ≤ _ := by gcongr
  have hHLower : (N : ℝ) ^ (1 - e) ≤ H := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    calc
      _ ≤ (N : ℝ) ^ (1 - e) * (b * (N : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = b * ((N : ℝ) ^ (1 - e) * (N : ℝ) ^ e) := by ring
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hCard : (N : ℝ) / (8 * (d : ℝ)) ≤ (S.card : ℝ) := upperBand_size hd hN
  have hS : S ⊆ range (4 * N + 1) := by
    intro T hT
    have hh := (upperBand_geometry hd hN hT).2.1
    exact mem_range.mpr (by omega)
  have hνPoint : ∀ n ∈ Ioc N (2 * N), 0 ≤ ν n ∧ ν n ≤ (N : ℝ) ^ e := by
    intro n hn
    have hh := (hPoint n hn).2
    rw [abs_of_nonneg (add_nonneg (hPos n).1 (hPos n).2.1)] at hh
    exact ⟨(hPos n).1, by linarith only [hh, (hPos n).2.1]⟩
  have hmPoint : ∀ n ∈ Ioc N (2 * N), 0 ≤ m n ∧ m n ≤ (N : ℝ) ^ e := by
    intro n hn
    have hh := (hPoint n hn).2
    rw [abs_of_nonneg (add_nonneg (hPos n).1 (hPos n).2.1)] at hh
    exact ⟨(hPos n).2.1, by linarith only [hh, (hPos n).1]⟩
  have hErr₁ := masked_error_energy hS hd ha u ν (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.1) hνPoint hFourier
  have hErr₂ := masked_error_energy hS hd ha u m (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.2) hmPoint hFourier
  have hGapN : 128 * (d : ℝ) ≤ (N : ℝ) ^ (2 * κ - 4 * e) := hErrorsN
  have hQuarter₁ := sum_abs_le_quarter hNPos hd hCard hGapN E₁ hErr₁
  have hQuarter₂ := sum_abs_le_quarter hNPos hd hCard hGapN E₂ hErr₂
  have hLowerError (E : ℕ → ℝ) (hE : (∑ T ∈ S, |E T|) ≤ (S.card : ℝ) * (N : ℝ) ^ (1 - e) / 4) :
      -((S.card : ℝ) * H / 4) ≤ ∑ T ∈ S, E T := by
    calc
      _ ≤ -((S.card : ℝ) * (N : ℝ) ^ (1 - e) / 4) :=
        neg_le_neg (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHLower (Nat.cast_nonneg _)) (by norm_num))
      _ ≤ -(∑ T ∈ S, |E T|) := neg_le_neg hE
      _ = ∑ T ∈ S, -|E T| := by rw [sum_neg_distrib]
      _ ≤ _ := sum_le_sum fun T _ => neg_abs_le _
  have hcop' : Nat.Coprime (a * (a + 2) * a * (a + 2)) d := by
    rw [show a * (a + 2) * a * (a + 2) = (a * (a + 2)) * (a * (a + 2)) by ring]
    exact hcop.mul_left hcop
  have hRow (T : ℕ) (hT : T ∈ S) :
      H + E₁ T + E₂ T ≤ pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d a ν) := by
    obtain ⟨hFirst, hLast, hRem⟩ := upperBand_geometry hd hN hT
    have hSix : T % 6 = 4 := by
      have h6 := (show T ≡ a + a [MOD d] from hRem).of_dvd h6d
      change T % 6 = (a + a) % 6 at h6
      omega
    have hM := hMain d a a T hd hModN ha ha hcop' (by omega) hLast hSix hRem
    have hSieve := ChenPrescribedProgressions.lower_sieve_pair_asym T d a a ν m u v (fun n => (hPos n).1)
      (fun n => (hPos n).2.1) hMinor
    dsimp only [E₁, E₂]
    linarith only [hSieve, hM, hFloor]
  have hRowSum : (S.card : ℝ) * H + (∑ T ∈ S, E₁ T) + (∑ T ∈ S, E₂ T) ≤
      ∑ T ∈ S, pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d a ν) := by
    calc
      _ = ∑ T ∈ S, (H + E₁ T + E₂ T) := by rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hRow
  have hMainLo : (N : ℝ) * H / (16 * (d : ℝ)) ≤
      ∑ T ∈ S, pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d a ν) := by
    have hHalf : (S.card : ℝ) * H / 2 ≤
        ∑ T ∈ S, pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d a ν) := by
      linarith only [hRowSum, hLowerError E₁ hQuarter₁, hLowerError E₂ hQuarter₂]
    calc
      _ = ((N : ℝ) / (8 * (d : ℝ))) * H / 2 := by ring
      _ ≤ (S.card : ℝ) * H / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCard hH) (by norm_num)
      _ ≤ _ := hHalf
  have hMask₀ (n : ℕ) : 0 ≤ ChenPrescribedProgressions.mask d a ν n := by
    unfold ChenPrescribedProgressions.mask
    split_ifs <;> first | exact (hPos n).1 | exact le_rfl
  have hMaskLe (n : ℕ) : ChenPrescribedProgressions.mask d a ν n ≤ ν n := by
    unfold ChenPrescribedProgressions.mask
    split_ifs <;> first | exact le_rfl | exact (hPos n).1
  have hMaskChen (n : ℕ) (h : ChenPrescribedProgressions.mask d a ν n ≠ 0) : IsChen n ∧ n % d = a := by
    by_cases hCong : Nat.mod n d = a
    · have hν : ν n ≠ 0 := by
        unfold ChenPrescribedProgressions.mask at h
        rwa [ite_eq_left hCong] at h
      exact ⟨(hChen n hν).2, hCong⟩
    · unfold ChenPrescribedProgressions.mask at h
      rw [ite_eq_right hCong] at h
      exact (h rfl).elim
  have hUpper := sum_convolution_le_right_class N d a S
    (fun T hT => (upperBand_geometry hd hN hT).1) (ChenPrescribedProgressions.mask d a ν) hMask₀
    (fun n hn => by simp [ChenPrescribedProgressions.mask, (hOut n hn).2.1]) hMaskChen
    (fun n => (hMaskLe n).trans (hWeight n)) ((sum_le_sum fun n _ => hMaskLe n).trans hMass)
  apply le_of_mul_le_mul_right _ (show 0 < 2 * G * (N : ℝ) by positivity)
  calc
    _ = (N : ℝ) * H / (16 * (d : ℝ)) := by
      dsimp only [H, c', D]
      field_simp [hdR.ne', (scale_log_pos N).ne', hG.ne']
      ring
    _ ≤ 2 * G * (N : ℝ) * ((rightClassChens N d a).card : ℝ) := hMainLo.trans hUpper
    _ = _ := by ring

/-- The hit is witnessed by a Chen prime p and the shared right endpoints 17 and 23. -/
noncomputable def seventeenHits (N d r : ℕ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter fun n =>
    n % d = r ∧ n % 6 = 4 ∧
      ∃ p : ℕ, p + 17 = n ∧ IsChen p ∧ IsChen 17 ∧ IsChen 23

theorem seventeen_right_pair : IsChen 17 ∧ IsChen 23 := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    change (19 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 19)]
    decide
  · refine ⟨by norm_num, ?_⟩
    change (5 * 5 : ℕ).primeFactorsList.length ≤ 2
    have h5 : Nat.Prime 5 := by norm_num
    have h := (Nat.perm_primeFactorsList_mul (a := 5) (b := 5) (by decide) (by decide)).length_eq
    rw [Nat.primeFactorsList_prime h5] at h
    exact le_of_eq h

theorem hit_gives_frozen_witness {N d r n : ℕ} (h : n ∈ seventeenHits N d r) :
    ∃ p ∈ range (n + 1), n - p = 17 ∧
      (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
      ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
      (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2 := by
  classical
  obtain ⟨_, _, _, p, hp, hc, h17, h23⟩ := mem_filter.mp h
  refine ⟨p, mem_range.mpr (by omega), ?_⟩
  rw [show n - p = 17 by omega]
  exact ⟨rfl, hc, h17, h23⟩

private theorem rightClassChens_card_le_hits {N d a : ℕ} (h6d : 6 ∣ d)
    (ha : a < d) (ha6 : a % 6 = 5) :
    (rightClassChens N d a).card ≤ (seventeenHits N d ((a + 17) % d)).card + 17 := by
  classical
  let R := rightClassChens N d a
  let short := R.filter fun p => p + 17 ≤ 2 * N
  let tail := R.filter fun p => ¬ p + 17 ≤ 2 * N
  have hPart : short.card + tail.card = R.card :=
    card_filter_add_card_filter_not (s := R) (fun p => p + 17 ≤ 2 * N)
  have hShort : short.card ≤ (seventeenHits N d ((a + 17) % d)).card := by
    apply card_le_card_of_injOn (fun p : ℕ => p + 17)
    · intro p hp
      change p + 17 ∈ seventeenHits N d ((a + 17) % d)
      obtain ⟨hpR, hUpper⟩ := mem_filter.mp hp
      obtain ⟨hWindow, hChen, hMod⟩ := mem_filter.mp hpR
      have hmod : p ≡ a [MOD d] := by
        change p % d = a % d
        rw [hMod, Nat.mod_eq_of_lt ha]
      have hp6 : p % 6 = 5 := by
        have hh := hmod.of_dvd h6d
        change p % 6 = a % 6 at hh
        exact hh.trans ha6
      have hlo := (mem_Icc.mp hWindow).1
      have hShiftLo : N + N / 2 + 1 ≤ p + 17 := by omega
      have hShiftSix : (p + 17) % 6 = 4 := by omega
      exact mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hShiftLo, hUpper⟩,
          hmod.add_right 17, hShiftSix, p, rfl, hChen, seventeen_right_pair⟩
    · intro p _ q _ h
      change p + 17 = q + 17 at h
      omega
  have hTail : tail.card ≤ 17 := by
    calc
      _ ≤ (Ioc (2 * N - 17) (2 * N)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hR, hB⟩ := mem_filter.mp hp
        obtain ⟨hLower, hUpper⟩ := mem_Icc.mp (mem_filter.mp hR).1
        exact mem_Ioc.mpr ⟨by omega, hUpper⟩
      _ ≤ _ := by rw [Nat.card_Ioc]; omega
  change R.card ≤ _
  omega

theorem seventeen_hits_log_two {d a : ℕ} (hd : 0 < d) (h6d : 6 ∣ d) (ha : a < d)
    (ha6 : a % 6 = 5) (hcop : (a * (a + 2)).Coprime d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((seventeenHits N d ((a + 17) % d)).card : ℝ) := by
  obtain ⟨c, hc, N₀, hCount⟩ := right_chens_log_two hd h6d ha ha6 hcop
  refine ⟨c / 2, half_pos hc, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N₀, Chen39NextPositive.eventually_scale_ratio_ge 2 hc 34 (by norm_num)]
    with N hN hMargin
  have hR := hCount N hN
  have hTail : ((rightClassChens N d a).card : ℝ) ≤
      ((seventeenHits N d ((a + 17) % d)).card : ℝ) + 17 := by
    exact_mod_cast rightClassChens_card_le_hits (N := N) h6d ha ha6
  rw [show c / 2 * (N : ℝ) / scaleLog N ^ 2 =
    (c * (N : ℝ) / scaleLog N ^ 2) / 2 by ring]
  linarith only [hR, hTail, hMargin]

/-- The two progressions have a common positive constant and a common threshold. -/
theorem hard_progressions_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((seventeenHits N 210 166).card : ℝ) ∧
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((seventeenHits N 630 544).card : ℝ) := by
  obtain ⟨c₁, h₁, T₁, hA⟩ := seventeen_hits_log_two (d := 210) (a := 149)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨c₂, h₂, T₂, hB⟩ := seventeen_hits_log_two (d := 630) (a := 527)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨min c₁ c₂, lt_min h₁ h₂, max T₁ T₂, fun N hN => ⟨?_, ?_⟩⟩
  · have h := hA N ((le_max_left ..).trans hN)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg N)) (sq_nonneg _)).trans h
  · have h := hB N ((le_max_right ..).trans hN)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg N)) (sq_nonneg _)).trans h

private theorem scaleLog_le_five_log {N : ℕ} (hL : 1 ≤ Real.log (N : ℝ)) :
    scaleLog N ≤ 5 * Real.log (N : ℝ) := by
  have hN : 0 < N := by
    by_contra! h
    have hzero : N = 0 := by omega
    simp [hzero] at hL
    norm_num at hL
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.log_le_log (show 0 < 3 * (N : ℝ) + 1 by positivity)
    (show 3 * (N : ℝ) + 1 ≤ 4 * (N : ℝ) by linarith)
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx.ne'] at h
  unfold scaleLog
  push_cast
  linarith only [h, hL, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

/-- A literal logarithm-square bound in the frozen right-hand windows. -/
theorem hard_progressions_log_sq :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ ((seventeenHits N 210 166).card : ℝ) ∧
      c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ ((seventeenHits N 630 544).card : ℝ) := by
  obtain ⟨c, hc, N₀, hCount⟩ := hard_progressions_log_two
  refine ⟨c / 25, by positivity, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop N₀, hLog.eventually_ge_atTop 1] with N hN hLogN
  have hLp : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hLogN
  have hScale := pow_le_pow_left₀ (scale_log_pos N).le (scaleLog_le_five_log hLogN) 2
  have h25 : scaleLog N ^ 2 ≤ 25 * Real.log (N : ℝ) ^ 2 := by
    calc _ ≤ (5 * Real.log (N : ℝ)) ^ 2 := hScale
         _ = _ := by ring
  have hb : c / 25 * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ c * (N : ℝ) / scaleLog N ^ 2 := by
    calc
      _ = c * (N : ℝ) / (25 * Real.log (N : ℝ) ^ 2) := by field_simp [hLp.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (scale_log_pos N)) h25
  exact ⟨hb.trans (hCount N hN).1, hb.trans (hCount N hN).2⟩

theorem hard_progressions_power {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (N : ℝ) ^ (1 - ε) ≤ ((seventeenHits N 210 166).card : ℝ) ∧
      (N : ℝ) ^ (1 - ε) ≤ ((seventeenHits N 630 544).card : ℝ) := by
  obtain ⟨c, hc, N₀, hCount⟩ := hard_progressions_log_two
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop N₀, eventually_scale_log_pow_le 2 hε hc,
    eventually_ge_atTop (1 : ℕ)] with N hN hSmall h1
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr h1
  have hFloor : (N : ℝ) ^ (1 - ε) ≤ c * (N : ℝ) / scaleLog N ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (scale_log_pos N))).mpr
    calc
      _ ≤ (N : ℝ) ^ (1 - ε) * (c * (N : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = c * ((N : ℝ) ^ (1 - ε) * (N : ℝ) ^ ε) := by ring
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  exact ⟨hFloor.trans (hCount N hN).1, hFloor.trans (hCount N hN).2⟩

end ChenSeventeenProgressions
