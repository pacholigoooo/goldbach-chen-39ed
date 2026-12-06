import ChenCommonRoughLeft
import ChenUniformHits
import Chen39ExactOmittedMass
import Chen39FourRootCompensation

/-!
# A uniform one-modulus loss for true right-window Chen hits

The masked block and the finite convolution estimate are adapted from the local
ChenSeventeenProgressions and ChenUniformResidue proofs. The affine analytic sieve
inputs in Conjectures.Goldbach.ChenPrescribedProgressions are Apache-2.0.
-/

namespace Chen39LocalResidueHits

open ChenCommonRoughLeft
open private ChenCommonRoughLeft.genuine_block_rough from ChenCommonRoughLeft
open private Chen39NextPositive.convolution_as_pairs from Chen39NextPositive

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open Chen39NextPositive ChenSeventeenProgressions ChenPrescribedProgressions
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
open private ChenSeventeenProgressions.upperBand ChenSeventeenProgressions.upperBand_size
  ChenSeventeenProgressions.upperBand_geometry ChenSeventeenProgressions.masked_error_energy
  ChenSeventeenProgressions.sum_abs_le_quarter from ChenSeventeenProgressions

open private Chen39NextPositive.scale_log_le_three_block_log from Chen39NextPositive

private theorem sum_convolution_subset (N : ℕ) (R S : Finset ℕ) {G : ℝ}
    (hT : ∀ T ∈ S, 3 * N < T) (ν : ℕ → ℝ)
    (hν₀ : ∀ n, 0 ≤ ν n) (hνOut : ∀ n, n ∉ Ioc N (2 * N) → ν n = 0)
    (hChen : ∀ n, n ∈ Icc (N+N/2+1) (2*N) → ν n ≠ 0 → n∈R)
    (hWeight : ∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ))
    (hMass : (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N) :
    (∑ T ∈ S, pairValue T ν ν) ≤ 2 * G * (N : ℝ) * (R.card : ℝ) := by
  let I := Ioc N (2 * N)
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
      · have hmem : p ∈ R := hChen p (mem_Icc.mpr ⟨by omega,(mem_Ioc.mp hp).2⟩) hpZero
        rw [show rightWeight p = ν p from ite_eq_left hmem]
        exact le_add_of_nonneg_right (mul_nonneg (hν₀ p) (hNonneg q))
      · have hmem : q ∈ R := hChen q (mem_Icc.mpr ⟨by omega,(mem_Ioc.mp hq).2⟩) hqZero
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
    _ = _ := by field_simp [(scale_log_pos N).ne']


private def LocalLogarithmicBlock (α κ c J G e : ℝ) (N : ℕ) : Prop :=
    ∃ gain ν m u v : ℕ → ℝ, (∀ d, 1≤gain d) ∧
      (∀ n, 0 ≤ ν n ∧ 0 ≤ m n ∧ 0 ≤ v n) ∧
      (∀ n, n∈Icc (N+N/2+1) (2*N) → ν n ≠ 0 → n∈rightRoughChens N α) ∧
      (∀ n, m n + u n - v n ≤ ν n) ∧
      (∀ n, n ∉ Ioc N (2 * N) → u n = 0 ∧ ν n = 0 ∧ m n = 0) ∧
      (∀ n ∈ Ioc N (2 * N), |u n| ≤ (N : ℝ) ^ e ∧ |ν n + m n| ≤ (N : ℝ) ^ e) ∧
      FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
      (∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
      (∀ d a : ℕ, 0 < d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) → a < d →
        (∑ n ∈ Ioc N (2 * N), ChenPrescribedProgressions.mask d a ν n) ≤ gain d * (G * (N : ℝ) / ((d : ℝ) * scaleLog N))) ∧
      ∀ d a b T : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
        Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
        5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) → T % 6 = 4 → T % d = (a + b) % d →
        gain d * (c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) /
            (J * scaleLog N) ^ 4) +
          pairValue T (ChenPrescribedProgressions.mask d a v) (ChenPrescribedProgressions.mask d b ν) +
          pairValue T (ChenPrescribedProgressions.mask d b v) (ChenPrescribedProgressions.mask d a m) ≤ pairValue T (ChenPrescribedProgressions.mask d a m) (ChenPrescribedProgressions.mask d b m)

set_option maxHeartbeats 800000 in
private theorem local_masked_logarithmic_block :
    ∃ α κ c J G : ℝ, 0<α ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ J ∧ 0 < G ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, LocalLogarithmicBlock α κ c J G e N := by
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
  obtain ⟨G₁, hG₁, hMass⟩ := Chen39ExactOmittedMass.genuine_residue_mass_exact hα
  refine ⟨α, v, a₀ ^ 2 / 128, J, G₁, hα, hv, hv', by positivity, hJ, hG₁, ?_⟩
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
  refine ⟨fun d => Chen39ExactOmittedMass.loss d w, ν, gm, u, debit',
    fun d => Chen39ExactOmittedMass.one_le_loss d w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro n hwin hn
    exact ChenCommonRoughLeft.genuine_block_rough hα ((le_max_right W 3).trans sm.lower) sm.lower_power (mem_rightBlockSupport.mpr ⟨hwin,hn⟩)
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
  · intro d a hd hdN ha
    calc
      _ = ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % d = a), genuine B w n := by
        rw [sum_filter]
        apply sum_congr rfl
        intro n hn
        simp only [ChenPrescribedProgressions.mask, ν, onBlock, ite_eq_left hn]
        rfl
      _ ≤ _ := mass w d a hw sm.cutoff sm.small_log hd hdN ha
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
    let gain := Chen39ExactOmittedMass.loss d w
    have hg : 0≤gain := zero_le_one.trans (Chen39ExactOmittedMass.one_le_loss d w)
    have hden' : gain * (1 / (J * scaleLog N) ^ 4) ≤ Vd :=
      (mul_le_mul_of_nonneg_left hden hg).trans (Chen39FourRootCompensation.four_root_compensation hT d a w)
    have hgain : gain * (a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) / (J * scaleLog N) ^ 4) ≤
        a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) * Vd := by
      have h := mul_le_mul_of_nonneg_left hden'
        (show 0 ≤ a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) by positivity)
      convert h using 1
      ring
    linarith only [hgain, hmargin]

set_option maxHeartbeats 800000 in
private theorem right_chens_log_two_local_finite {N d a : ℕ} {α κ c J G e : ℝ}
    (hData : LocalLogarithmicBlock α κ c J G e N) (hc : 0 < c) (hJPos : 0 < J) (hG : 0 < G)
    (hd : 0 < d) (h6d : 6 ∣ d) (ha : a < d) (ha6 : a % 6 = 5)
    (hcop : (a * (a + 2)).Coprime d)
    (hN : 8 * d ≤ N) (hLogN : 1 ≤ Real.log (N : ℝ))
    (hModN : (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ))
    (hErrorsN : 128 * (d : ℝ) ≤ (N : ℝ) ^ (2 * κ - 4 * e))
    (hSmall : scaleLog N ^ 2 ≤ c / (3 * (d : ℝ) * J ^ 4) * (N : ℝ) ^ e) :
    (c / (96 * J ^ 4 * G)) * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 2) ≤
      (((rightRoughChens N α).filter (fun p => p%d=a)).card : ℝ) := by
  obtain ⟨gain, ν, m, u, v, hGain, hPos, hChen, hMinor, hOut, hPoint, hFourier, hWeight, hMass, hMain⟩ := hData
  let S := ChenSeventeenProgressions.upperBand N d a
  let D := scaleLog N
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let b : ℝ := c / (3 * (d : ℝ) * J ^ 4)
  let H₀ := b * (N : ℝ) / D ^ 2
  let H := gain d * H₀
  let E₁ := fun T : ℕ => pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a ν)
  let E₂ := fun T : ℕ => pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d a m)
  have hNPos : 0 < N := by omega
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hNPos
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hD : 0 < D := scale_log_pos N
  have hg : 0 < gain d := zero_lt_one.trans_le (hGain d)
  have hH₀ : 0 ≤ H₀ := by dsimp [H₀, b]; positivity
  have hH : 0 ≤ H := mul_nonneg hg.le hH₀
  have hL : 1 ≤ L := hLogN.trans
    (Real.log_le_log hx (Nat.cast_le.mpr (by omega)))
  have hFloor₀ : H₀ ≤ c * L ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * D) ^ 4 := by
    have hDLe : D ≤ 3 * L := Chen39NextPositive.scale_log_le_three_block_log hL
    have hD₂ : D ^ 2 / 9 ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ hD.le hDLe 2
      nlinarith only [h]
    calc
      _ = c * (D ^ 2 / 9) * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * D) ^ 4 := by
        dsimp only [H₀, b]
        push_cast
        field_simp [hdR.ne', hJPos.ne', hD.ne']
        ring
      _ ≤ _ := by gcongr
  have hFloor := mul_le_mul_of_nonneg_left hFloor₀ hg.le
  have hHLower : (N : ℝ) ^ (1 - e) ≤ H := by
    refine le_trans (b:=H₀) ?_ (le_mul_of_one_le_left hH₀ (hGain d))
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    calc
      _ ≤ (N : ℝ) ^ (1 - e) * (b * (N : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = b * ((N : ℝ) ^ (1 - e) * (N : ℝ) ^ e) := by ring
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hCard : (N : ℝ) / (8 * (d : ℝ)) ≤ (S.card : ℝ) := ChenSeventeenProgressions.upperBand_size hd hN
  have hS : S ⊆ range (4 * N + 1) := by
    intro T hT
    have hHi := (ChenSeventeenProgressions.upperBand_geometry hd hN hT).2.1
    exact mem_range.mpr (by omega)
  have hνPoint : ∀ n ∈ Ioc N (2 * N), 0 ≤ ν n ∧ ν n ≤ (N : ℝ) ^ e := by
    intro n hn
    have h := (hPoint n hn).2
    rw [abs_of_nonneg (add_nonneg (hPos n).1 (hPos n).2.1)] at h
    exact ⟨(hPos n).1, by linarith only [h, (hPos n).2.1]⟩
  have hmPoint : ∀ n ∈ Ioc N (2 * N), 0 ≤ m n ∧ m n ≤ (N : ℝ) ^ e := by
    intro n hn
    have h := (hPoint n hn).2
    rw [abs_of_nonneg (add_nonneg (hPos n).1 (hPos n).2.1)] at h
    exact ⟨(hPos n).2.1, by linarith only [h, (hPos n).1]⟩
  have hErr₁ := ChenSeventeenProgressions.masked_error_energy hS hd ha u ν (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.1) hνPoint hFourier
  have hErr₂ := ChenSeventeenProgressions.masked_error_energy hS hd ha u m (fun n hn => (hOut n hn).1)
    (fun n hn => (hOut n hn).2.2) hmPoint hFourier
  have hQuarter₁ := ChenSeventeenProgressions.sum_abs_le_quarter hNPos hd hCard hErrorsN E₁ hErr₁
  have hQuarter₂ := ChenSeventeenProgressions.sum_abs_le_quarter hNPos hd hCard hErrorsN E₂ hErr₂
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
  have hRow (T : ℕ) (hT : T ∈ S) : H + E₁ T + E₂ T ≤ pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d a ν) := by
    obtain ⟨hFirst, hLast, hRem⟩ := ChenSeventeenProgressions.upperBand_geometry hd hN hT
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
    have hHalf : (S.card : ℝ) * H / 2 ≤ ∑ T ∈ S, pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d a ν) := by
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
  have hMaskChen (n : ℕ) (hwin : n∈Icc (N+N/2+1) (2*N)) (h : ChenPrescribedProgressions.mask d a ν n ≠ 0) : n∈(rightRoughChens N α).filter (fun p => p%d=a) := by
    by_cases hCong : Nat.mod n d = a
    · have hν : ν n ≠ 0 := by
        unfold ChenPrescribedProgressions.mask at h
        rwa [ite_eq_left hCong] at h
      exact mem_filter.mpr ⟨hChen n hwin hν,hCong⟩
    · unfold ChenPrescribedProgressions.mask at h
      rw [ite_eq_right hCong] at h
      exact (h rfl).elim
  have hQuarter : (d : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    hModN.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hNPos) (by norm_num))
  have hMassRow : (∑ n ∈ Ioc N (2 * N), ChenPrescribedProgressions.mask d a ν n) ≤
      (gain d * (G / (d : ℝ))) * (N : ℝ) / D := by
    calc
      _ ≤ gain d * (G * (N : ℝ) / ((d : ℝ) * scaleLog N)) := hMass d a hd hQuarter ha
      _ = _ := by dsimp only [D]; ring
  have hUpper := sum_convolution_subset N ((rightRoughChens N α).filter (fun p => p%d=a)) S
    (fun T hT => (ChenSeventeenProgressions.upperBand_geometry hd hN hT).1) (ChenPrescribedProgressions.mask d a ν) hMask₀
    (fun n hn => by simp [ChenPrescribedProgressions.mask, (hOut n hn).2.1]) hMaskChen
    (fun n => (hMaskLe n).trans (hWeight n)) hMassRow
  apply le_of_mul_le_mul_right _ (show 0 < 2 * (gain d * (G / (d : ℝ))) * (N : ℝ) by positivity)
  calc
    _ = (N : ℝ) * H / (16 * (d : ℝ)) := by
      dsimp only [H, H₀, b, D]
      field_simp [hdR.ne', (scale_log_pos N).ne', hJPos.ne', hG.ne']
      ring
    _ ≤ 2 * (gain d * (G / (d : ℝ))) * (N : ℝ) * (((rightRoughChens N α).filter (fun p => p%d=a)).card : ℝ) := hMainLo.trans hUpper
    _ = _ := by ring

private theorem mul_modulus_le_power {x d A θ β : ℝ} (hx : 0 < x) (hA : 0 ≤ A)
    (hd : d ≤ x ^ θ) (hPower : A ≤ x ^ (β - θ)) : A * d ≤ x ^ β := by
  calc
    _ ≤ A * x ^ θ := mul_le_mul_of_nonneg_left hd hA
    _ ≤ x ^ (β - θ) * x ^ θ := mul_le_mul_of_nonneg_right hPower (by positivity)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

set_option maxHeartbeats 800000 in
/-- The original right half-window contains this many left Chen primes in
every admissible class of every modulus up to a fixed power of the scale,
with both p and p+2 rough at a common positive power.
The positive constant and the starting scale are independent of the class and modulus. -/
theorem rough_residue_uniform :
    ∃ α θ C : ℝ, 0<α ∧ 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ d a : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (N : ℝ) ^ θ →
        a < d → a % 6 = 5 → (a * (a + 2)).Coprime d →
        C * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 2) ≤ (((rightRoughChens N α).filter (fun p => p%d=a)).card : ℝ) := by
  obtain ⟨α, κ, c, J, G, hα, hκ, _, hc, hJ, hG, hBlock⟩ := local_masked_logarithmic_block
  change ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, LocalLogarithmicBlock α κ c J G e N at hBlock
  let θ : ℝ := min (1 / 32) (κ / 4)
  let e : ℝ := κ / 3
  let K : ℝ := c / (3 * J ^ 4)
  have hJPos : 0 < J := zero_lt_one.trans_le hJ
  have hK : 0 < K := by dsimp [K]; positivity
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ₁ : θ ≤ 1 / 32 := min_le_left _ _
  have hθκ : θ ≤ κ / 4 := min_le_right _ _
  have he : 0 < e := by dsimp [e]; positivity
  have hSizeGap : 0 < 1 - θ := by linarith only [hθ₁]
  have hGap : 0 < 2 * κ - 4 * e - θ := by dsimp [e]; linarith only [hκ, hθκ]
  have hLogGap : 0 < e - θ := by dsimp [e]; linarith only [hκ, hθκ]
  refine ⟨α, θ, c / (96 * J ^ 4 * G), hα, hθ, hθ₁, by positivity, eventually_atTop.mp ?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hSize := (tendsto_rpow_atTop hSizeGap).comp hNat
  have hErrors := (tendsto_rpow_atTop hGap).comp hNat
  filter_upwards [hBlock e he, eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    hSize.eventually_ge_atTop 8, hErrors.eventually_ge_atTop 128,
    eventually_scale_log_pow_le 2 hLogGap hK] with N hData hN₁ hLogN hSizeN hErrorsN hSmallN
  intro d a hd h6d hdN ha ha6 hcop
  have hx₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN₁
  have hx : 0 < (N : ℝ) := zero_lt_one.trans_le hx₁
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hSizeR : 8 * (d : ℝ) ≤ (N : ℝ) :=
    (mul_modulus_le_power hx (by norm_num) hdN hSizeN).trans_eq (Real.rpow_one _)
  have hSizeD : 8 * d ≤ N := by exact_mod_cast hSizeR
  have hModD := hdN.trans (Real.rpow_le_rpow_of_exponent_le hx₁ hθ₁)
  have hErrorD := mul_modulus_le_power hx (by norm_num) hdN hErrorsN
  have hSmallD : scaleLog N ^ 2 ≤ c / (3 * (d : ℝ) * J ^ 4) * (N : ℝ) ^ e := by
    have hMult : scaleLog N ^ 2 * (d : ℝ) ≤ K * (N : ℝ) ^ e := by
      calc
        _ ≤ (K * (N : ℝ) ^ (e - θ)) * (d : ℝ) := mul_le_mul_of_nonneg_right hSmallN hdR.le
        _ ≤ (K * (N : ℝ) ^ (e - θ)) * (N : ℝ) ^ θ := mul_le_mul_of_nonneg_left hdN (by positivity)
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel]
    calc
      _ ≤ (K * (N : ℝ) ^ e) / (d : ℝ) := (le_div_iff₀ hdR).mpr hMult
      _ = _ := by dsimp only [K]; ring
  exact right_chens_log_two_local_finite hData hc hJPos hG hd h6d ha ha6 hcop
    hSizeD hLogN hModD hErrorD hSmallD


theorem fixed_class {d a : ℕ} (hd : 0<d) (h6 : 6∣d) (ha : a<d)
    (ha6 : a%6=5) (hcop : (a*(a+2)).Coprime d) :
    ∃ α c : ℝ, 0<α ∧ 0<c ∧ ∃ N₀ : ℕ, ∀ N≥N₀, c*(N:ℝ)/scaleLog N^2 ≤
      (((rightRoughChens N α).filter (fun p => p%d=a)).card:ℝ) := by
  obtain ⟨α,θ,C,hα,hθ,_,hC,T,h⟩ := rough_residue_uniform
  obtain ⟨T₂,h₂⟩ := eventually_atTop.mp (((tendsto_rpow_atTop hθ).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (d:ℝ))
  refine ⟨α,C/d,hα,div_pos hC (Nat.cast_pos.mpr hd),max T T₂,?_⟩
  intro N hN
  convert h N ((le_max_left ..).trans hN) d a hd h6 (h₂ N ((le_max_right ..).trans hN)) ha ha6 hcop using 1
  ring

theorem right_chens_log_two_uniform_all :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ d a : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (N : ℝ) ^ θ →
        a < d → a % 6 = 5 → (a * (a + 2)).Coprime d →
        C * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 2) ≤ ((rightClassChens N d a).card : ℝ) := by
  obtain ⟨α,θ,C,hα,hθ,hθ',hC,N₀,h⟩ := rough_residue_uniform
  refine ⟨θ,C,hθ,hθ',hC,N₀,?_⟩
  intro N hN d a hd h6 hs ha ha6 hcop
  refine (h N hN d a hd h6 hs ha ha6 hcop).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro p hp
  obtain ⟨hr,hm⟩ := mem_filter.mp hp
  obtain ⟨hw,hpC,_,_⟩ := mem_rightRoughChens.mp hr
  exact mem_filter.mpr ⟨hw,hpC,hm⟩

theorem right_rough_chens_log_two_mod30_29 :
    ∃ α c : ℝ, 0<α ∧ 0<c ∧ ∃ N₀ : ℕ, ∀ N≥N₀, c*(N:ℝ)/scaleLog N^2 ≤
      (((rightRoughChens N α).filter (fun p => p%30=29)).card:ℝ) :=
  fixed_class (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms rough_residue_uniform
#print axioms fixed_class
#print axioms right_rough_chens_log_two_mod30_29

theorem right_chens_log_two_uniform_local (supportBound : ℕ := 4) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ d a : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (N : ℝ) ^ θ →
        a < d → a % 6 = 5 → (a * (a + 2)).Coprime d → d.primeFactors.card ≤ supportBound →
        C * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 2) ≤ ((rightClassChens N d a).card : ℝ) := by
  obtain ⟨θ,C,hθ,hθu,hC,N₀,h⟩ := right_chens_log_two_uniform_all
  exact ⟨θ,C,hθ,hθu,hC,N₀,fun N hN d a hd h6 hsize ha ha6 hcop _ =>
    h N hN d a hd h6 hsize ha ha6 hcop⟩

#print axioms right_chens_log_two_uniform_all

open ChenFixedRightEndpoint Sol39ChenObstruction
open private ChenUniformHits.eventually_absorb ChenUniformHits.prime_support_lcm_six from ChenUniformHits
open private ChenFixedRightEndpoint.card_le_hits_add_q from ChenFixedRightEndpoint

/-- Uniform in all indicated moduli, admissible left residues and bounded true right endpoints. -/
theorem bounded_shifts_of_uniform_left_local {θ C : ℝ} {allowed : ℕ → Prop} (hθ : θ ≤ 1 / 4) (hC : 0 < C) (X₀ : ℕ)
    (hleft : ∀ X ≥ X₀, ∀ d a : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ →
      a < d → a % 6 = 5 → (a * (a + 2)).Coprime d → allowed d →
      C * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) ≤ ((rightClassChens X d a).card : ℝ)) (B : ℕ) :
    ∃ X₁ : ℕ, ∀ X ≥ X₁, ∀ d a q : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ →
      a < d → a % 6 = 5 → (a * (a + 2)).Coprime d → allowed d → q ≤ B → q % 6 = 5 →
      IsChen q → IsChen (q + 6) →
      (C / 2) * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 1, ChenUniformHits.eventually_absorb C hC B] with X hX hXpos hMargin
  intro d a q hd h6d hdX ha ha6 hcop hPrimes hB hq6 hq hq'
  have hXone : 1 ≤ (X : ℝ) := by exact_mod_cast hXpos
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hPow : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    simpa only [pow_two] using le_mul_of_one_le_left hdR.le (Nat.one_le_cast.mpr hd : (1 : ℝ) ≤ d)
  have hCap := (hMargin d hd (hdX.trans (Real.rpow_le_rpow_of_exponent_le hXone hθ))).trans
    (div_le_div_of_nonneg_left (by positivity)
      (mul_pos hdR (sq_pos_of_pos (scale_log_pos X))) (mul_le_mul_of_nonneg_right hPow (sq_nonneg _)))
  have hCount := hleft X hX d a hd h6d hdX ha ha6 hcop hPrimes
  have hTail : ((rightClassChens X d a).card : ℝ) ≤
      ((fixedRightHits X d ((a + q) % d) q).card : ℝ) + q := by
    exact_mod_cast ChenFixedRightEndpoint.card_le_hits_add_q (X := X) (dvd_refl d) h6d ha ha6 rfl hq6 hq hq'
  have hBR : (q : ℝ) ≤ B := by exact_mod_cast hB
  rw [show (C / 2) * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) =
      (C * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2)) / 2 by ring]
  linarith only [hCap, hCount, hTail, hBR]

/-- The modulus may have any number of distinct prime factors. -/
theorem genuine_covered_rows_all (B : ℕ) :
    ∃ θ K : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ d a q : ℕ,
      0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ → a < d → a % 6 = 5 →
      (a * (a + 2)).Coprime d → q ≤ B → q % 6 = 5 → IsChen q → IsChen (q + 6) →
      K * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  obtain ⟨θ,C,hθ,hθu,hC,X₀,hleft⟩ := right_chens_log_two_uniform_all
  obtain ⟨X₁,hcount⟩ := bounded_shifts_of_uniform_left_local (allowed:=fun _ => True)
    (by linarith : θ≤1/4) hC X₀ (fun X hX d a hd h6 hs ha ha6 hc _ =>
      hleft X hX d a hd h6 hs ha ha6 hc) B
  exact ⟨θ,C/2,hθ,hθu,half_pos hC,X₁,fun X hX d a q hd h6 hs ha ha6 hc =>
    hcount X hX d a q hd h6 hs ha ha6 hc True.intro⟩

#print axioms genuine_covered_rows_all

theorem genuine_covered_rows_local (B : ℕ) (supportBound : ℕ := 4) :
    ∃ θ K : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ d a q : ℕ,
      0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ → a < d → a % 6 = 5 →
      (a * (a + 2)).Coprime d → d.primeFactors.card ≤ supportBound → q ≤ B → q % 6 = 5 → IsChen q → IsChen (q + 6) →
      K * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  obtain ⟨θ,C,hθ,hθu,hC,X₀,hh⟩ := genuine_covered_rows_all B
  exact ⟨θ,C,hθ,hθu,hC,X₀,fun X hX d a q hd h6 hs ha ha6 hc _ =>
    hh X hX d a q hd h6 hs ha ha6 hc⟩

/-- Any finite family covering the indicated residue classes gives actual
hits uniformly in the modulus, with a single choice of q for all scales. -/
theorem target_rows_of_cover (F : Finset ℕ) (B k : ℕ) (hb : ∀ q∈F, q≤B)
    (cover : ∀ d n : ℕ, 0<d → n%6=4 →
      (d.primeFactors.filter (fun p => 5≤p)).card≤k →
      ∃ q∈F, RightEndpoint q ∧ q%6=5 ∧ ∃ a<d, (a+q)%d=n%d ∧ (a*(a+2)).Coprime d) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ d n : ℕ, 0 < d → n % 6 = 4 →
      (d.primeFactors.filter (fun p => 5 ≤ p)).card ≤ k →
      ∃ q ∈ F, IsChen q ∧ IsChen (q + 6) ∧ ∀ X ≥ X₀,
        (d : ℝ) ≤ (X : ℝ) ^ θ →
        C * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) ≤
          ((fixedRightHits X d (n % d) q).card : ℝ) := by
  obtain ⟨θ, K, hθ, _, hK, X₁, hbound⟩ := genuine_covered_rows_all B
  have ht : 0 < θ / 2 := half_pos hθ
  have hGrow := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨X₂, hthreshold⟩ := eventually_atTop.mp (hGrow.eventually_ge_atTop 6)
  refine ⟨θ / 2, K / 6, ht, by positivity, max (max X₁ X₂) 1, ?_⟩
  intro d n hd hn hcard
  let D := d.lcm 6
  have hdD : d ∣ D := Nat.dvd_lcm_left d 6
  have h6D : 6 ∣ D := Nat.dvd_lcm_right d 6
  have hD : 0 < D := Nat.lcm_pos hd (by decide)
  have hcardD := (card_le_card (ChenUniformHits.prime_support_lcm_six d hd)).trans hcard
  obtain ⟨q, hqSet, hq, hq6, a, ha, hres, hacop⟩ :=
    cover D n hD hn hcardD
  have haq : a + q ≡ n [MOD D] := hres
  have haSix : a % 6 = 5 := by
    have he := haq.of_dvd h6D
    change (a + q) % 6 = n % 6 at he
    omega
  refine ⟨q, hqSet, hq.1, hq.2, ?_⟩
  intro X hX hdX
  have hX₁ : X₁ ≤ X := ((le_max_left X₁ X₂).trans (le_max_left _ _)).trans hX
  have hX₂ : X₂ ≤ X := ((le_max_right X₁ X₂).trans (le_max_left _ _)).trans hX
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by have := (le_max_right (max X₁ X₂) 1).trans hX; omega)
  have hmod : (D : ℝ) ≤ 6 * d := by
    have ht' := Nat.le_of_dvd (Nat.mul_pos hd (by decide : 0 < 6)) (Nat.lcm_dvd_mul d 6)
    dsimp [D]
    exact_mod_cast (show d.lcm 6 ≤ 6 * d by simpa only [Nat.mul_comm] using ht')
  have hBig : (6 : ℝ) ≤ (X : ℝ) ^ (θ / 2) := hthreshold X hX₂
  have hdRange : (D : ℝ) ≤ (X : ℝ) ^ θ := by
    calc
      _ ≤ 6 * (d : ℝ) := hmod
      _ ≤ (X : ℝ) ^ (θ / 2) * (X : ℝ) ^ (θ / 2) :=
        mul_le_mul hBig hdX (Nat.cast_nonneg _) (Real.rpow_nonneg hXp.le _)
      _ = _ := by rw [← Real.rpow_add hXp, show θ / 2 + θ / 2 = θ by ring]
  have hCount := hbound X hX₁ D a q hD h6D hdRange ha haSix hacop
    (hb q hqSet) hq6 hq.1 hq.2
  rw [hres] at hCount
  have hsub : fixedRightHits X D (n % D) q ⊆ fixedRightHits X d (n % d) q := by
    intro z hz
    obtain ⟨hZ, hZr, hrest⟩ := mem_filter.mp hz
    have he : z ≡ n [MOD D] := hZr
    exact mem_filter.mpr ⟨hZ, he.of_dvd hdD, hrest⟩
  have hdb : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hDb : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hden := mul_le_mul_of_nonneg_right hmod (sq_nonneg (scaleLog X))
  calc
    _ = K * (X : ℝ) / ((6 * (d : ℝ)) * scaleLog X ^ 2) := by
      field_simp [hdb.ne', (scale_log_pos X).ne']
    _ ≤ K * (X : ℝ) / ((D : ℝ) * scaleLog X ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hDb (sq_pos_of_pos (scale_log_pos X))) hden
    _ ≤ _ := hCount.trans (Nat.cast_le.mpr (card_le_card hsub))


theorem positive_in_every_two_prime_class_local :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ d n : ℕ, 0 < d → n % 6 = 4 →
      (d.primeFactors.filter (fun p => 5 ≤ p)).card ≤ 2 →
      ∃ q ∈ ChenTwoPrimeCover.endpoints, IsChen q ∧ IsChen (q + 6) ∧ ∀ X ≥ X₀,
        (d : ℝ) ≤ (X : ℝ) ^ θ →
        C * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) ≤
          ((fixedRightHits X d (n % d) q).card : ℝ) :=
  target_rows_of_cover ChenTwoPrimeCover.endpoints 107 2
    (fun _ => ChenTwoPrimeCover.endpoints_bound) (fun _ _ => ChenTwoPrimeCover.choose_target_residue)

#print axioms target_rows_of_cover

/-- The frozen target class in the original physical window. -/
def targetClass (X d r : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ n % d = r)

noncomputable def failedClass (X d r : ℕ) : Finset ℕ :=
  (targetClass X d r).filter (fun n => ¬ HasRepresentation n)

/-- A uniform lower bound for the number removed from the full local failed count. -/
theorem failures_in_every_two_prime_class :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ d n : ℕ,
      0 < d → n % 6 = 4 → (d.primeFactors.filter (fun p => 5 ≤ p)).card ≤ 2 →
      (d : ℝ) ≤ (X : ℝ) ^ θ →
      ((failedClass X d (n % d)).card : ℝ) ≤
        ((targetClass X d (n % d)).card : ℝ) - C * (X : ℝ) / ((d : ℝ) * scaleLog X ^ 2) := by
  obtain ⟨θ, C, hθ, hC, X₀, hRows⟩ := positive_in_every_two_prime_class_local
  refine ⟨θ, C, hθ, hC, X₀, ?_⟩
  intro X hX d n hd hn hPrimes hdPower
  obtain ⟨q, _, _, _, hCount⟩ := hRows d n hd hn hPrimes
  let T := targetClass X d (n % d)
  let G := T.filter HasRepresentation
  have hSub : fixedRightHits X d (n % d) q ⊆ G := by
    intro z hz
    obtain ⟨hI, hRes, hSix, _⟩ := mem_filter.mp hz
    obtain ⟨p, hp, _, hpChen, hqChen, hqSix⟩ := ChenFixedRightEndpoint.hit_gives_frozen_witness hz
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hI, hSix, hRes⟩,
      ⟨p, hp, hpChen, hqChen, hqSix⟩⟩
  have hG := (hCount X hX hdPower).trans (Nat.cast_le.mpr (card_le_card hSub))
  have hPart : (G.card : ℝ) + ((failedClass X d (n % d)).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) HasRepresentation
  linarith only [hG, hPart]

#print axioms positive_in_every_two_prime_class_local
#print axioms failures_in_every_two_prime_class

end Chen39LocalResidueHits

