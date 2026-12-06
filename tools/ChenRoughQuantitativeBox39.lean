import ChenQuantitativeBox39
import Chen39NextPositive

/-!
The logarithmic block here follows `ChenSeventeenProgressions`, based on the
verified Apache-2.0 module `Conjectures.Goldbach.ChenPrescribedProgressions`.
It retains the full small-prime support of the genuine weight at the original
cutoff. The supported count then uses the second-moment argument of
`ChenLogQuantitativeBox39`.
-/

namespace ChenRoughQuantitativeBox39

open Finset Filter
open ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open Chen39NextPositive ChenQuantitativeBox39
open scoped BigOperators Classical Topology

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.physical_presieve_mod
  ChenPrescribedProgressions.model_pair_lower_mod ChenPrescribedProgressions.square_density_mod
  ChenPrescribedProgressions.small_cut_mod_bound ChenPrescribedProgressions.coprime_of_prod
  ChenPrescribedProgressions.density_nonneg ChenPrescribedProgressions.ind_nonneg
  ChenPrescribedProgressions.errorWeight_nonneg ChenPrescribedProgressions.tendsto_triple_nat
  ChenPrescribedProgressions.affine_admissible ChenPrescribedProgressions.admissible
  ChenPrescribedProgressions.pair_margin_mod ChenPrescribedProgressions.density_le_affine
  ChenPrescribedProgressions.lower_sieve_pair_asym ChenPrescribedProgressions.l2_conv_bound
  ChenPrescribedProgressions.fourier_mask from Conjectures.Goldbach.ChenPrescribedProgressions
open private ChenQuantitativeBox39.mask_energy from ChenQuantitativeBox39

noncomputable def roughCutoff (N : ℕ) (β : ℝ) : ℕ := ⌊(N : ℝ) ^ β⌋₊

/-- True ordered witnesses whose two adjacent pairs avoid every prime up to the cutoff. -/
noncomputable def roughWitnesses (N T d a b : ℕ) (β : ℝ) : Finset ℕ :=
  (witnesses N T d a b).filter (fun p =>
    Clean (roughCutoff N β) p ∧ Clean (roughCutoff N β) (p + 2) ∧
    Clean (roughCutoff N β) (T - p) ∧ Clean (roughCutoff N β) (T - p + 2))

/-- Each of the four exclusions also holds for the real, unfloored cutoff. -/
theorem prime_exclusions {N T d a b p ℓ : ℕ} {β : ℝ}
    (hp : p ∈ roughWitnesses N T d a b β) (hℓ : ℓ.Prime) (hℓN : (ℓ : ℝ) ≤ (N : ℝ) ^ β) :
    ¬ ℓ ∣ p ∧ ¬ ℓ ∣ p + 2 ∧ ¬ ℓ ∣ T - p ∧ ¬ ℓ ∣ T - p + 2 := by
  have hle : ℓ ∈ (roughCutoff N β).primesLE := Nat.mem_primesLE.mpr ⟨Nat.le_floor hℓN, hℓ⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_filter.mp hp).2
  exact ⟨h₁ ℓ hle, h₂ ℓ hle, h₃ ℓ hle, h₄ ℓ hle⟩

/-- Row targets with fewer than the prescribed number of rough Chen pairs. -/
noncomputable def roughLogFewTargets (N d a b : ℕ) (β C : ℝ) : Finset ℕ :=
  (range (4 * N + 1)).filter (fun T =>
    5 * (2 * N) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * N) ∧
    T % 6 = 4 ∧ T % d = (a + b) % d ∧
    ((roughWitnesses N T d a b β).card : ℝ) < C * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 4))

set_option maxHeartbeats 800000 in
private theorem masked_rough_logarithmic_block :
    ∃ β κ c J : ℝ, 0 < β ∧ β < 1 / 262144 ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ J ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
        ∃ ν m u v : ℕ → ℝ,
          (∀ n, 0 ≤ ν n ∧ 0 ≤ m n ∧ 0 ≤ v n) ∧
          (∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n ∧
            Clean (roughCutoff N β) n ∧ Clean (roughCutoff N β) (n + 2)) ∧
          (∀ n, m n + u n - v n ≤ ν n) ∧
          (∀ n, n ∉ Ioc N (2 * N) → u n = 0 ∧ ν n = 0 ∧ m n = 0) ∧
          (∀ n ∈ Ioc N (2 * N), |u n| ≤ (N : ℝ) ^ e ∧ |ν n + m n| ≤ (N : ℝ) ^ e) ∧
          FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
          (∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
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
  refine ⟨2 * α, v, a₀ ^ 2 / 128, J, by positivity, hα', hv, hv', by positivity, hJ, ?_⟩
  intro e he
  let ε := a₀ ^ 2 / (512 * (G + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W, ChenPrescribedProgressions.tendsto_triple_nat.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q := q) hη hη' hτ hτ' hα' K, hnum, hcore, hrows, hfour,
    block_energy (η := η) (τ := τ) (b := b) (q := q) he hC hδ hδ',
    ChenPrescribedProgressions.tendsto_triple_nat.eventually hphys, ChenPrescribedProgressions.model_pair_lower_mod,
    ChenPrescribedProgressions.tendsto_triple_nat.eventually (ChenPrescribedProgressions.square_density_mod hε),
    ChenPrescribedProgressions.small_cut_mod_bound hα', eventually_ge_atTop (5 : ℕ)]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hcutm hN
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
  refine ⟨ν, gm, u, debit', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    obtain ⟨hprimegt, hchen, hclean, hclean₂⟩ := genuine_support hg
    have hcut : roughCutoff N (2 * α) ≤ w := by
      change ⌊(N : ℝ) ^ (2 * α)⌋₊ ≤ ⌊(B : ℝ) ^ (2 * α)⌋₊
      apply Nat.floor_le_floor
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNB) (by positivity)
    exact ⟨hprimegt, hchen, clean_mono hcut hclean, clean_mono hcut hclean₂⟩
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

private theorem rough_convolution_le_card
    {N d a b T : ℕ} {ν : ℕ → ℝ} {β M : ℝ} (hM : 0 ≤ M)
    (hν : ∀ n, 0 ≤ ν n) (hν_le : ∀ n ∈ Ioc N (2 * N), ν n ≤ M)
    (hν_support : ∀ n, ν n ≠ 0 → n ∈ Ioc N (2 * N) ∧ IsChen n ∧
      Clean (roughCutoff N β) n ∧ Clean (roughCutoff N β) (n + 2)) :
    pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d b ν) ≤
      ((roughWitnesses N T d a b β).card : ℝ) * M ^ 2 := by
  unfold pairValue
  calc
    _ ≤ ∑ p ∈ range (T + 1), (if p ∈ roughWitnesses N T d a b β then M ^ 2 else 0) := by
      apply sum_le_sum
      intro p hp
      by_cases hpa : ChenPrescribedProgressions.mask d a ν p = 0
      · rw [hpa, zero_mul]
        split_ifs <;> positivity
      by_cases hqb : ChenPrescribedProgressions.mask d b ν (T - p) = 0
      · rw [hqb, mul_zero]
        split_ifs <;> positivity
      have hap : Nat.mod p d = a := by
        by_contra h
        exact hpa (by simp [ChenPrescribedProgressions.mask, h])
      have hbq : Nat.mod (T - p) d = b := by
        by_contra h
        exact hqb (by simp [ChenPrescribedProgressions.mask, h])
      have hpν : ν p ≠ 0 := by
        intro h
        exact hpa (by simp [ChenPrescribedProgressions.mask, h])
      have hqν : ν (T - p) ≠ 0 := by
        intro h
        exact hqb (by simp [ChenPrescribedProgressions.mask, h])
      obtain ⟨hpI, hpC, hpR, hpR₂⟩ := hν_support p hpν
      obtain ⟨hqI, hqC, hqR, hqR₂⟩ := hν_support (T - p) hqν
      have hw : p ∈ roughWitnesses N T d a b β :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨hp, hpI, hqI, hpC, hqC, hap, hbq⟩,
          hpR, hpR₂, hqR, hqR₂⟩
      simp only [ite_eq_left hw, ChenPrescribedProgressions.mask, ite_eq_left hap, ite_eq_left hbq, pow_two]
      exact mul_le_mul (hν_le p hpI) (hν_le (T - p) hqI) (hν _) hM
    _ = _ := by
      rw [← sum_filter]
      have hfilter : (range (T + 1)).filter (fun p => p ∈ roughWitnesses N T d a b β) =
          roughWitnesses N T d a b β := by
        ext p
        simp only [mem_filter]
        exact ⟨And.right, fun hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).1, hp⟩⟩
      rw [hfilter, sum_const, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
/-- A power-saving exceptional set for the unweighted two-Chen representation
count at the four-logarithm scale, with both adjacent pairs clean to the
same fixed power of the scale. -/
theorem box_few_rough_log_witnesses :
    ∃ β κ C : ℝ, 0 < β ∧ β < 1 / 262144 ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ d a b : ℕ,
        1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
        Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
        ((roughLogFewTargets N d a b β C).card : ℝ) ≤
          16 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
  obtain ⟨β, κ, c, J, hβ, hβsmall, hκ, hκquarter, hc, hJ, hblock⟩ :=
    masked_rough_logarithmic_block
  let C := 3 * c / (2 * J ^ 4)
  let e := κ / 8
  have hJpos : 0 < J := zero_lt_one.trans_le hJ
  have hC : 0 < C := by dsimp only [C]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have heκ : e ≤ κ / 8 := le_rfl
  have hK : 0 < 3 * c / J ^ 4 := by positivity
  refine ⟨β, κ, C, hβ, hβsmall, hκ, hκquarter, hC, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hblock e he, eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 4 he hK] with N hN hN1nat hlogN hscale d a b hd hdN ha hb hcop
  obtain ⟨ν, m, u, v, hpos, htrue, hlower, hout, hin, hF, hν_cap, hmain⟩ := hN
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1nat
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1nat
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let I := Ioc N (2 * N)
  let E := roughLogFewTargets N d a b β C
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let H := c * L ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * scaleLog N) ^ 4
  let H₀ := (N : ℝ) ^ (1 - e) / (d : ℝ)
  let M := (N : ℝ) ^ e
  let F := (N : ℝ) ^ (1 - κ)
  let err₁ (T : ℕ) := pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d b ν)
  let err₂ (T : ℕ) := pairValue T (ChenPrescribedProgressions.mask d b u) (ChenPrescribedProgressions.mask d a m)
  have hH₀pos : 0 < H₀ := div_pos (Real.rpow_pos_of_pos hNpos _) hdpos
  have hFnonneg : 0 ≤ F := Real.rpow_nonneg hNpos.le _
  have hν (n : ℕ) : 0 ≤ ν n := (hpos n).1
  have hm (n : ℕ) : 0 ≤ m n := (hpos n).2.1
  have hsum_le (n : ℕ) (hn : n ∈ I) : ν n + m n ≤ M := by
    exact le_trans (le_abs_self _) (hin n hn).2
  have hν_in (n : ℕ) (hn : n ∈ I) : 0 ≤ ν n ∧ ν n ≤ M :=
    ⟨hν n, (le_add_of_nonneg_right (hm n)).trans (hsum_le n hn)⟩
  have hm_in (n : ℕ) (hn : n ∈ I) : 0 ≤ m n ∧ m n ≤ M :=
    ⟨hm n, (le_add_of_nonneg_left (hν n)).trans (hsum_le n hn)⟩
  have hν_supp (n : ℕ) (hn : ν n ≠ 0) :
      n ∈ I ∧ IsChen n ∧ Clean (roughCutoff N β) n ∧ Clean (roughCutoff N β) (n + 2) :=
    ⟨by by_contra h; exact hn (hout n h).2.1, (htrue n hn).2⟩
  have hL : 1 ≤ L := hlogN.trans
    (Real.log_le_log hNpos (Nat.cast_le.mpr (by omega : N ≤ 3 * N)))
  have hLsquared : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hS : 0 < scaleLog N := scale_log_pos N
  have hdenpos : 0 < (J * scaleLog N) ^ 4 := by positivity
  have hden : (J * scaleLog N) ^ 4 ≤ 3 * c * M := by
    rw [mul_pow]
    calc
      _ ≤ J ^ 4 * ((3 * c / J ^ 4) * M) :=
        mul_le_mul_of_nonneg_left hscale (pow_nonneg hJpos.le _)
      _ = _ := by field_simp
  have hH₀ : H₀ ≤ H := by
    dsimp only [H]
    apply (le_div_iff₀ hdenpos).mpr
    have hmul : (N : ℝ) ^ (1 - e) * M = (N : ℝ) := by
      dsimp only [M]
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    calc
      H₀ * (J * scaleLog N) ^ 4 ≤ H₀ * (3 * c * M) :=
        mul_le_mul_of_nonneg_left hden hH₀pos.le
      _ = c * (((3 * N : ℕ) : ℝ) / (d : ℝ)) := by
        dsimp only [H₀]
        push_cast
        calc
          _ = (3 * c / (d : ℝ)) * ((N : ℝ) ^ (1 - e) * M) := by ring
          _ = _ := by rw [hmul]; ring
      _ ≤ c * L ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left hLsquared hc.le)
  have hcutoff : (C * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 4)) * L ^ 2 = H / 2 := by
    dsimp only [C, H]
    push_cast
    rw [mul_pow]
    field_simp
  have hpoint (T : ℕ) (hT : T ∈ E) : (H₀ / 2) ^ 2 ≤ 2 * err₁ T ^ 2 + 2 * err₂ T ^ 2 := by
    obtain ⟨h1, h2, h6, hdT, hsmall⟩ := (mem_filter.mp hT).2
    have hsmallMass : pairValue T (ChenPrescribedProgressions.mask d a ν)
        (ChenPrescribedProgressions.mask d b ν) ≤ H / 2 := by
      refine (rough_convolution_le_card (zero_le_one.trans hL) hν
        (fun n _ => hν_cap n) hν_supp).trans ?_
      exact (mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg L)).trans_eq hcutoff
    have hpair := ChenPrescribedProgressions.lower_sieve_pair_asym T d a b ν m u v hν hm hlower
    have hmainT := hmain d a b T hd hdN ha hb hcop h1 h2 h6 hdT
    have hsub : H / 2 ≤ -err₁ T - err₂ T := by
      dsimp only [H, err₁, err₂]
      dsimp only [H] at hsmallMass
      linarith only [hsmallMass, hpair, hmainT]
    have habs : H₀ / 2 ≤ |err₁ T| + |err₂ T| := by
      linarith only [hH₀, hsub, neg_le_abs (err₁ T), neg_le_abs (err₂ T)]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ H₀ / 2) habs 2
    refine hsq.trans ?_
    nlinarith only [sq_nonneg (|err₁ T| - |err₂ T|), sq_abs (err₁ T), sq_abs (err₂ T)]
  have hsum : (H₀ / 2) ^ 2 * (E.card : ℝ) ≤
      2 * (∑ T ∈ range (4 * N + 1), err₁ T ^ 2) +
      2 * (∑ T ∈ range (4 * N + 1), err₂ T ^ 2) := by
    have hE : E ⊆ range (4 * N + 1) := filter_subset _ _
    calc
      _ = ∑ _T ∈ E, (H₀ / 2) ^ 2 := by simp [mul_comm]
      _ ≤ ∑ T ∈ E, (2 * err₁ T ^ 2 + 2 * err₂ T ^ 2) := sum_le_sum hpoint
      _ = 2 * (∑ T ∈ E, err₁ T ^ 2) + 2 * (∑ T ∈ E, err₂ T ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE
          (fun _ _ _ => sq_nonneg _)) (by norm_num))
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE
          (fun _ _ _ => sq_nonneg _)) (by norm_num))
  have hmask_out (r : ℕ) (f : ℕ → ℝ) (hf : ∀ n, n ∉ I → f n = 0) (n : ℕ) (hn : n ∉ I) :
      ChenPrescribedProgressions.mask d r f n = 0 := by
    simp [ChenPrescribedProgressions.mask, hf n hn]
  have hl2a := ChenPrescribedProgressions.l2_conv_bound N (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d b ν) hFnonneg
    (hmask_out a u (fun n hn => (hout n hn).1))
    (hmask_out b ν (fun n hn => (hout n hn).2.1))
    (ChenPrescribedProgressions.fourier_mask hd ha hF)
  have hl2b := ChenPrescribedProgressions.l2_conv_bound N (ChenPrescribedProgressions.mask d b u) (ChenPrescribedProgressions.mask d a m) hFnonneg
    (hmask_out b u (fun n hn => (hout n hn).1))
    (hmask_out a m (fun n hn => (hout n hn).2.2))
    (ChenPrescribedProgressions.fourier_mask hd hb hF)
  have henergy₁ : (∑ T ∈ range (4 * N + 1), err₁ T ^ 2) ≤ F ^ 2 * ((N : ℝ) * M ^ 2) :=
    hl2a.trans (mul_le_mul_of_nonneg_left (ChenQuantitativeBox39.mask_energy (d := d) b ν hν_in) (sq_nonneg _))
  have henergy₂ : (∑ T ∈ range (4 * N + 1), err₂ T ^ 2) ≤ F ^ 2 * ((N : ℝ) * M ^ 2) :=
    hl2b.trans (mul_le_mul_of_nonneg_left (ChenQuantitativeBox39.mask_energy (d := d) a m hm_in) (sq_nonneg _))
  have htotal : (H₀ / 2) ^ 2 * (E.card : ℝ) ≤ 4 * (F ^ 2 * ((N : ℝ) * M ^ 2)) := by
    linarith only [hsum, henergy₁, henergy₂]
  have hexp : F ^ 2 * ((N : ℝ) * M ^ 2) ≤
      ((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
    dsimp only [F, M]
    have hpow1 : (N : ℝ) ^ (1 : ℝ) = (N : ℝ) := Real.rpow_one _
    calc
      _ = (N : ℝ) ^ ((1 - κ) * (2 : ℕ) + (1 + e * (2 : ℕ))) := by
        rw [Real.rpow_add hNpos, Real.rpow_add hNpos, hpow1]
        rw [Real.rpow_mul_natCast hNpos.le, Real.rpow_mul_natCast hNpos.le]
      _ ≤ (N : ℝ) ^ ((1 - e) * (2 : ℕ) + (1 - 3 * κ / 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le hN1
        push_cast
        linarith only [heκ]
      _ = _ := by rw [Real.rpow_add hNpos, Real.rpow_mul_natCast hNpos.le]
  change (E.card : ℝ) ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (half_pos hH₀pos))
  calc
    _ ≤ 4 * (F ^ 2 * ((N : ℝ) * M ^ 2)) := htotal
    _ ≤ 4 * (((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) :=
      mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = (H₀ / 2) ^ 2 * (16 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) := by
      dsimp only [H₀]
      field_simp
      ring

#print axioms ChenRoughQuantitativeBox39.prime_exclusions
#print axioms ChenRoughQuantitativeBox39.box_few_rough_log_witnesses

end ChenRoughQuantitativeBox39

