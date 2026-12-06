import Chen39NextPositive

/-!
The genuine weight and logarithmic block estimates follow the Apache-2.0
Goldbach proof at `de423746b17cfa099340988b7f9f45a04039cdf6` and the local
`Chen39NextPositiveBlocks` strengthening. We retain the selected sieve rank
and the actual weight in the block conclusion.
-/

namespace ChenCommonRoughLeft

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel ChenSquareSample.SieveFourier
open ChenSquareSample.ChenSieve
open Chen39NextPositive
open scoped Classical Topology

open private Chen39NextPositive.convolution_as_pairs Chen39NextPositive.block_square_energy
  Chen39NextPositive.scale_log_le_three_block_log from Chen39NextPositive

/-- The genuine Chen sieve weight from the finite block at rank `k`. -/
noncomputable def genuineBlockWeight (N k : ℕ) : ℕ → ℝ :=
  onBlock N (genuine (3 * N) (smallCut (3 * N) k))

/-- The support of one genuine weight in the original right half window. -/
noncomputable def rightBlockSupport (N k : ℕ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter fun p => genuineBlockWeight N k p ≠ 0

theorem mem_rightBlockSupport {N k p : ℕ} :
    p ∈ rightBlockSupport N k ↔
      p ∈ Icc (N + N / 2 + 1) (2 * N) ∧ genuineBlockWeight N k p ≠ 0 :=
  mem_filter

/-- Chen primes in the right half window with both left forms rough to `N^α`. -/
noncomputable def rightRoughChens (N : ℕ) (α : ℝ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter fun p =>
    IsChen p ∧ p % 6 = 5 ∧
      ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℝ) ≤ (N : ℝ) ^ α → ¬ ℓ ∣ p ∧ ¬ ℓ ∣ (p + 2)

theorem mem_rightRoughChens {N p : ℕ} {α : ℝ} :
    p ∈ rightRoughChens N α ↔
      p ∈ Icc (N + N / 2 + 1) (2 * N) ∧ IsChen p ∧ p % 6 = 5 ∧
        ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℝ) ≤ (N : ℝ) ^ α → ¬ ℓ ∣ p ∧ ¬ ℓ ∣ (p + 2) :=
  mem_filter

private theorem genuine_block_rough {N k : ℕ} (hα : 0 < rankAlpha k)
    (hThree : 3 ≤ smallCut (3 * N) k) (hPower : ((3 * N : ℕ) : ℝ) ^ rankAlpha k ≤ smallCut (3 * N) k) :
    rightBlockSupport N k ⊆ rightRoughChens N (rankAlpha k) := by
  intro p hp
  obtain ⟨hWindow, hWeight⟩ := mem_rightBlockSupport.mp hp
  let w := smallCut (3 * N) k
  have hGenuine : genuine (3 * N) w p ≠ 0 := by
    intro h
    simp [genuineBlockWeight, onBlock, show genuine (3 * N) (smallCut (3 * N) k) p = 0 from h] at hWeight
  obtain ⟨_, hChen, hClean, hClean₂⟩ := genuine_support hGenuine
  have hTwo : (2 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨by omega, by decide⟩
  have hThreePrime : (3 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hThree, by decide⟩
  have hp₂ : p % 2 ≠ 0 := fun h => hClean 2 hTwo (Nat.dvd_of_mod_eq_zero h)
  have hp₃ : p % 3 ≠ 0 := fun h => hClean 3 hThreePrime (Nat.dvd_of_mod_eq_zero h)
  have hpAdd₃ : (p + 2) % 3 ≠ 0 := fun h => hClean₂ 3 hThreePrime (Nat.dvd_of_mod_eq_zero h)
  have hp₃One : p % 3 ≠ 1 := by
    intro h
    apply hpAdd₃
    rw [Nat.add_mod, h]
  have hp₆ : p % 6 = 5 := by
    have hOdd : p % 6 % 2 ≠ 0 := by
      rwa [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)]
    have h₃ : p % 6 % 3 ≠ 0 := by
      rwa [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
    have h₁ : p % 6 % 3 ≠ 1 := by
      rwa [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)]
    have hlt := Nat.mod_lt p (by decide : 0 < 6)
    generalize p % 6 = r at hOdd h₃ h₁ hlt ⊢
    interval_cases r <;> simp_all
  have hCut : (N : ℝ) ^ rankAlpha k ≤ (w : ℝ) := by
    exact (Real.rpow_le_rpow (Nat.cast_nonneg N)
      (Nat.cast_le.mpr (by omega : N ≤ 3 * N)) hα.le).trans hPower
  refine mem_rightRoughChens.mpr ⟨hWindow, hChen, hp₆, ?_⟩
  intro ℓ hℓ hℓPower
  have hℓMem : ℓ ∈ w.primesLE := Nat.mem_primesLE.mpr
    ⟨Nat.cast_le.mp (hℓPower.trans hCut), hℓ⟩
  exact ⟨hClean ℓ hℓMem, hClean₂ ℓ hℓMem⟩

private theorem triples_tend_atTop : Tendsto (fun N : ℕ => 3 * N) atTop atTop :=
  tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun N hN => by omega))

set_option maxHeartbeats 800000 in
private theorem logarithmic_genuine_block :
    ∃ k : ℕ, 0 < rankAlpha k ∧ ∃ κ c K G : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ K ∧ 0 < G ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
        let ν := genuineBlockWeight N k
        ∃ m u v : ℕ → ℝ,
          3 ≤ smallCut (3 * N) k ∧
          ((3 * N : ℕ) : ℝ) ^ rankAlpha k ≤ smallCut (3 * N) k ∧
          (∀ n, 0 ≤ ν n ∧ 0 ≤ m n) ∧
          (∀ n, m n + u n - v n ≤ ν n) ∧
          (∀ n, n ∉ Ioc N (2 * N) → u n = 0 ∧ ν n + m n = 0) ∧
          (∀ n ∈ Ioc N (2 * N), |u n| ≤ (N : ℝ) ^ e ∧ |ν n + m n| ≤ (N : ℝ) ^ e) ∧
          FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
          (∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
          (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N ∧
          ∀ T : ℕ, 5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) → T % 6 = 4 →
            c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * ((3 * N : ℕ) : ℝ) / (K * scaleLog N) ^ 4 +
              pairValue T v (fun n => ν n + m n) ≤ pairValue T m m := by
  classical
  obtain ⟨c₀,η,τ,K,hc₀,hη,hη',hτ,hτ',hpositive⟩ := positive_parameters
  obtain ⟨Cw,c,hCw,hc,hwindows⟩ := physical_block
  obtain ⟨C₀,D,hC₀,hphys⟩ := physical_presieve 2
  obtain ⟨U,s,hU,hmeans⟩ := mean_parameters
  let σ := τ/32
  have hσ : 0<σ := by dsimp only [σ]; positivity
  have hσ' : σ≤1/32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ,hκ,hκ',hmedium⟩ := medium_fourier hσ hσ'
  let b := D+3
  let A := U+Cw
  have hA : 1≤A := by dsimp only [A]; linarith only [hCw,hU]
  let j := min (κ/4) (min (η/16) (τ/16))
  have hj : 0<j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨q,rank⟩ := (choose_rank hc hCw hc₀ hC₀ hA hj b s D).exists
  obtain ⟨hq,hθ,hθloss,hθ₁,hα,hα',hℓ,hℓγ,hℓj,hC,hδ,hδ',hbudget⟩ := rank
  let θ := rankTheta q
  let α := rankAlpha q
  let ℓ := rankExtent b q
  let C := A*(q:ℝ)^s
  let G := 5*C^3
  let a := c₀*α^2
  let δ := rankError Cw c q
  have hCp : 0<C := zero_lt_one.trans_le hC
  have hG : 0<G := by dsimp only [G]; positivity
  have ha : 0<a := mul_pos hc₀ (sq_pos_of_pos hα)
  have hα₁ : α≤1 := by change 2*α<1/262144 at hα'; linarith only [hα']
  have hℓκ : ℓ<κ/4 := hℓj.trans_le (min_le_left ..)
  have hℓη : ℓ<η/16 := hℓj.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hℓτ : ℓ<τ/16 := hℓj.trans_le ((min_le_right ..).trans (min_le_right ..))
  let ρ := min (α/2) (min (η/32) (τ/32))
  have hρ : 0<ρ := lt_min (half_pos hα) (lt_min (by positivity) (by positivity))
  have hρα : ρ<α := (min_le_left ..).trans_lt (half_lt_self hα)
  have hρη : ρ≤η/32 := (min_le_right ..).trans (min_le_left ..)
  have hρτ : ρ≤τ/32 := (min_le_right ..).trans (min_le_right ..)
  have hρ' : ρ≤1/32 := by linarith only [hρη,hη']
  obtain ⟨W₀,hcore⟩ := hwindows hq hθloss hθ₁
  let W := max W₀ K
  have hW : W₀ ≤ W := le_max_left _ _
  have hWK : K ≤ W := le_max_right _ _
  have hinc : U*(q:ℝ)^s≤C := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw≤C := (le_add_of_nonneg_left (zero_le_one.trans hU)).trans (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q:=q) (b:=b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k,hk,hk',hrows⟩ := fourier_rows (q:=q) (b:=b) (η:=η) (τ:=τ) hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hγ : 0<arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q≤1/128 := by unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q≤1/32 := by linarith only [hα']
  obtain ⟨v,hv,hv',hfour⟩ := block_fourier (q:=q) (b:=b) (η:=η) (τ:=τ) hk hk' hC hγ hγ' hα hα₂
  obtain ⟨J, hJ, hDensity⟩ := ChenSquareSample.ChenMinor.uniform_log_density_four
  obtain ⟨G₁, hG₁, hMass⟩ := genuine_block_mass hα
  refine ⟨q, hα, v, a ^ 2 / 128, J, G₁, hv, hv', by positivity, hJ, hG₁, ?_⟩
  intro e he
  let ε := a^2/(256*(G+1))
  have hε : 0<ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W,triples_tend_atTop.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q:=q) hη hη' hτ hτ' hα' K,hnum,hcore,hrows,hfour,
    block_energy (η:=η) (τ:=τ) (b:=b) (q:=q) he hC hδ hδ',triples_tend_atTop.eventually hphys,model_pair_lower,
    triples_tend_atTop.eventually (square_density hε),eventually_ge_atTop (5:ℕ),hMass]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hN mass
  let B := 3*N
  let w := smallCut B q
  let z := roughCut B η
  let y := middleCut B τ
  let m := modelScalar B q η τ
  let L := Real.log B
  have hB : 1<B := by dsimp only [B]; omega
  have hL : 0≤L := Real.log_natCast_nonneg _
  have hBN : B≤4*N := by dsimp only [B]; omega
  have hNB : N≤B := by dsimp only [B]; omega
  have hBplus : 2*N+2≤B := by dsimp only [B]; omega
  have sb : SieveBounds N B q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hq hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have co : CoreBounds N B q b η τ C δ := physical b W K η τ C hW sm sc sb hCW hδ' hA' hU' hV'
  have hf := fft W K δ sm sb co hA' hU' hV' (rows W K C sm sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  have hm : a*L≤ m := hpositive hB hα sm sc sb
  have hm' := (mul_nonneg ha.le hL).trans hm
  have hegy := energy W sm hm' co
  let ν := genuineBlockWeight N q
  let g := fun n => m*roughWeight (2*N) w n
  let u := onBlock N (fun n => blockRaw B q b η τ n-blockCore B q b η τ n)
  let debit' := onBlock N (debit B z w b q C δ)
  have hw : 2≤w := (show 2≤ max W 3 from (by decide : 2≤3).trans (le_max_right W 3)).trans sm.lower
  have hz : 0<z := (show 0<w by omega).trans_le sb.w_z
  refine ⟨g, u, debit', (le_max_right W 3).trans sm.lower, sm.lower_power, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_,mul_nonneg hm' (rough_weight_bounds ..).1⟩
    by_cases hn : n∈Ioc N (2*N)
    · exact (genuine_bounds hL w n).1.trans_eq (show ν n=genuine B w n from ite_eq_left hn).symm
    · change 0≤onBlock N (genuine B w) n; rw [onBlock,ite_eq_right hn]
  · intro n
    exact lower_on_block N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) _ _ co.lower co.approx n
  · intro n hn
    have hν : ν n=0 := ite_eq_right hn
    have hg : roughWeight (2*N) w n=0 := (rough_on_block N w n).trans (ite_eq_right hn)
    refine ⟨ite_eq_right hn,?_⟩
    change ν n+m*roughWeight (2*N) w n=0
    rw [hν,hg,mul_zero,add_zero]
  · intro n hn
    change |onBlock N _ n|≤_ ∧ _
    rw [onBlock,ite_eq_left hn]
    exact hegy n hn
  · exact hf.congr (fun n hn => (ite_eq_left hn).symm)
  · intro n
    change onBlock N (genuine B w) n ≤ Real.log (B : ℝ)
    by_cases hn : n ∈ Ioc N (2 * N)
    · simpa only [onBlock, ite_eq_left hn] using (genuine_bounds hL w n).2
    · simpa only [onBlock, ite_eq_right hn] using hL
  · have hh := mass w hw sm.cutoff sm.small_log
    refine (le_of_eq ?_).trans hh
    exact sum_congr rfl (fun n hn => ite_eq_left hn)
  · intro T hl hu hT
    let V := density (forbidden T) w
    have hden := hDensity B w T (sb.w_z.trans sb.z_B) hT
    change 1 / (J * scaleLog N) ^ 4 ≤ V at hden
    have hD := scale_log_pos N
    have hJ' : 0 < J := zero_lt_one.trans_le hJ
    have hV : 0 ≤ V := (show 0 ≤ 1 / (J * scaleLog N) ^ 4 by positivity).trans hden
    have hmodel := hm₀ T w m sm.cutoff hl hu hT
    have hdebit := hb₀ T w b q (partners B T w) α δ hT hw sm.cutoffB (le_refl b) (Subset.rfl) hα hα₁ sm.small_log hδ
    have hsquare := hs₀ T z w hT (sb.w_z.trans sb.z_B) sb.z_min
    have hmargin := pair_margin (N:=N) (B:=B) (T:=T) (w:=w) (z:=z) (b:=b) (K:=q) (D:=D) C C₀ G a δ α m
      hBplus hBN hz hL hCp.le hC₀.le hG.le ha.le hδ hα hm co.scalar hV hmodel hdebit hsquare hbudget
    have hbase : a^2/128*L^2*(B:ℝ)/(J*scaleLog N)^4 ≤ a^2/128*L^2*(B:ℝ)*V := by
      simpa only [div_eq_mul_inv, one_mul] using
        (mul_le_mul_of_nonneg_left hden (show 0 ≤ a^2/128*L^2*(B:ℝ) by positivity))
    exact (add_le_add hbase (le_refl _)).trans hmargin


private def targetBand (N : ℕ) : Finset ℕ :=
  (range (N / 24)).image (fun j => 6 * (N / 2 + 1 + j) + 4)

private theorem target_band_size {N : ℕ} (hN : 48 ≤ N) :
    (N : ℝ) / 48 ≤ ((targetBand N).card : ℝ) := by
  have hCard : (targetBand N).card = N / 24 := by
    rw [targetBand, card_image_of_injective _ (fun i j h => by omega), card_range]
  have hCast : (N : ℝ) ≤ 48 * ((targetBand N).card : ℝ) := by
    exact_mod_cast (show N ≤ 48 * (targetBand N).card by rw [hCard]; omega)
  linarith

private theorem target_band_geometry {N T : ℕ} (hN : 48 ≤ N) (hT : T ∈ targetBand N) :
    3 * N < T ∧ 4 * T ≤ 7 * (2 * N) ∧ T % 6 = 4 ∧ T ∈ range (4 * N + 1) := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
  have hj' := mem_range.mp hj
  exact ⟨by omega, by omega, by omega, mem_range.mpr (by omega)⟩

private theorem eventually_target_error_cap (κ e : ℝ) (hGap : 0 < 2 * κ - 4 * e) :
    ∀ᶠ N : ℕ in atTop, 48 ≤ N ∧ ∀ u w : ℕ → ℝ,
      (∀ a, a ∉ Ioc N (2 * N) → u a = 0 ∧ w a = 0) →
      (∀ a ∈ Ioc N (2 * N), |w a| ≤ (N : ℝ) ^ e) →
      FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) →
      (∑ T ∈ targetBand N, |pairValue T u w|) ≤ ((targetBand N).card : ℝ) * (N : ℝ) ^ (1 - e) / 2 := by
  have hGrow := (tendsto_rpow_atTop hGap).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (48 : ℕ), hGrow.eventually_ge_atTop 192] with N hN hLarge
  refine ⟨hN, ?_⟩
  intro u w hOut hIn hFourier
  let S := targetBand N
  let E (T : ℕ) := pairValue T u w
  let x : ℝ := N
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hSquare : (∑ T ∈ S, E T ^ 2) ≤ x ^ (3 - 2 * κ + 2 * e) := by
    have hSub : S ⊆ range (4 * N + 1) := fun T hT => (target_band_geometry hN hT).2.2.2
    calc
      _ ≤ ∑ T ∈ range (4 * N + 1), E T ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hSub (fun T _ _ => sq_nonneg _)
      _ ≤ (x ^ (1 - κ)) ^ 2 * (∑ a ∈ Ioc N (2 * N), w a ^ 2) :=
        block_convolution_energy N u w (fun a ha => (hOut a ha).1) (fun a ha => (hOut a ha).2) hFourier
      _ ≤ (x ^ (1 - κ)) ^ 2 * x ^ (1 + 2 * e) :=
        mul_le_mul_of_nonneg_left (Chen39NextPositive.block_square_energy N e (by omega) w hIn) (sq_nonneg _)
      _ = _ := by
        rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
        congr 1
        push_cast
        ring
  have hPad : x ^ (3 - 2 * κ + 2 * e) ≤ (S.card : ℝ) * (x ^ (1 - e)) ^ 2 / 4 := by
    have hLarge' : (192 : ℝ) ≤ x ^ (2 * κ - 4 * e) := hLarge
    have hScaled : x ^ (3 - 2 * κ + 2 * e) ≤ x ^ (3 - 2 * e) / 192 := by
      apply (le_div_iff₀ (show (0 : ℝ) < 192 by norm_num)).mpr
      calc
        _ ≤ x ^ (3 - 2 * κ + 2 * e) * x ^ (2 * κ - 4 * e) :=
          mul_le_mul_of_nonneg_left hLarge' (by positivity)
        _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
    calc
      _ ≤ x ^ (3 - 2 * e) / 192 := hScaled
      _ = (x / 48) * (x ^ (1 - e)) ^ 2 / 4 := by
        rw [← Real.rpow_mul_natCast hx.le]
        have h: x ^ (3 - 2 * e) = x * x ^ ((1 - e) * ((2 : ℕ) : ℝ)) := by
          nth_rewrite 2 [← Real.rpow_one x]
          rw [← Real.rpow_add hx]
          congr 1
          push_cast
          ring
        rw [h]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (target_band_size hN) (sq_nonneg _)) (by norm_num)
  have hCS : (∑ T ∈ S, |E T|) ^ 2 ≤ (S.card : ℝ) * ∑ T ∈ S, E T ^ 2 := by
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) S
      (r := fun T => |E T|) (f := fun _ => 1) (g := fun T => E T ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun T _ => by simp [sq_abs])
  change (∑ T ∈ S, |E T|) ≤ (S.card : ℝ) * x ^ (1 - e) / 2
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
  calc
    _ ≤ (S.card : ℝ) * ∑ T ∈ S, E T ^ 2 := hCS
    _ ≤ (S.card : ℝ) * ((S.card : ℝ) * (x ^ (1 - e)) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (hSquare.trans hPad) (by positivity)
    _ = _ := by ring

private theorem sum_convolution_le_right_support (N k : ℕ) (S : Finset ℕ) {G : ℝ}
    (hT : ∀ T ∈ S, 3 * N < T)
    (hν₀ : ∀ n, 0 ≤ genuineBlockWeight N k n)
    (hWeight : ∀ n, genuineBlockWeight N k n ≤ Real.log ((3 * N : ℕ) : ℝ))
    (hMass : (∑ n ∈ Ioc N (2 * N), genuineBlockWeight N k n) ≤ G * (N : ℝ) / scaleLog N) :
    (∑ T ∈ S, pairValue T (genuineBlockWeight N k) (genuineBlockWeight N k)) ≤
      2 * G * (N : ℝ) * ((rightBlockSupport N k).card : ℝ) := by
  let I := Ioc N (2 * N)
  let R := rightBlockSupport N k
  let ν := genuineBlockWeight N k
  let rightWeight : ℕ → ℝ := fun p => if p ∈ R then ν p else 0
  have hνOut (n : ℕ) (hn : n ∉ I) : ν n = 0 := by
    exact ite_eq_right hn
  have hNonneg (p : ℕ) : 0 ≤ rightWeight p := by
    dsimp only [rightWeight]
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
      · have hmem : p ∈ R := mem_rightBlockSupport.mpr
          ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp hp).2⟩, hpZero⟩
        rw [show rightWeight p = ν p from ite_eq_left hmem]
        exact le_add_of_nonneg_right (mul_nonneg (hν₀ p) (hNonneg q))
      · have hmem : q ∈ R := mem_rightBlockSupport.mpr
          ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp hq).2⟩, hqZero⟩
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
  change (∑ T ∈ S, pairValue T ν ν) ≤ 2 * G * (N : ℝ) * (R.card : ℝ)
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

set_option maxHeartbeats 800000 in
/-- A fixed rank supplies one genuine support sequence with a logarithm-square
lower bound. The rank is fixed before the window scale. -/
theorem right_genuine_block_log_two :
    ∃ k : ℕ, 0 < rankAlpha k ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      rightBlockSupport N k ⊆ rightRoughChens N (rankAlpha k) ∧
        c * (N : ℝ) / scaleLog N ^ 2 ≤ ((rightBlockSupport N k).card : ℝ) := by
  obtain ⟨k, hα, κ, c, K, G, hκ, _, hc, hK, hG, hBlock⟩ := logarithmic_genuine_block
  let e : ℝ := κ / 8
  have he : 0 < e := by dsimp [e]; positivity
  have hGap : 0 < 2 * κ - 4 * e := by dsimp [e]; linarith
  have hKPos : 0 < K := zero_lt_one.trans_le hK
  let a : ℝ := c / (3 * K ^ 4)
  have ha : 0 < a := by dsimp [a]; positivity
  let b : ℝ := a / (192 * G)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨k, hα, b, hb, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBlock e he, eventually_target_error_cap κ e hGap,
    hLog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 he ha] with N hBlockN hLin hLogN hSmall
  obtain ⟨m, u, v, hThree, hPower, hPositive, hMinor, hOut, hPoint, hFourier, hWeight, hMass, hMain⟩ := hBlockN
  refine ⟨genuine_block_rough hα hThree hPower, ?_⟩
  let ν := genuineBlockWeight N k
  obtain ⟨hN, hLin⟩ := hLin
  let S := targetBand N
  let w : ℕ → ℝ := fun n => ν n + m n
  let D := scaleLog N
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let H := a * (N : ℝ) / D ^ 2
  have hD : 0 < D := scale_log_pos N
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 1 ≤ L := (show 1 ≤ Real.log (N : ℝ) from hLogN).trans
    (Real.log_le_log hx (Nat.cast_le.mpr (by omega)))
  have hH : 0 < H := by dsimp [H]; positivity
  have hLinSmall := hLin u w hOut (fun a ha' => (hPoint a ha').2) hFourier
  have hHGe : (N : ℝ) ^ (1 - e) ≤ H := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    calc
      _ ≤ (N : ℝ) ^ (1 - e) * (a * (N : ℝ) ^ e) := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = a * ((N : ℝ) ^ (1 - e) * (N : ℝ) ^ e) := by ring
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hFloor : H ≤ c * L ^ 2 * ((3 * N : ℕ) : ℝ) / (K * D) ^ 4 := by
    have hDLe : D ≤ 3 * L := Chen39NextPositive.scale_log_le_three_block_log hL
    have hD₂ : D ^ 2 / 9 ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ hD.le hDLe 2
      nlinarith only [h]
    calc
      _ = c * (D ^ 2 / 9) * ((3 * N : ℕ) : ℝ) / (K * D) ^ 4 := by
        dsimp only [H, a]
        push_cast
        field_simp [hKPos.ne', hD.ne']
        ring
      _ ≤ _ := by gcongr
  have hRow (T : ℕ) (hTMem : T ∈ S) : H + pairValue T u w ≤ pairValue T ν ν := by
    obtain ⟨hT, hu, hSix, _⟩ := target_band_geometry hN hTMem
    have hModel := hMain T (by omega) hu hSix
    change c * L ^ 2 * ((3 * N : ℕ) : ℝ) / (K * D) ^ 4 + pairValue T v w ≤ pairValue T m m at hModel
    have hSieve := lower_sieve_pair T ν m u v (fun a => (hPositive a).1) (fun a => (hPositive a).2) hMinor
    change pairValue T m m + pairValue T u w - pairValue T v w ≤ pairValue T ν ν at hSieve
    linarith only [hModel, hSieve, hFloor]
  have hEMinus : -((S.card : ℝ) * H / 2) ≤ ∑ T ∈ S, pairValue T u w := by
    have hLargeE : (∑ T ∈ S, |pairValue T u w|) ≤ (S.card : ℝ) * H / 2 :=
      hLinSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHGe (by positivity)) (by norm_num))
    calc
      _ ≤ -(∑ T ∈ S, |pairValue T u w|) := neg_le_neg hLargeE
      _ = ∑ T ∈ S, -|pairValue T u w| := by rw [sum_neg_distrib]
      _ ≤ _ := sum_le_sum fun T _ => neg_abs_le _
  have hSumOrder : (S.card : ℝ) * H + (∑ T ∈ S, pairValue T u w) ≤ ∑ T ∈ S, pairValue T ν ν := by
    calc
      _ = ∑ T ∈ S, (H + pairValue T u w) := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hRow
  have hMainLo : (N : ℝ) * H / 96 ≤ ∑ T ∈ S, pairValue T ν ν := by
    calc
      _ = ((N : ℝ) / 48) * H / 2 := by ring
      _ ≤ (S.card : ℝ) * H / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (target_band_size hN) hH.le) (by norm_num)
      _ ≤ _ := by linarith only [hSumOrder, hEMinus]
  have hUpper := sum_convolution_le_right_support N k S
    (fun T hT => (target_band_geometry hN hT).1)
    (fun n => (hPositive n).1) hWeight hMass
  apply le_of_mul_le_mul_right _ (show 0 < 2 * G * (N : ℝ) by positivity)
  calc
    _ = (N : ℝ) * H / 96 := by
      dsimp only [b, H, D]
      field_simp [hG.ne', hD.ne']
      ring
    _ ≤ 2 * G * (N : ℝ) * ((rightBlockSupport N k).card : ℝ) := hMainLo.trans hUpper
    _ = _ := by ring

/-- A uniform polynomial prime-divisor cutoff and a two-logarithm lower bound. -/
theorem right_rough_chens_log_two :
    ∃ α c : ℝ, 0 < α ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((rightRoughChens N α).card : ℝ) := by
  obtain ⟨k, hα, c, hc, N₀, h⟩ := right_genuine_block_log_two
  refine ⟨rankAlpha k, c, hα, hc, N₀, ?_⟩
  intro N hN
  exact (h N hN).2.trans (Nat.cast_le.mpr (card_le_card (h N hN).1))

/-- The same genuine support bound with the ordinary logarithm. -/
theorem right_genuine_block_log_sq :
    ∃ k : ℕ, 0 < rankAlpha k ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      rightBlockSupport N k ⊆ rightRoughChens N (rankAlpha k) ∧
        c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ ((rightBlockSupport N k).card : ℝ) := by
  obtain ⟨k, hα, c, hc, N₀, hCount⟩ := right_genuine_block_log_two
  refine ⟨k, hα, c / 25, by positivity, eventually_atTop.mp ?_⟩
  have hLogGrowth := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop N₀, hLogGrowth.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with N hN hLogN hOne
  obtain ⟨hSubset, hCountN⟩ := hCount N hN
  have hNReal : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hOne
  have hx : 0 < (N : ℝ) := zero_lt_one.trans_le hNReal
  have hLog : 1 ≤ Real.log (N : ℝ) := hLogN
  have hCompare := Real.log_le_log (show 0 < 3 * (N : ℝ) + 1 by positivity)
    (show 3 * (N : ℝ) + 1 ≤ 4 * (N : ℝ) by linarith)
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx.ne'] at hCompare
  have hScale : scaleLog N ≤ 5 * Real.log (N : ℝ) := by
    unfold scaleLog
    push_cast
    linarith only [hCompare, hLog, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hSquares : scaleLog N ^ 2 ≤ 25 * Real.log (N : ℝ) ^ 2 := by
    calc
      _ ≤ (5 * Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ (scale_log_pos N).le hScale 2
      _ = _ := by ring
  have hLogPos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hLog
  refine ⟨hSubset, ?_⟩
  calc
    _ = c * (N : ℝ) / (25 * Real.log (N : ℝ) ^ 2) := by field_simp [hLogPos.ne']
    _ ≤ c * (N : ℝ) / scaleLog N ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (scale_log_pos N)) hSquares
    _ ≤ _ := hCountN

#print axioms right_genuine_block_log_two
#print axioms right_rough_chens_log_two
#print axioms right_genuine_block_log_sq

end ChenCommonRoughLeft
