import Chen39NextPositiveSieve
import ChenHitsLogarithmic

/-!
# A logarithmic Chen block with its genuine weight mass retained

The construction below adapts the Apache-2.0 Chen block proof in the
Goldbach project, snapshot de423746b17cfa099340988b7f9f45a04039cdf6,
and its logarithmic strengthening in ChenHitsLogarithmic.
-/

namespace Chen39NextPositive

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel ChenSquareSample.SieveFourier
open ChenSquareSample.ChenSieve
open scoped Topology

private theorem triple_tendsto : Tendsto (fun N : ℕ => 3 * N) atTop atTop :=
  tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun a ha => show n ≤ 3 * a by omega))

def RoughLogBlockSaving : Prop :=
  ∃ κ c K G : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ K ∧ 0 < G ∧
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∃ ν m u v : ℕ → ℝ,
    (∀ n, 0 ≤ ν n ∧ 0 ≤ m n) ∧ (∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n ∧ n % 5 ≠ 0 ∧ n % 5 ≠ 3) ∧
    (∀ n, m n + u n - v n ≤ ν n) ∧
    (∀ n, n ∉ Ioc N (2 * N) → u n = 0 ∧ ν n + m n = 0) ∧
    (∀ n ∈ Ioc N (2 * N), |u n| ≤ (N : ℝ) ^ e ∧ |ν n + m n| ≤ (N : ℝ) ^ e) ∧
    FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
    (∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
    (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N ∧
    ∀ T : ℕ, 5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) → T % 6 = 4 →
      c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * ((3 * N : ℕ) : ℝ) / (K * scaleLog N) ^ 4 +
        pairValue T v (fun n => ν n + m n) ≤ pairValue T m m

theorem rough_logarithmic_block : RoughLogBlockSaving := by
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
  let W := max (max W₀ K) 5
  have hW : W₀≤W := (le_max_left _ _).trans (le_max_left _ _)
  have hWK : K≤W := (le_max_right _ _).trans (le_max_left _ _)
  have hW₅ : 5 ≤ W := le_max_right _ _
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
  refine ⟨v,a^2/128,J,G₁,hv,hv',by positivity,hJ,hG₁,?_⟩
  intro e he
  let ε := a^2/(256*(G+1))
  have hε : 0<ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W,triple_tendsto.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q:=q) hη hη' hτ hτ' hα' K,hnum,hcore,hrows,hfour,
    block_energy (η:=η) (τ:=τ) (b:=b) (q:=q) he hC hδ hδ',triple_tendsto.eventually hphys,model_pair_lower,
    triple_tendsto.eventually (square_density hε),eventually_ge_atTop (5:ℕ),hMass]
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
  let ν := onBlock N (genuine B w)
  let g := fun n => m*roughWeight (2*N) w n
  let u := onBlock N (fun n => blockRaw B q b η τ n-blockCore B q b η τ n)
  let debit' := onBlock N (debit B z w b q C δ)
  have hw : 2≤w := (show 2≤ max W 3 from (by decide : 2≤3).trans (le_max_right W 3)).trans sm.lower
  have hz : 0<z := (show 0<w by omega).trans_le sb.w_z
  refine ⟨ν,g,u,debit',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n
    refine ⟨?_,mul_nonneg hm' (rough_weight_bounds ..).1⟩
    by_cases hn : n∈Ioc N (2*N)
    · exact (genuine_bounds hL w n).1.trans_eq (show ν n=genuine B w n from ite_eq_left hn).symm
    · change 0≤onBlock N (genuine B w) n; rw [onBlock,ite_eq_right hn]
  · intro n hn
    have hg : genuine B w n≠0 := by intro h; apply hn; by_cases h' : n∈Ioc N (2*N) <;> simp [ν,onBlock,h',h]
    obtain ⟨hLarge, hChen, hClean, hClean₂⟩ := genuine_support hg
    have h₅ : (5 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr
      ⟨hW₅.trans ((le_max_left _ _).trans sm.lower), by decide⟩
    refine ⟨hLarge, hChen, fun h => hClean 5 h₅ (Nat.dvd_of_mod_eq_zero h), ?_⟩
    intro h
    exact hClean₂ 5 h₅ (Nat.dvd_of_mod_eq_zero (by omega))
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

#print axioms rough_logarithmic_block

end Chen39NextPositive

