import Mathlib
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-!
# A logarithmic Chen convolution lower bound

The construction of the four weights in logarithmic_block is adapted from
the Apache-2.0 proof of ChenSquareSample.ChenMinor.block_saving in the
Goldbach project, snapshot de423746b17cfa099340988b7f9f45a04039cdf6.
It retains the upper bound on the genuine weight and uses the Euler
product comparison at exponent twenty before the final power estimate.
-/

namespace ChenSquareSample.ChenMinor

open Finset Filter BrunCut RoughModel WindowModel SieveFourier ChenSieve
open scoped Topology

private theorem triple_nat_tends : Tendsto (fun N : ℕ => 3*N) atTop atTop :=
  tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun a ha => show n ≤ 3 * a by omega))

private theorem log_forbidden_admissible {n : ℕ} (hn : Nat.mod n 6 = 4) (p : ℕ) (hp : p.Prime) :
    (forbidden n p).card ≤ 4 ∧ localMass (forbidden n) p ≤ 4/5 := by
  have hcard : (forbidden n p).card ≤ 4 := by
    have h₁ := card_insert_le (0:ZMod p) ({-2,(n:ZMod p),(n:ZMod p)+2} : Finset (ZMod p))
    have h₂ := card_insert_le (-2:ZMod p) ({(n:ZMod p),(n:ZMod p)+2} : Finset (ZMod p))
    have h₃ := card_insert_le (n:ZMod p) ({(n:ZMod p)+2} : Finset (ZMod p))
    simp only [card_singleton] at h₃
    unfold forbidden
    omega
  refine ⟨hcard,?_⟩
  have hdec : 6*(n/6)+Nat.mod n 6 = n := Nat.div_add_mod n 6
  rw [hn] at hdec
  by_cases h2 : p=2
  · subst p
    have nc : (n:ZMod 2) = 0 := by
      exact (ZMod.natCast_eq_natCast_iff' n 0 2).mpr (by omega)
    have cc : (forbidden n 2).card = 1 := by unfold forbidden; rw [nc]; decide
    norm_num [localMass,cc]
  by_cases h3 : p=3
  · subst p
    have nc : (n:ZMod 3) = 1 := by
      exact (ZMod.natCast_eq_natCast_iff' n 1 3).mpr (by omega)
    have cc : (forbidden n 3).card = 2 := by unfold forbidden; rw [nc]; decide
    norm_num [localMass,cc]
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 5 ≤ p)
  change ((forbidden n p).card:ℝ)/(p:ℝ) ≤ 4/5
  rw [div_le_div_iff₀ (by linarith : (0:ℝ)<p) (by norm_num)]
  have hc : ((forbidden n p).card:ℝ) ≤ 4 := by exact_mod_cast hcard
  linarith


private theorem log_density_nonnegative (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ)
    (hr : ∀ p,p.Prime → localMass R p≤4/5) : 0≤density R z := by
  apply prod_nonneg
  intro p hp
  linarith only [hr p (Nat.prime_of_mem_primesLE hp)]


theorem uniform_log_density :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ B w T : ℕ, w ≤ B → T % 6 = 4 →
      1 / (K * (1 + Real.log ((B : ℝ) + 1))) ^ 20 ≤ density (forbidden T) w := by
  obtain ⟨K, hK, hKbound⟩ := prime_product_band
  refine ⟨K, hK, ?_⟩
  intro B w T hw hT
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let V := density (forbidden T) w
  have hV : 0 ≤ V := log_density_nonnegative _ _ (fun p hp => (log_forbidden_admissible hT p hp).2)
  have hzero : density (forbidden T) 0 = 1 := by simp [density]
  have hcut := density_cut (forbidden T) (Nat.zero_le w) (log_forbidden_admissible hT)
  rw [hzero] at hcut
  have hlogB : 0 ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
  have hlogW : Real.log ((w : ℝ) + 1) ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hw 1)
  have hband : primeProduct (w.primesLE \ (0 : ℕ).primesLE) ≤ K * (1 + Real.log ((B : ℝ) + 1)) := by
    have h := hKbound w 0 (Nat.zero_le w)
    simp only [Nat.cast_zero, zero_add, Real.log_one, add_zero, div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hprod : 0 ≤ primeProduct (w.primesLE \ (0 : ℕ).primesLE) := by
    unfold primeProduct
    apply Finset.prod_nonneg
    intro p hp
    have hp' := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    positivity
  apply (div_le_iff₀ (show 0 < (K * (1 + Real.log ((B : ℝ) + 1))) ^ 20 by positivity)).mpr
  exact hcut.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprod hband 20) hV)

def LogBlockSaving : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∃ ν m u v : ℕ → ℝ,
    (∀ n, 0 ≤ ν n ∧ 0 ≤ m n) ∧ (∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n) ∧
    (∀ n, m n + u n - v n ≤ ν n) ∧
    (∀ n, n ∉ Ioc N (2*N) → u n = 0 ∧ ν n + m n = 0) ∧
    (∀ n ∈ Ioc N (2*N), |u n| ≤ (N:ℝ)^e ∧ |ν n + m n| ≤ (N:ℝ)^e) ∧
    FourierBound (Ioc N (2*N)) u ((N:ℝ)^(1-κ)) ∧
    (∀ n, ν n ≤ Real.log ((3*N : ℕ) : ℝ)) ∧
    ∀ T : ℕ, 5*(2*N) ≤ 4*T → 4*T ≤ 7*(2*N) → T % 6 = 4 →
      c * (Real.log ((3*N : ℕ) : ℝ))^2 * ((3*N : ℕ) : ℝ) /
        (K * (1 + Real.log (((3*N : ℕ) : ℝ) + 1)))^20 +
        pairValue T v (fun n => ν n + m n) ≤ pairValue T m m


theorem logarithmic_block : LogBlockSaving := by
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
  have hW : W₀≤W := le_max_left ..
  have hWK : K≤W := le_max_right ..
  have hinc : U*(q:ℝ)^s≤C := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw≤C := (le_add_of_nonneg_left (zero_le_one.trans hU)).trans (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q:=q) (b:=b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k,hk,hk',hrows⟩ := fourier_rows (q:=q) (b:=b) (η:=η) (τ:=τ) hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hγ : 0<arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q≤1/128 := by unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q≤1/32 := by linarith only [hα']
  obtain ⟨v,hv,hv',hfour⟩ := block_fourier (q:=q) (b:=b) (η:=η) (τ:=τ) hk hk' hC hγ hγ' hα hα₂
  obtain ⟨J, hJ, hDensity⟩ := uniform_log_density
  refine ⟨v,hv,hv',a^2/128,J,by positivity,hJ,?_⟩
  intro e he
  let ε := a^2/(256*(G+1))
  have hε : 0<ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W,triple_nat_tends.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q:=q) hη hη' hτ hτ' hα' K,hnum,hcore,hrows,hfour,
    block_energy (η:=η) (τ:=τ) (b:=b) (q:=q) he hC hδ hδ',triple_nat_tends.eventually hphys,model_pair_lower,
    triple_nat_tends.eventually (square_density hε),eventually_ge_atTop (5:ℕ)]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hN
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
  refine ⟨ν,g,u,debit',?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro n
    refine ⟨?_,mul_nonneg hm' (rough_weight_bounds ..).1⟩
    by_cases hn : n∈Ioc N (2*N)
    · exact (genuine_bounds hL w n).1.trans_eq (show ν n=genuine B w n from ite_eq_left hn).symm
    · change 0≤onBlock N (genuine B w) n; rw [onBlock,ite_eq_right hn]
  · intro n hn
    have hg : genuine B w n≠0 := by intro h; apply hn; by_cases h' : n∈Ioc N (2*N) <;> simp [ν,onBlock,h',h]
    exact ⟨(genuine_support hg).1,(genuine_support hg).2.1⟩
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
  · intro T hl hu hT
    let V := density (forbidden T) w
    have hV : 0≤V := log_density_nonnegative _ _ (fun p hp => (log_forbidden_admissible hT p hp).2)
    have hmodel := hm₀ T w m sm.cutoff hl hu hT
    have hdebit := hb₀ T w b q (partners B T w) α δ hT hw sm.cutoffB (le_refl b) (Subset.rfl) hα hα₁ sm.small_log hδ
    have hsquare := hs₀ T z w hT (sb.w_z.trans sb.z_B) sb.z_min
    have hmargin := pair_margin (N:=N) (B:=B) (T:=T) (w:=w) (z:=z) (b:=b) (K:=q) (D:=D) C C₀ G a δ α m
      hBplus hBN hz hL hCp.le hC₀.le hG.le ha.le hδ hα hm co.scalar hV hmodel hdebit hsquare hbudget
    have hden := hDensity B w T (sb.w_z.trans sb.z_B) hT
    have hbase : a^2/128*L^2*(B:ℝ)/(J*(1+Real.log ((B:ℝ)+1)))^20 ≤ a^2/128*L^2*(B:ℝ)*V := by
      simpa only [div_eq_mul_inv, one_mul] using
        (mul_le_mul_of_nonneg_left hden (show 0 ≤ a^2/128*L^2*(B:ℝ) by positivity))
    exact (add_le_add hbase (le_refl _)).trans hmargin

end ChenSquareSample.ChenMinor
