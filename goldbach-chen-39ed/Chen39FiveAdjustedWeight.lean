import QuantRowsToJoint39Squarefree
import Chen39SmallCofactorSupport

/-! A single nonnegative prime weight in the fixed-power window, including
the branch on which 5 divides the second right shift. -/

namespace Chen39FiveAdjustedWeight

open Finset Filter ArithmeticFunction ChenSquareSample.BrunCut ChenAllResidueRows
open Chen39SymmetricSquareSieve Chen39SmallCofactorSupport ChenNearRightProductSquarefree
open QuantRowsToJoint39Assembly QuantRowsToJoint39Squarefree Sol39Chen
open scoped Classical
noncomputable section

open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg Chen39SymmetricSquareSieve.lambdaTwo_support
  Chen39SymmetricSquareSieve.lambdaTwo_upper Chen39SymmetricSquareSieve.log_mono_nat from
  Chen39SymmetricSquareSieve

def secondWeight (t : ℕ) : ℝ :=
  if 5 ∣ t then Real.log t * vonMangoldt (t / 5) else lambdaTwo t

def weight (q : ℕ) : ℝ :=
  (Real.log (q + 6 : ℕ) * vonMangoldt (q + 6)) * secondWeight (q + 8)

def mass (X n : ℕ) (γ : ℝ) : ℝ :=
  ∑ q ∈ squarefreeFixedPowerRight X n γ, weight q

private theorem second_nonneg (t : ℕ) : 0 ≤ secondWeight t := by
  unfold secondWeight
  split_ifs
  · exact mul_nonneg (Real.log_natCast_nonneg _) vonMangoldt_nonneg
  · exact Chen39SymmetricSquareSieve.lambdaTwo_nonneg _

private theorem five_length {t : ℕ} (hd : 5 ∣ t) (h : 5 < t) :
    t.primeFactorsList.length = 1 + (t/5).primeFactorsList.length := by
  let u := t/5
  have hu : 0 < u := by dsimp only [u]; omega
  have he : 5 * u = t := Nat.mul_div_cancel' hd
  change t.primeFactorsList.length = 1 + u.primeFactorsList.length
  conv_lhs => rw [← he]
  change cardFactors (5*u) = 1 + cardFactors u
  rw [cardFactors_mul (by decide) hu.ne', cardFactors_eq_one_iff_prime.mpr (by decide : (5:ℕ).Prime)]

private theorem log_prime_factor {X t r : ℕ} {γ : ℝ} (hX : 0 < X) (hr : r.Prime)
    (hd : r ∣ t) (hClean : Clean ⌊(X : ℝ)^γ⌋₊ t) :
    γ * Real.log X ≤ Real.log r := by
  have hl : ⌊(X : ℝ)^γ⌋₊ < r := by
    by_contra! hh
    exact hClean r (Nat.mem_primesLE.mpr ⟨hh,hr⟩) hd
  have hc : (⌊(X : ℝ)^γ⌋₊ : ℝ) + 1 ≤ r := by exact_mod_cast hl
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  rw [← Real.log_rpow hx]
  exact Real.log_le_log (Real.rpow_pos_of_pos hx _) ((Nat.lt_floor_add_one _).le.trans hc)

private theorem two_lower {X t : ℕ} {γ : ℝ} (hX : 0 < X) (hγ : 0 ≤ γ)
    (ht : 1 < t) (hsf : Squarefree t) (hClean : Clean ⌊(X : ℝ)^γ⌋₊ t)
    (h₂ : t.primeFactorsList.length ≤ 2) :
    (γ * Real.log X)^2 ≤ lambdaTwo t := by
  let l := γ * Real.log X
  have hl : 0 ≤ l := mul_nonneg hγ (Real.log_natCast_nonneg _)
  by_cases hp : t.Prime
  · have hlog := log_prime_factor hX hp (dvd_refl _) hClean
    have hs : 0 ≤ ∑ a ∈ t.divisors, vonMangoldt a * vonMangoldt (t/a) :=
      sum_nonneg fun a _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    unfold lambdaTwo
    rw [vonMangoldt_apply_prime hp]
    exact (pow_le_pow_left₀ hl hlog 2).trans (by linarith only [hs, sq (Real.log (t:ℝ))])
  · have h0 : 0 < t.primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr ht
    have h1 : t.primeFactorsList.length ≠ 1 := fun h => hp (cardFactors_eq_one_iff_prime.mp h)
    have hr := Nat.minFac_prime (by omega : t ≠ 1)
    obtain ⟨s, hs, h⟩ := two_factors_at_prime (by omega : 0 < t) (by omega) hr (Nat.minFac_dvd _)
    have ha := log_prime_factor hX hr (Nat.minFac_dvd _) hClean
    have hb := log_prime_factor hX hs (show s ∣ t by rw [h]; exact dvd_mul_left ..) hClean
    rw [h, lambdaTwo_mul_distinct_primes hr hs (h ▸ hsf)]
    have hp' := mul_le_mul ha hb hl (Real.log_natCast_nonneg _)
    have hz := mul_nonneg (Real.log_natCast_nonneg t.minFac) (Real.log_natCast_nonneg s)
    linarith only [hp', hz, sq l]

private theorem sq_parts {n q : ℕ} (h : Squarefree (fullProduct n q)) :
    Squarefree (q+6) ∧ Squarefree (q+8) := by
  have hD : (q+6)*(q+8) ∣ fullProduct n q :=
    (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  exact ⟨h.squarefree_of_dvd ((dvd_mul_right _ _).trans hD),
    h.squarefree_of_dvd ((dvd_mul_left _ _).trans hD)⟩

theorem support_shifts {q : ℕ} (hs : Squarefree (q+6)) (hs' : Squarefree (q+8))
    (hPos : 0 < weight q) :
    (q+6).Prime ∧ (q+8).primeFactorsList.length ≤ 2 := by
  have h₁ := pos_of_mul_pos_left hPos (second_nonneg _)
  have h₂ := pos_of_mul_pos_right hPos
    (mul_nonneg (Real.log_natCast_nonneg _) vonMangoldt_nonneg)
  refine ⟨Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, vonMangoldt_pos_iff.mp
      (pos_of_mul_pos_right h₁ (Real.log_natCast_nonneg _))⟩, ?_⟩
  unfold secondWeight at h₂
  split_ifs at h₂ with h5
  · have hu := Nat.squarefree_and_prime_pow_iff_prime.mp
      ⟨hs'.squarefree_of_dvd (Nat.div_dvd_of_dvd h5),
       vonMangoldt_pos_iff.mp (pos_of_mul_pos_right h₂ (Real.log_natCast_nonneg _))⟩
    rw [five_length h5 (by omega), Nat.primeFactorsList_prime hu]
    simp
  · exact Chen39SymmetricSquareSieve.lambdaTwo_support hs' h₂

theorem support {n q : ℕ} (hsf : Squarefree (fullProduct n q)) (hPos : 0 < weight q) :
    (q+6).Prime ∧ (q+8).primeFactorsList.length ≤ 2 :=
  support_shifts (sq_parts hsf).1 (sq_parts hsf).2 hPos

/-- Each true witness carries four full logarithmic factors on both branches. -/
theorem true_lower {X n q : ℕ} {γ : ℝ} (hX : 0 < X) (hγ : 0 ≤ γ)
    (hq : q ∈ squarefreeFixedPowerRight X n γ) (h₆ : (q+6).Prime)
    (h₈ : (q+8).primeFactorsList.length ≤ 2) :
    (γ * Real.log X)^4 ≤ weight q := by
  obtain ⟨hf, hsf⟩ := mem_filter.mp hq
  obtain ⟨_, _, _, _, _, _, _, _, h6, _, hsc, hsc', _⟩ := mem_filter.mp hf
  let l := γ * Real.log X
  have hl : 0 ≤ l := mul_nonneg hγ (Real.log_natCast_nonneg _)
  have ha := log_prime_factor hX h₆ (dvd_refl _) hsc
  have hRight : l^2 ≤ secondWeight (q+8) := by
    unfold secondWeight
    split_ifs with h5
    · have he := five_length h5 (by omega)
      have hU : 1 < (q+8)/5 := by omega
      have hlen : 0 < ((q+8)/5).primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr hU
      have hp := cardFactors_eq_one_iff_prime.mp (show ((q+8)/5).primeFactorsList.length = 1 by omega)
      have hscu : Clean ⌊(X : ℝ)^γ⌋₊ ((q+8)/5) := by
        simpa only [ChenSquareSample.ChenMinor.powerFloor, stripFive, ite_eq_left h5] using hsc'
      have hlog := log_prime_factor hX hp (dvd_refl _) hscu
      have hraw : l ≤ Real.log (q+8:ℕ) := hlog.trans
        (Chen39SymmetricSquareSieve.log_mono_nat (Nat.div_le_self _ _))
      rw [vonMangoldt_apply_prime hp, sq]
      exact mul_le_mul hraw hlog hl (Real.log_natCast_nonneg _)
    · apply two_lower hX hγ (by omega) (sq_parts hsf).2 _ h₈
      simpa only [ChenSquareSample.ChenMinor.powerFloor, stripFive, ite_eq_right h5] using hsc'
  unfold weight
  rw [vonMangoldt_apply_prime h₆, ← sq]
  have h := mul_le_mul (pow_le_pow_left₀ hl ha 2) hRight (sq_nonneg l) (sq_nonneg _)
  convert h using 1
  ring

theorem positive_mass_witness {X n : ℕ} {γ : ℝ} (hm : 0 < mass X n γ) :
    HasRepresentation n := by
  have hExists : ∃ q ∈ squarefreeFixedPowerRight X n γ, 0 < weight q := by
    by_contra! h
    exact (not_le_of_gt hm) (sum_nonpos h)
  obtain ⟨q,hq,hpos⟩ := hExists
  obtain ⟨hf,hsf⟩ := mem_filter.mp hq
  obtain ⟨_, hpI, hqC, hpC, _⟩ := mem_filter.mp hf
  have hh := (mem_Ioc.mp hpI).1
  have hsub : n - (n - q) = q := by omega
  refine ⟨n-q, mem_range.mpr (by omega), hpC, ?_⟩
  rw [hsub]
  exact ⟨hqC, support hsf hpos⟩

def successes (X n : ℕ) (γ : ℝ) : Finset ℕ :=
  (squarefreeFixedPowerRight X n γ).filter fun q =>
    (q+6).Prime ∧ (q+8).primeFactorsList.length ≤ 2

private theorem weight_nonneg (q : ℕ) : 0 ≤ weight q :=
  mul_nonneg (mul_nonneg (Real.log_natCast_nonneg _) vonMangoldt_nonneg) (second_nonneg _)

private theorem weight_upper {q B : ℕ} (hB : q+8 ≤ B) :
    weight q ≤ 2 * Real.log B ^ 4 := by
  let L := Real.log (B:ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have ha := Chen39SymmetricSquareSieve.log_mono_nat (show q+6 ≤ B by omega)
  have hb := Chen39SymmetricSquareSieve.log_mono_nat hB
  have h6 : Real.log (q+6:ℕ) * vonMangoldt (q+6) ≤ L^2 := by
    rw [sq]
    exact mul_le_mul ha (vonMangoldt_le_log.trans ha) vonMangoldt_nonneg hL
  have h8 : secondWeight (q+8) ≤ 2*L^2 := by
    unfold secondWeight
    split_ifs
    · have hc := Chen39SymmetricSquareSieve.log_mono_nat ((Nat.div_le_self (q+8) 5).trans hB)
      have hh := mul_le_mul hb (vonMangoldt_le_log.trans hc) vonMangoldt_nonneg hL
      linarith only [hh, sq_nonneg L, sq L]
    · exact Chen39SymmetricSquareSieve.lambdaTwo_upper hB
  exact (mul_le_mul h6 h8 (second_nonneg _) (sq_nonneg L)).trans_eq (by dsimp [L]; ring)

/-- The corrected mass on the same candidate family measures the number of
genuine witnesses to within constants on the full logarithm-four scale. -/
theorem mass_comparison {X : ℕ} (hX : 120 ≤ X) (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    (γ * Real.log X)^4 * ((successes X n γ).card : ℝ) ≤ mass X n γ ∧
    mass X n γ ≤ 2 * Real.log ((2*X:ℕ):ℝ)^4 * ((successes X n γ).card : ℝ) := by
  let S := successes X n γ
  have hEq : ∑ q ∈ S, weight q = mass X n γ := by
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    apply le_antisymm (le_of_not_gt ?_) (weight_nonneg _)
    intro hw
    exact hn (mem_filter.mpr ⟨hq, support (mem_filter.mp hq).2 hw⟩)
  have hlo (q : ℕ) (hq : q ∈ S) : (γ * Real.log X)^4 ≤ weight q := by
    obtain ⟨hq', ha, hb⟩ := mem_filter.mp hq
    exact true_lower (by omega) hγ hq' ha hb
  have hhi (q : ℕ) (hq : q ∈ S) : weight q ≤ 2 * Real.log ((2*X:ℕ):ℝ)^4 := by
    have hf := (mem_filter.mp (mem_filter.mp hq).1).1
    have hi := (mem_Ioc.mp (mem_filter.mp hf).1).2
    apply weight_upper
    omega
  rw [← hEq]
  exact ⟨by simpa [S, mul_comm] using sum_le_sum hlo, by simpa [S, mul_comm] using sum_le_sum hhi⟩

#print axioms true_lower
#print axioms positive_mass_witness
#print axioms mass_comparison

end
end Chen39FiveAdjustedWeight
