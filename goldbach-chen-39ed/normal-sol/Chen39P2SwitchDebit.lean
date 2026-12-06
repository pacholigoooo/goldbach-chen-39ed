import Chen39TripleBVReverseSieve

/-! Joining the marked and reversed debits on the same forward candidates. -/

namespace Chen39P2SwitchDebit

open Finset
open Chen39TripleSwitch
open Chen39TripleSwitchBV (highPrimes lowPrimes)
open Chen39TripleBVAssembly (switchStockWeight)
open scoped Classical

def switchValue (u : ℕ) : ℕ := 5 * u - 2

def singleLowTriple (Y t : ℕ) : Prop :=
  t.primeFactorsList.length = 3 ∧ smallCount Y t = 1

noncomputable def reverseDebit (Y : ℕ) (U : Finset ℕ) (sf : ℕ → Prop) : Finset ℕ :=
  U.filter fun u => sf u ∧ singleLowTriple Y (switchValue u)

noncomputable def markedTotal (Z Y : ℕ) (U : Finset ℕ) (weight : ℕ → ℝ) : ℝ :=
  ∑ r ∈ lowPrimes Z Y, ∑ u ∈ U with r ∣ switchValue u, weight u

private theorem not_zero_marks_three {Y t : ℕ} (hT : t < Y ^ 3) (hSf : Squarefree t) :
    ¬ (t.primeFactorsList.length = 3 ∧ smallCount Y t = 0) := by
  rintro ⟨hLen, hzero⟩
  obtain ⟨x, ⟨hx, hprod⟩, _⟩ := length_three_iff_unique_ordered.mp hLen
  have hSfX : Squarefree (product x) := hprod.symm ▸ hSf
  have hCount : smallCount Y (product x) = 0 := by rwa [hprod]
  have hxr := (smallCount_three hx hSfX).2.mp hCount
  have hxs := hxr.trans hx.2.1
  have hxv := hxs.trans hx.2.2
  have h3 : Y ^ 3 ≤ product x := by
    simpa only [pow_succ, pow_zero, one_mul, product] using Nat.mul_le_mul (Nat.mul_le_mul hxr hxs) hxv
  exact (not_le_of_gt hT) (hprod ▸ h3)

private theorem low_marks_eq {Z Y t : ℕ} (ht : 0 < t)
    (hZ : ∀ p ∈ t.primeFactors, Z ≤ p) :
    t.primeFactors.filter (· < Y) = (lowPrimes Z Y).filter (· ∣ t) := by
  ext p
  constructor
  · intro hp
    obtain ⟨hpF, hpY⟩ := mem_filter.mp hp
    obtain ⟨hpP, hpD, _⟩ := Nat.mem_primeFactors.mp hpF
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hZ p hpF, hpY⟩, hpP⟩, hpD⟩
  · intro hp
    obtain ⟨hpLow, hpD⟩ := mem_filter.mp hp
    obtain ⟨hpRange, hpPrime⟩ := mem_filter.mp hpLow
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpPrime, hpD, ht.ne'⟩, (mem_Ico.mp hpRange).2⟩

theorem markedTotal_eq_sum {Z Y : ℕ} (U : Finset ℕ) (weight : ℕ → ℝ)
    (ht : ∀ u ∈ U, 0 < switchValue u)
    (hRough : ∀ u ∈ U, ∀ p ∈ (switchValue u).primeFactors, Z ≤ p) :
    markedTotal Z Y U weight = ∑ u ∈ U, (smallCount Y (switchValue u) : ℝ) * weight u := by
  unfold markedTotal
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [smallCount, low_marks_eq (ht u hu) (hRough u hu), ← sum_filter, sum_const, nsmul_eq_mul]

/-- The forward count, the single marked-prime sum and the reverse debit
are all taken on the same carrier. The right squarefree loss is explicit. -/
theorem p2_count_ge_debits {Z Y : ℕ} (hZ : 1 ≤ Z) (hZY : Z ≤ Y)
    (U : Finset ℕ) (sf : ℕ → Prop) (weight : ℕ → ℝ)
    (hWeight : ∀ u ∈ U, 0 ≤ weight u ∧ weight u ≤ 1)
    (ht : ∀ u ∈ U, 0 < switchValue u ∧ switchValue u < Y ^ 3)
    (hRough : ∀ u ∈ U, ∀ p ∈ (switchValue u).primeFactors, Z ≤ p)
    (hSf : ∀ u ∈ U, sf u → Squarefree (switchValue u)) :
    (∑ u ∈ U, weight u) - markedTotal Z Y U weight / 2 - (reverseDebit Y U sf).card / 2 -
      (U.filter fun u => ¬ sf u).card ≤
      ((U.filter fun u => sf u ∧ (switchValue u).primeFactorsList.length ≤ 2).card : ℝ) := by
  have hEach (u : ℕ) (hu : u ∈ U) :
      (1 : ℝ) - (smallCount Y (switchValue u) : ℝ) / 2 -
        (if sf u ∧ singleLowTriple Y (switchValue u) then 1 else 0) / 2 ≤
        (if sf u ∧ (switchValue u).primeFactorsList.length ≤ 2 then 1 else 0) +
        (if ¬ sf u then 1 else 0) := by
    by_cases hGood : sf u
    · have hSquare := hSf u hu hGood
      have hCube := (ht u hu).2
      have hEnd := hCube.trans_le
        (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (Y ^ 3) hZ)
      have hh := chenDebit_le_p2 hZ hZY hEnd hSquare (hRough u hu)
      have hNot := not_zero_marks_three hCube hSquare
      by_cases hOne : (switchValue u).primeFactorsList.length = 3 ∧ smallCount Y (switchValue u) = 1
      · simpa [chenDebit, hNot, hGood, singleLowTriple, hOne] using hh
      · simpa [chenDebit, hNot, hGood, singleLowTriple, hOne] using hh
    · have hNonneg : (0 : ℝ) ≤ (smallCount Y (switchValue u) : ℝ) := by positivity
      simp [hGood]
      linarith
  have hWeighted (u : ℕ) (hu : u ∈ U) :
      weight u - (smallCount Y (switchValue u) : ℝ) * weight u / 2 -
        (if sf u ∧ singleLowTriple Y (switchValue u) then weight u else 0) / 2 ≤
        (if sf u ∧ (switchValue u).primeFactorsList.length ≤ 2 then 1 else 0) +
        (if ¬ sf u then 1 else 0) := by
    calc
      _ = ((1 : ℝ) - (smallCount Y (switchValue u) : ℝ) / 2 -
          (if sf u ∧ singleLowTriple Y (switchValue u) then 1 else 0) / 2) * weight u := by
        by_cases h : sf u ∧ singleLowTriple Y (switchValue u) <;> simp [h] <;> ring
      _ ≤ ((if sf u ∧ (switchValue u).primeFactorsList.length ≤ 2 then 1 else 0) +
          (if ¬ sf u then 1 else 0)) * weight u :=
        mul_le_mul_of_nonneg_right (hEach u hu) (hWeight u hu).1
      _ ≤ _ := mul_le_of_le_one_right (by split_ifs <;> norm_num) (hWeight u hu).2
  have h := sum_le_sum hWeighted
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_div, sum_add_distrib] at h
  have hCard (p : ℕ → Prop) [DecidablePred p] :
      (∑ u ∈ U, if p u then (1 : ℝ) else 0) = ((U.filter p).card : ℝ) := by
    rw [← sum_filter]
    simp
  rw [hCard (fun u => sf u ∧ (switchValue u).primeFactorsList.length ≤ 2),
    hCard (fun u => ¬ sf u)] at h
  have hReverse : (∑ u ∈ U, if sf u ∧ singleLowTriple Y (switchValue u) then weight u else 0) ≤
      ((reverseDebit Y U sf).card : ℝ) := by
    rw [← sum_filter]
    calc
      _ ≤ ∑ _u ∈ reverseDebit Y U sf, (1 : ℝ) :=
        sum_le_sum fun u hu => (hWeight u (mem_filter.mp hu).1).2
      _ = _ := by simp
  rw [markedTotal_eq_sum U weight (fun u hu => (ht u hu).1) hRough]
  linarith only [h, hReverse]

theorem scaled_prime_weight_bounds {X u : ℕ} (hX : 1 < X) (hu : u ≤ X) :
    0 ≤ GoldbachRoughFifth.bvPrimeWeight u / Real.log (X : ℝ) ∧
      GoldbachRoughFifth.bvPrimeWeight u / Real.log (X : ℝ) ≤ 1 := by
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  unfold GoldbachRoughFifth.bvPrimeWeight
  split_ifs with hp
  · have hu₁ : (1 : ℝ) ≤ u := by exact_mod_cast hp.one_lt.le
    have huX : (u : ℝ) ≤ X := by exact_mod_cast hu
    exact ⟨div_nonneg (Real.log_nonneg hu₁) hLog.le,
      (div_le_one hLog).mpr (Real.log_le_log (zero_lt_one.trans_le hu₁) huX)⟩
  · simp

theorem reverseDebit_card_le_stock {X Z Y : ℕ} (U : Finset ℕ) (sf keep : ℕ → Prop)
    (hU : ∀ u ∈ U, 0 < u ∧ switchValue u ∈ Ioc (lowerShift X) (upperShift X) ∧ keep (switchValue u))
    (hRough : ∀ u ∈ U, ∀ p ∈ (switchValue u).primeFactors, Z ≤ p)
    (hSf : ∀ u ∈ U, sf u → Squarefree (switchValue u))
    (hUx : upperShift X ≤ X) :
    ((reverseDebit Y U sf).card : ℝ) ≤
      ∑ t ∈ Ioc (lowerShift X) (upperShift X) with keep t, switchStockWeight X Z Y t := by
  let T := (reverseDebit Y U sf).image switchValue
  have hSub : T ⊆ (Ioc (lowerShift X) (upperShift X)).filter keep := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr (hU u (mem_filter.mp hu).1).2
  have hTrip (t : ℕ) (ht : t ∈ T) : ∃ r ∈ lowPrimes Z Y, ∃ s ∈ highPrimes Y X,
      ∃ v ∈ highPrimes Y X, s ≠ v ∧ r * s * v = t := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    obtain ⟨huU, huGood, hLen, hOne⟩ := mem_filter.mp hu
    obtain ⟨x, ⟨hx, hprod⟩, _⟩ := length_three_iff_unique_ordered.mp hLen
    have hSquare : Squarefree (product x) := hprod.symm ▸ hSf u huU huGood
    have hLowHigh := (smallCount_three hx hSquare).1.mp (by rwa [hprod])
    have hStrict := squarefree_order_strict hx hSquare
    have hTop : product x ≤ X := hprod.symm ▸ (mem_Ioc.mp (hU u huU).2.1).2.trans hUx
    have hsD : x.s ∣ product x :=
      (dvd_mul_left x.s x.r).trans (dvd_mul_right (x.r * x.s) x.v)
    have hvD : x.v ∣ product x := dvd_mul_left x.v (x.r * x.s)
    have hPos : 0 < product x := Nat.pos_of_ne_zero hSquare.ne_zero
    have hrp : x.r ∈ (switchValue u).primeFactors := by
      rw [← hprod]
      exact Nat.mem_primeFactors.mpr ⟨hx.1.1,
        (dvd_mul_right x.r x.s).trans (dvd_mul_right (x.r * x.s) x.v), hPos.ne'⟩
    refine ⟨x.r, mem_filter.mpr ⟨mem_Ico.mpr ⟨hRough u huU x.r hrp, hLowHigh.1⟩, hx.1.1⟩,
      x.s, mem_filter.mpr ⟨mem_Icc.mpr ⟨hLowHigh.2, (Nat.le_of_dvd hPos hsD).trans hTop⟩, hx.1.2.1⟩,
      x.v, mem_filter.mpr ⟨mem_Icc.mpr ⟨hLowHigh.2.trans hx.2.2,
        (Nat.le_of_dvd hPos hvD).trans hTop⟩, hx.1.2.2⟩, hStrict.2.ne, hprod⟩
  have hInj : Set.InjOn switchValue (↑(reverseDebit Y U sf) : Set ℕ) := by
    intro u hu v hv huv
    have hu₀ := (hU u (mem_filter.mp hu).1).1
    have hv₀ := (hU v (mem_filter.mp hv).1).1
    unfold switchValue at huv
    omega
  have hCard := Chen39TripleBVReverseSieve.distinct_reverse_debit_le_stock T keep hSub hTrip
  simpa only [T, card_image_of_injOn hInj] using hCard

#print axioms markedTotal_eq_sum
#print axioms p2_count_ge_debits
#print axioms scaled_prime_weight_bounds
#print axioms reverseDebit_card_le_stock

end Chen39P2SwitchDebit
