import Chen39DoubleParity
import Chen39TripleSwitchSeven
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Short divisor pairing for the actual prime-cofactor right inventory. -/

set_option autoImplicit false

namespace Chen39HalfDivisorParity

open Finset Filter ArithmeticFunction
open Chen39CofactorParity
open scoped Classical Topology ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

noncomputable section

def belowComplement (m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun d => d < m / d)

def belowCut (m D : ℕ) : Finset ℕ :=
  (belowComplement m).filter (· ≤ D)

def term (m d : ℕ) : ℝ :=
  (moebius d : ℝ) * (Real.log (m : ℝ) - 2 * Real.log (d : ℝ))

def halfSum (m : ℕ) : ℝ := ∑ d ∈ belowComplement m, term m d

def shortSum (m D : ℕ) : ℝ := ∑ d ∈ belowCut m D, term m d

private theorem complement {m d : ℕ} (hd : d ∈ m.divisors) :
    d * (m / d) = m ∧ 0 < d ∧ 0 < m / d ∧ m / (m / d) = d := by
  have hProd := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hd₀ := Nat.pos_of_mem_divisors hd
  have he₀ : 0 < m / d := by
    apply Nat.pos_of_ne_zero
    intro he
    have hm := (Nat.mem_divisors.mp hd).2
    rw [he, mul_zero] at hProd
    exact hm hProd.symm
  refine ⟨hProd, hd₀, he₀, ?_⟩
  calc
    _ = (d * (m / d)) / (m / d) := congrArg (· / (m / d)) hProd.symm
    _ = d := Nat.mul_div_cancel _ he₀

private theorem below_or_above {m d : ℕ} (hm : 1 < m) (hs : Squarefree m)
    (hd : d ∈ m.divisors) : d < m / d ∨ m / d < d := by
  have hProd := (complement hd).1
  have hSq : Squarefree (d * (m / d)) := hProd.symm ▸ hs
  apply lt_or_gt_of_ne
  intro he
  have hc := Nat.coprime_of_squarefree_mul hSq
  rw [← he] at hc hProd
  have hd₁ : d = 1 := by simpa [Nat.Coprime] using hc
  rw [hd₁] at hProd
  omega

theorem sum_divisors_in_pairs {m : ℕ} (hm : 1 < m) (hs : Squarefree m) (f : ℕ → ℝ) :
    (∑ d ∈ m.divisors, f d) =
      ∑ d ∈ belowComplement m, (f d + f (m / d)) := by
  let g := fun d => if m / d < d then f d else 0
  have hSwap : (∑ d ∈ m.divisors, g d) =
      ∑ d ∈ m.divisors, if d < m / d then f (m / d) else 0 := by
    rw [← Nat.sum_div_divisors m g]
    apply sum_congr rfl
    intro d hd
    dsimp only [g]
    rw [(complement hd).2.2.2]
  calc
    _ = (∑ d ∈ m.divisors, if d < m / d then f d else 0) +
        ∑ d ∈ m.divisors, g d := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro d hd
      rcases below_or_above hm hs hd with h | h
      · simp [g, h, h.not_gt]
      · simp [g, h, h.not_gt]
    _ = _ := by
      rw [hSwap]
      simp only [belowComplement, sum_add_distrib, sum_filter]

private theorem complement_moebius {m d : ℕ} (hs : Squarefree m)
    (hd : d ∈ m.divisors) :
    (moebius (m / d) : ℝ) = (moebius m : ℝ) * (moebius d : ℝ) := by
  have hProd := (complement hd).1
  have hSq : Squarefree (d * (m / d)) := hProd.symm ▸ hs
  have hc := Nat.coprime_of_squarefree_mul hSq
  have hM : (moebius d : ℝ) * (moebius (m / d) : ℝ) = (moebius m : ℝ) := by
    exact_mod_cast (show moebius d * moebius (m / d) = moebius m by
      rw [← isMultiplicative_moebius.2 hc, hProd])
  have hdSq := hs.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
  have hD : (moebius d : ℝ) ^ 2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree hdSq
  calc
    _ = (moebius d : ℝ) ^ 2 * (moebius (m / d) : ℝ) := by rw [hD, one_mul]
    _ = ((moebius d : ℝ) * (moebius (m / d) : ℝ)) * (moebius d : ℝ) := by ring
    _ = _ := by rw [hM]

private theorem pair_term {m d : ℕ} (hs : Squarefree m) (hOdd : moebius m = -1)
    (hd : d ∈ m.divisors) :
    (moebius d : ℝ) * Real.log (d : ℝ) + (moebius (m / d) : ℝ) * Real.log ((m / d : ℕ) : ℝ) =
      -term m d := by
  obtain ⟨hProd, hd₀, he₀, _⟩ := complement hd
  have hO : (moebius (m / d) : ℝ) = -(moebius d : ℝ) := by
    rw [complement_moebius hs hd, hOdd]
    norm_num
  have hLog : Real.log (m : ℝ) = Real.log (d : ℝ) + Real.log ((m / d : ℕ) : ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast hd₀.ne') (by exact_mod_cast he₀.ne'),
      ← Nat.cast_mul, hProd]
  rw [term, hO, hLog]
  ring

/-- A squarefree negative Möbius sign makes the two divisor halves a von
Mangoldt detector, including on odd composites with at least three factors. -/
theorem half_sum_of_odd {m : ℕ} (hm : 1 < m) (hs : Squarefree m)
    (hOdd : moebius m = -1) : halfSum m = vonMangoldt m := by
  have h := sum_divisors_in_pairs hm hs (fun d => (moebius d : ℝ) * Real.log (d : ℝ))
  have hPair : (∑ d ∈ belowComplement m,
      ((moebius d : ℝ) * Real.log (d : ℝ) + (moebius (m / d) : ℝ) * Real.log ((m / d : ℕ) : ℝ))) =
      -(halfSum m) := by
    rw [halfSum, ← sum_neg_distrib]
    exact sum_congr rfl (fun _ hd => pair_term hs hOdd (mem_filter.mp hd).1)
  have hM := sum_moebius_mul_log_eq (n := m)
  change (∑ d ∈ m.divisors, (moebius d : ℝ) * Real.log (d : ℝ)) = -vonMangoldt m at hM
  rw [hM, hPair] at h
  linarith

private theorem vonMangoldt_squarefree {m : ℕ} (hs : Squarefree m) :
    vonMangoldt m = if m.Prime then Real.log (m : ℝ) else 0 := by
  by_cases hp : m.Prime
  · simpa only [ite_eq_left hp] using vonMangoldt_apply_prime hp
  · rw [ite_eq_right hp, vonMangoldt_eq_zero_iff]
    intro hPower
    have hm := moebius_sq_eq_one_of_squarefree hs
    rw [moebius_apply_isPrimePow_not_prime hPower hp] at hm
    norm_num at hm

theorem prime_log_eq_gated_half {m : ℕ} (hm : 1 < m) (hs : Squarefree m) :
    (if m.Prime then Real.log (m : ℝ) else 0) =
      if moebius m = -1 then halfSum m else 0 := by
  by_cases hOdd : moebius m = -1
  · rw [ite_eq_left hOdd, half_sum_of_odd hm hs hOdd, vonMangoldt_squarefree hs]
  · have hp : ¬m.Prime := fun h => hOdd (moebius_apply_prime h)
    simp [hOdd, hp]

def halfMoebius (m : ℕ) : ℝ :=
  ∑ d ∈ belowComplement m, (moebius d : ℝ)

private theorem moebius_sign {m : ℕ} (hs : Squarefree m) :
    moebius m = -1 ∨ moebius m = 1 := by
  have hSq := moebius_sq_eq_one_of_squarefree hs
  have h : (moebius m + 1) * (moebius m - 1) = 0 := by nlinarith only [hSq]
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem half_moebius_of_even {m : ℕ} (hm : 1 < m) (hs : Squarefree m)
    (hEven : moebius m = 1) : halfMoebius m = 0 := by
  have hZ := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
  change (moebius * (zeta : ArithmeticFunction ℤ)) m = (1 : ArithmeticFunction ℤ) m at hZ
  rw [coe_mul_zeta_apply, one_apply_ne (by omega)] at hZ
  have hZero : (∑ d ∈ m.divisors, (moebius d : ℝ)) = 0 := by exact_mod_cast hZ
  have h := sum_divisors_in_pairs hm hs (fun d => (moebius d : ℝ))
  have hTwo : (∑ d ∈ belowComplement m, ((moebius d : ℝ) + (moebius (m / d) : ℝ))) =
      2 * halfMoebius m := by
    rw [halfMoebius, mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [complement_moebius hs (mem_filter.mp hd).1, hEven]
    norm_num
    ring
  rw [hZero, hTwo] at h
  linarith

theorem half_moebius_of_prime {m : ℕ} (hp : m.Prime) : halfMoebius m = 1 := by
  have hOne : belowComplement m = {1} := by
    ext d
    simp only [belowComplement, hp.divisors, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · rw [Nat.div_self hp.pos] at h
        exact False.elim ((not_lt_of_ge hp.one_lt.le) h)
    · rintro rfl
      exact ⟨Or.inl rfl, by simpa using hp.one_lt⟩
  rw [halfMoebius, hOne, sum_singleton]
  norm_num

/-- A second half-divisor sum can replace the external Möbius sign. Products
of its divisor labels need not stay inside either original cutoff. -/
theorem prime_log_eq_product_halves {m : ℕ} (hm : 1 < m) (hs : Squarefree m) :
    (if m.Prime then Real.log (m : ℝ) else 0) = halfMoebius m * halfSum m := by
  by_cases hp : m.Prime
  · rw [ite_eq_left hp, half_moebius_of_prime hp, one_mul,
      half_sum_of_odd hm hs (moebius_apply_prime hp), vonMangoldt_apply_prime hp]
  · rw [ite_eq_right hp]
    rcases moebius_sign hs with hOdd | hEven
    · rw [half_sum_of_odd hm hs hOdd, vonMangoldt_squarefree hs, ite_eq_right hp, mul_zero]
    · rw [half_moebius_of_even hm hs hEven, zero_mul]

theorem half_moebius_on_p2 {m : ℕ} (hm : 1 < m) (hs : Squarefree m)
    (hCap : m.primeFactorsList.length ≤ 2) :
    halfMoebius m = if m.Prime then 1 else 0 := by
  by_cases hp : m.Prime
  · simpa only [ite_eq_left hp] using half_moebius_of_prime hp
  · rw [ite_eq_right hp]
    have hPos : 0 < m.primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr hm
    have hNe : m.primeFactorsList.length ≠ 1 := fun h => hp (cardFactors_eq_one_iff_prime.mp h)
    have hLen : m.primeFactorsList.length = 2 := by omega
    exact half_moebius_of_even hm hs (by rw [moebius_apply_of_squarefree hs, cardFactors_apply, hLen]; norm_num)

/-- Both true endpoints can be tested by three half-divisor sums on the
actual pair, when the second integer is squarefree and has at most two factors. -/
theorem same_point_three_halves {q t : ℕ} (hq : 1 < q) (ht : 1 < t)
    (hqS : Squarefree q) (htS : Squarefree t) (htCap : t.primeFactorsList.length ≤ 2) :
    (if q.Prime ∧ t.Prime then Real.log (q : ℝ) else 0) = halfMoebius q * halfSum q * halfMoebius t := by
  rw [← prime_log_eq_product_halves hq hqS, half_moebius_on_p2 ht htS htCap]
  by_cases hqP : q.Prime <;> by_cases htP : t.Prime <;> simp [hqP, htP]

theorem prime_factor_cap_divisors {m K : ℕ} (hs : Squarefree m)
    (hK : m.primeFactorsList.length ≤ K) : m.divisors.card ≤ 2 ^ K := by
  rw [Nat.card_divisors hs.ne_zero]
  have hCard : m.primeFactors.card = m.primeFactorsList.length :=
    List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  calc
    _ = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨hpP, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree hs hpP hpDvd]
    _ = 2 ^ m.primeFactorsList.length := by rw [prod_const, hCard]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hK

private theorem term_log_nonneg {m d : ℕ} (hd : d ∈ belowComplement m) :
    0 ≤ Real.log (m : ℝ) - 2 * Real.log (d : ℝ) := by
  obtain ⟨hdD, hdH⟩ := mem_filter.mp hd
  have hDat := complement hdD
  have hSq : d * d < m := hDat.1 ▸ Nat.mul_lt_mul_of_pos_left hdH hDat.2.1
  have hSqR : (d : ℝ) * (d : ℝ) < (m : ℝ) := by exact_mod_cast hSq
  have hPos : 0 < (d : ℝ) := by exact_mod_cast hDat.2.1
  have hLog := Real.log_le_log (mul_pos hPos hPos) hSqR.le
  rw [Real.log_mul hPos.ne' hPos.ne'] at hLog
  linarith only [hLog]

/-- A discarded complementary half-divisor can be charged by its logarithmic
distance from the diagonal. -/
theorem short_sum_error {m D : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (hLevel : Real.log (m : ℝ) - 2 * Real.log ((D + 1 : ℕ) : ℝ) ≤ E) :
    |halfSum m - shortSum m D| ≤ E * (m.divisors.card : ℝ) := by
  let tail := (belowComplement m).filter (fun d => ¬d ≤ D)
  have hSplit := sum_filter_add_sum_filter_not (belowComplement m) (· ≤ D) (term m)
  change shortSum m D + (∑ d ∈ tail, term m d) = halfSum m at hSplit
  have hsub : tail ⊆ m.divisors := (filter_subset ..).trans (filter_subset ..)
  have hBound (d : ℕ) (hd : d ∈ tail) : |term m d| ≤ E := by
    obtain ⟨hdH, hdD⟩ := mem_filter.mp hd
    have hNat : D + 1 ≤ d := by omega
    have hLog := Real.log_le_log (by exact_mod_cast Nat.succ_pos D)
      (show ((D + 1 : ℕ) : ℝ) ≤ (d : ℝ) by exact_mod_cast hNat)
    have hB : Real.log (m : ℝ) - 2 * Real.log (d : ℝ) ≤ E := by
      linarith only [hLog, hLevel]
    have hGap := term_log_nonneg hdH
    have hMu : |(moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast (abs_moebius_le_one (n := d))
    rw [term, abs_mul, abs_of_nonneg hGap]
    exact (mul_le_of_le_one_left hGap hMu).trans hB
  have hdiff : halfSum m - shortSum m D = ∑ d ∈ tail, term m d := by linarith only [hSplit]
  rw [hdiff]
  calc
    _ ≤ ∑ d ∈ tail, |term m d| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _d ∈ tail, E := sum_le_sum hBound
    _ = E * (tail.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hsub) hE

def shortTest (X D q t : ℕ) : ℝ :=
  if moebius q = -1 then (1 - paritySign t) / 2 * (shortSum q D / Real.log (X : ℝ))
  else 0

/-- One same-point test on a genuine P₂ value of t. An arbitrary common
nonnegative weight can still retain the actual prime u and the left masks. -/
theorem short_test_le_prime_pair {X D q t K : ℕ} {E : ℝ}
    (hX : 1 < X) (hq : 1 < q) (hqX : q ≤ X) (hs : Squarefree q)
    (hCap : q.primeFactorsList.length ≤ K)
    (ht : 1 < t) (htCap : t.primeFactorsList.length ≤ 2)
    (hE : 0 ≤ E) (hLevel : Real.log (q : ℝ) - 2 * Real.log ((D + 1 : ℕ) : ℝ) ≤ E) :
    shortTest X D q t ≤ (if q.Prime ∧ t.Prime then 1 else 0) +
      E * (2 ^ K : ℝ) / Real.log (X : ℝ) := by
  have hXpos := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast hX)
  have hErr : 0 ≤ E * (2 ^ K : ℝ) / Real.log (X : ℝ) := by positivity
  by_cases hOdd : moebius q = -1
  · rw [shortTest, ite_eq_left hOdd, ← Chen39DoubleParity.prime_eq_parity_on_p2 ht htCap,
      primeSelection]
    by_cases hpT : t.Prime
    · simp only [hpT, ite_true, one_mul, and_true]
      have hDivisors : (q.divisors.card : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast prime_factor_cap_divisors hs hCap
      have hDiff := (short_sum_error hE hLevel).trans (mul_le_mul_of_nonneg_left hDivisors hE)
      have hLog := Real.log_le_log (show 0 < (q : ℝ) by exact_mod_cast (show 0 < q by omega))
        (show (q : ℝ) ≤ X by exact_mod_cast hqX)
      apply (div_le_iff₀ hXpos).mpr
      rw [add_mul, div_mul_cancel₀ _ hXpos.ne']
      have hHalf := half_sum_of_odd hq hs hOdd
      rw [vonMangoldt_squarefree hs] at hHalf
      have hFrom := (abs_le.mp hDiff).1
      by_cases hpQ : q.Prime <;> simp only [hpQ, ite_true, ite_false, one_mul, zero_mul] at hHalf ⊢ <;>
        linarith only [hFrom, hHalf, hLog]
    · simp [hpT, hErr]
  · rw [shortTest, ite_eq_right hOdd]
    exact add_nonneg (by split_ifs <;> norm_num) hErr

def polylogCut (X B : ℕ) : ℕ :=
  ⌊Real.sqrt (X : ℝ) / Real.log (X : ℝ) ^ B⌋₊

def polylogFee (X B K : ℕ) : ℝ :=
  ((2 : ℝ) * B * Real.log (Real.log (X : ℝ))) * (2 : ℝ) ^ K / Real.log (X : ℝ)

theorem polylog_cut_gap {X q : ℕ} (B : ℕ) (hLog : 1 ≤ Real.log (X : ℝ))
    (hq : 0 < q) (hqX : q ≤ X) :
    Real.log (q : ℝ) - 2 * Real.log ((polylogCut X B + 1 : ℕ) : ℝ) ≤
      2 * (B : ℝ) * Real.log (Real.log (X : ℝ)) := by
  have hX : 0 < (X : ℝ) := by exact_mod_cast (hq.trans_le hqX)
  have hL : 0 < Real.log (X : ℝ) := by linarith
  have hRoot := Real.sqrt_pos.2 hX
  have hPow := pow_pos hL B
  have hCut : Real.sqrt (X : ℝ) / Real.log (X : ℝ) ^ B <
      ((polylogCut X B + 1 : ℕ) : ℝ) := by
    simpa only [polylogCut, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (Real.sqrt (X : ℝ) / Real.log (X : ℝ) ^ B)
  have hCutLog := Real.log_le_log (div_pos hRoot hPow) hCut.le
  rw [Real.log_div hRoot.ne' hPow.ne', Real.log_sqrt hX.le, Real.log_pow] at hCutLog
  have hqLog := Real.log_le_log (show (0 : ℝ) < q by exact_mod_cast hq)
    (show (q : ℝ) ≤ X by exact_mod_cast hqX)
  linarith only [hCutLog, hqLog]

theorem polylog_fee_tendsto_zero (B K : ℕ) :
    Tendsto (fun X : ℕ => polylogFee X B K) atTop (𝓝 0) := by
  have hRatio : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    have h := (Asymptotics.isLittleO_iff_tendsto
      (f := Real.log) (g := id) (by intro y hy; simp_all)).mp Real.isLittleO_log_id_atTop
    exact h
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (hRatio.comp hLog).const_mul ((2 : ℝ) * B * (2 : ℝ) ^ K)
  convert h using 1
  · funext X
    dsimp only [polylogFee, Function.comp_apply]
    ring
  · simp

/-- A positive short-test surplus gives genuine prime-pair mass on the
same support. The weight is free to keep actual u, v and target predicates. -/
theorem prime_pair_mass_ge_short_test {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (q t : ι → ℕ) (X B K : ℕ)
    (hX : 1 < X) (hLog : 1 ≤ Real.log (X : ℝ)) (hW : ∀ i ∈ S, 0 ≤ w i)
    (hQ : ∀ i ∈ S, 1 < q i ∧ q i ≤ X ∧ Squarefree (q i) ∧ (q i).primeFactorsList.length ≤ K)
    (hT : ∀ i ∈ S, 1 < t i ∧ (t i).primeFactorsList.length ≤ 2) :
    (∑ i ∈ S, w i * shortTest X (polylogCut X B) (q i) (t i)) -
        polylogFee X B K * (∑ i ∈ S, w i) ≤
      ∑ i ∈ S, w i * (if (q i).Prime ∧ (t i).Prime then 1 else 0) := by
  have hEach (i : ι) (hi : i ∈ S) :
      shortTest X (polylogCut X B) (q i) (t i) ≤
        (if (q i).Prime ∧ (t i).Prime then 1 else 0) + polylogFee X B K := by
    obtain ⟨hq, hqX, hSq, hCap⟩ := hQ i hi
    obtain ⟨ht, hTCap⟩ := hT i hi
    exact short_test_le_prime_pair hX hq hqX hSq hCap ht hTCap
      (mul_nonneg (by positivity) (Real.log_nonneg hLog))
      (polylog_cut_gap B hLog (by omega) hqX)
  have h := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hEach i hi) (hW i hi))
  simp only [mul_add, sum_add_distrib, ← sum_mul] at h
  linarith

/-- A real same-row factorization has short labels whose combined modulus
already exceeds the square-root scale, even without the t label. -/
theorem fixed_five_over_half_example :
    let X : ℕ := 43094
    let n : ℕ := 64684
    let u : ℕ := 7541
    let q : ℕ := 37697
    let t : ℕ := 37703
    let p : ℕ := 26987
    n ∈ Icc (X + X / 2 + 1) (2 * X) ∧ n % 30 = 4 ∧
    u ∈ Ioc (X / 6) (7 * X / 40) ∧ u % 210 = Chen39TripleSwitch.sevenClass n ∧
    u.Prime ∧ q = 5 * u - 8 ∧ t = q + 6 ∧ p + q = n ∧
    q = 11 * 23 * 149 ∧ t = 37 * 1019 ∧ q + 8 = 5 * u ∧ (q + 2).Prime ∧
    Nat.Prime 11 ∧ Nat.Prime 23 ∧ Nat.Prime 149 ∧ Nat.Prime 37 ∧ Nat.Prime 1019 ∧
    p.Prime ∧ p + 2 = 137 * 197 ∧ Nat.Prime 137 ∧ Nat.Prime 197 ∧
    23 ∈ belowComplement q ∧ 11 ∈ belowComplement q ∧ 37 ∈ belowComplement t ∧
    Nat.lcm 23 11 = 253 ∧ X < (Nat.lcm 23 11) ^ 2 ∧ X < (Nat.lcm 23 11 * 37) ^ 2 := by
  norm_num [mem_Icc, mem_Ioc, Chen39TripleSwitch.sevenClass, belowComplement,
    mem_filter, Nat.mem_divisors, Nat.lcm]

end

end Chen39HalfDivisorParity

#print axioms Chen39HalfDivisorParity.sum_divisors_in_pairs
#print axioms Chen39HalfDivisorParity.half_sum_of_odd
#print axioms Chen39HalfDivisorParity.prime_log_eq_gated_half
#print axioms Chen39HalfDivisorParity.prime_factor_cap_divisors
#print axioms Chen39HalfDivisorParity.short_sum_error
#print axioms Chen39HalfDivisorParity.short_test_le_prime_pair
#print axioms Chen39HalfDivisorParity.polylog_cut_gap
#print axioms Chen39HalfDivisorParity.polylog_fee_tendsto_zero
#print axioms Chen39HalfDivisorParity.prime_pair_mass_ge_short_test
#print axioms Chen39HalfDivisorParity.prime_log_eq_product_halves
#print axioms Chen39HalfDivisorParity.same_point_three_halves
#print axioms Chen39HalfDivisorParity.fixed_five_over_half_example
