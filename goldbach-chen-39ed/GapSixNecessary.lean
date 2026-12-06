import Mathlib

namespace Sol39Chen

open Finset Filter

abbrev ChenPrime (q : ℕ) : Prop :=
  q.Prime ∧ (q + 2).primeFactorsList.length ≤ 2

abbrev HasRepresentation (n : ℕ) : Prop :=
  ∃ p ∈ Finset.range (n + 1),
    ChenPrime p ∧ ChenPrime (n - p) ∧ ChenPrime (n - p + 6)

/-- The frozen proposition of `L-goldbach-cut-39ed11f55ca954f1bb1e72b3`. -/
def FrozenRightBound : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
    (↑{n ∈ Finset.Icc (X + X / 2 + 1) (2 * X) |
      n % 6 = 4 ∧ ¬ ∃ p ∈ Finset.range (n + 1),
        (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
        ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
        (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2}.card : ℝ) ≤
      C * (X : ℝ) ^ (1 - δ)

private theorem contradict_bad_progression (h : FrozenRightBound)
    {m b T₀ : ℕ} (hm : 0 < m) (hb₀ : 0 < b) (hb : b < m)
    (hBad : ∀ n : ℕ, T₀ ≤ n → n ≡ b [MOD m] →
      n % 6 = 4 ∧ ¬HasRepresentation n) : False := by
  obtain ⟨δ, C, hδ, _, _, T, hBound⟩ := h
  let K : ℝ := C * (2 * (m : ℝ)) ^ (1 - δ)
  have hPower : ∀ᶠ u : ℕ in atTop, K < (u : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop K)
  obtain ⟨U, hU⟩ := eventually_atTop.mp hPower
  let t := max (max U T) (max T₀ 1)
  have htU : U ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have htT : T ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have htT₀ : T₀ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht : 0 < t := (by decide : 0 < 1).trans_le
    ((le_max_right _ _).trans (le_max_right _ _))
  let X := 2 * (m * t)
  let f (i : ℕ) := m * (3 * t + i) + b
  have htMul : t ≤ m * t := by
    simpa using Nat.mul_le_mul_right t (show 1 ≤ m by omega)
  have hXT : T ≤ X := by
    dsimp [X]
    omega
  have hHalf : X + X / 2 = 3 * (m * t) := by
    dsimp [X]
    omega
  have hCard : (t : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
    refine le_trans ?_ (hBound X hXT)
    apply Nat.cast_le.mpr
    rw [← Finset.card_range t]
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have hit : i < t := Finset.mem_range.mp hi
      have hStep : m * i + m ≤ m * t := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left m (by omega)
      have hf : f i = 3 * (m * t) + m * i + b := by dsimp [f]; ring
      have hWindow : f i ∈ Finset.Icc (X + X / 2 + 1) (2 * X) := by
        rw [Finset.mem_Icc, hf, hHalf]
        dsimp [X]
        omega
      have hLarge : T₀ ≤ f i := by omega
      exact Finset.mem_filter.mpr ⟨hWindow, hBad (f i) hLarge Nat.ModEq.modulus_mul_add⟩
    · intro i _ j _ heq
      dsimp [f] at heq
      have hEq := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel heq)
      omega
  have hXReal : (X : ℝ) = (2 * (m : ℝ)) * (t : ℝ) := by
    simp [X, Nat.cast_mul, mul_assoc]
  rw [hXReal, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at hCard
  change (t : ℝ) ≤ K * (t : ℝ) ^ (1 - δ) at hCard
  have htReal : (0 : ℝ) < t := by exact_mod_cast ht
  have hPow := mul_lt_mul_of_pos_right (hU t htU) (Real.rpow_pos_of_pos htReal (1 - δ))
  rw [← Real.rpow_add htReal, show δ + (1 - δ) = (1 : ℝ) by ring, Real.rpow_one] at hPow
  exact (not_lt_of_ge hCard) hPow

private theorem prime_residue_mod_six {p : ℕ} (hp : p.Prime)
    (hp₂ : p ≠ 2) (hp₃ : p ≠ 3) : p % 6 = 1 ∨ p % 6 = 5 := by
  have h₂ : ¬ 2 ∣ p := fun hd =>
    hp₂ ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd).symm
  have h₃ : ¬ 3 ∣ p := fun hd =>
    hp₃ ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd).symm
  omega

private theorem gap_six_residue {n p q : ℕ} (hn : n % 6 = 4) (hpq : p + q = n)
    (hp : p.Prime) (hq : q.Prime) (hq₆ : (q + 6).Prime) (hp₃ : p ≠ 3) :
    q % 6 = 5 := by
  have hq₂ : q ≠ 2 := by
    intro he
    exact (by decide : ¬Nat.Prime 8) (by simpa [he] using hq₆)
  have hq₃ : q ≠ 3 := by
    intro he
    exact (by decide : ¬Nat.Prime 9) (by simpa [he] using hq₆)
  have hp₂ : p ≠ 2 := by
    intro he
    have hd : 2 ∣ q := by omega
    exact hq₂ ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hd).symm
  rcases prime_residue_mod_six hp hp₂ hp₃ with hp₁ | hp₅ <;>
    rcases prime_residue_mod_six hq hq₂ hq₃ with hq₁ | hq₅ <;> omega

/-- The frozen estimate would supply unbounded true gap-six Chen pairs in residue five. -/
theorem unbounded_gap_six_chen_of_frozen (h : FrozenRightBound) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q % 6 = 5 ∧ ChenPrime q ∧ ChenPrime (q + 6) := by
  by_contra hNone
  have hBounded (q : ℕ) (h₅ : q % 6 = 5) (hq : ChenPrime q) (hq₆ : ChenPrime (q + 6)) :
      q ≤ B := by
    by_contra! hLarge
    exact hNone ⟨q, hLarge, h₅, hq, hq₆⟩
  let factors := (Finset.Icc 5 B).filter (fun q => q.Coprime 6)
  let D := ∏ q ∈ factors, q
  have hD : 0 < D := by
    refine Finset.prod_pos fun q hq => ?_
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  have hCD : Nat.Coprime 6 D := Nat.coprime_prod_right_iff.mpr fun q hq =>
    (Finset.mem_filter.mp hq).2.symm
  let first := Nat.chineseRemainder hCD 4 0
  let m₀ := 6 * D
  let r := m₀ + 1
  have hm₀ : 0 < m₀ := by dsimp [m₀]; omega
  have hr₁ : 1 < r := by dsimp [r]; omega
  have hCr : Nat.Coprime m₀ r :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  let second := Nat.chineseRemainder hCr (first : ℕ) 3
  let m := m₀ * r
  have hm : 0 < m := Nat.mul_pos hm₀ (zero_lt_one.trans hr₁)
  have h6m₀ : 6 ∣ m₀ := dvd_mul_right 6 D
  have hDm₀ : D ∣ m₀ := dvd_mul_left D 6
  have hm₀m : m₀ ∣ m := dvd_mul_right m₀ r
  have hrm : r ∣ m := dvd_mul_left r m₀
  have hb₆ : (second : ℕ) ≡ 4 [MOD 6] :=
    (second.property.1.of_dvd h6m₀).trans first.property.1
  have hbD : (second : ℕ) ≡ 0 [MOD D] :=
    (second.property.1.of_dvd hDm₀).trans first.property.2
  have hb₀ : 0 < (second : ℕ) := by
    change (second : ℕ) % 6 = 4 % 6 at hb₆
    omega
  have hb : (second : ℕ) < m :=
    Nat.chineseRemainder_lt_mul hCr (first : ℕ) 3 hm₀.ne' (zero_lt_one.trans hr₁).ne'
  refine contradict_bad_progression h hm hb₀ hb (T₀ := 2 * B + r + 6) ?_
  intro n hn hnMod
  have hn₆ : n % 6 = 4 := by
    have hMod := (hnMod.of_dvd (h6m₀.trans hm₀m)).trans hb₆
    simpa [Nat.ModEq] using hMod
  have hnD : D ∣ n :=
    Nat.modEq_zero_iff_dvd.mp ((hnMod.of_dvd (hDm₀.trans hm₀m)).trans hbD)
  have hnR : n ≡ 3 [MOD r] := (hnMod.of_dvd hrm).trans second.property.2
  refine ⟨hn₆, ?_⟩
  rintro ⟨p, hpMem, hp, hq, hq₆⟩
  let q := n - p
  change ChenPrime q at hq
  change ChenPrime (q + 6) at hq₆
  have hpq : p + q = n := by
    have hpLt := Finset.mem_range.mp hpMem
    dsimp [q]
    omega
  have hp₃ : p ≠ 3 := by
    intro he
    have hdiv : r ∣ q := by simpa [q, he] using hnR.symm.dvd'
    have hqR : r < q := by omega
    rcases hq.1.eq_one_or_self_of_dvd r hdiv with heq | heq <;> omega
  have hq₅ := gap_six_residue hn₆ hpq hp.1 hq.1 hq₆.1 hp₃
  have hqB := hBounded q hq₅ hq hq₆
  have hqC : q.Coprime 6 := hq.1.coprime_iff_not_dvd.mpr fun hd => by
    have hq6 := Nat.le_of_dvd (by decide : 0 < 6) hd
    have heq : q = 5 := by omega
    exact (by decide : ¬ (5 : ℕ) ∣ 6) (heq ▸ hd)
  have hqMem : q ∈ factors :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hqB⟩, hqC⟩
  have hqD : q ∣ D := Finset.dvd_prod_of_mem (fun j => j) hqMem
  have hdiv : q ∣ p := by
    rw [show p = n - q by omega]
    exact Nat.dvd_sub (hqD.trans hnD) (dvd_refl q)
  have heq := (Nat.prime_dvd_prime_iff_eq hq.1 hp.1).mp hdiv
  omega

def gapSixChenFiveUpTo (Y : ℕ) : Finset ℕ :=
  (Finset.range (Y + 1)).filter (fun q => q % 6 = 5 ∧ ChenPrime q ∧ ChenPrime (q + 6))

private theorem prime_counting_times_log_le (Y : ℕ) (hY : 1 < Y) :
    (Nat.primeCounting Y : ℝ) * Real.log (Y : ℝ) ≤
      2 * (Real.log 4 + 1) * (Y : ℝ) := by
  have hYReal : (1 : ℝ) < Y := by exact_mod_cast hY
  have hYNonneg : (0 : ℝ) ≤ Y := Nat.cast_nonneg _
  have hRoot : (1 : ℝ) < Real.sqrt (Y : ℝ) :=
    Real.lt_sqrt_of_sq_lt (by simpa using hYReal)
  have hLog : 0 < Real.log (Real.sqrt (Y : ℝ)) := Real.log_pos hRoot
  have hPi := Chebyshev.pi_le_log4_mul_div hYReal
  rw [Nat.floor_natCast] at hPi
  have hProd := mul_le_mul_of_nonneg_right hPi hLog.le
  rw [add_mul, div_mul_cancel₀ _ hLog.ne'] at hProd
  have hLogRoot : Real.log (Real.sqrt (Y : ℝ)) ≤ Real.sqrt (Y : ℝ) :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans hRoot)).trans (sub_le_self _ zero_le_one)
  have hSquare := mul_le_mul_of_nonneg_left hLogRoot (Real.sqrt_nonneg (Y : ℝ))
  rw [← pow_two, Real.sq_sqrt hYNonneg] at hSquare
  rw [Real.log_sqrt hYNonneg] at hProd hSquare
  nlinarith only [hProd, hSquare]

/-- A quantitative necessary supply of true gap-six Chen pairs, at cutoffs `24*M`. -/
theorem logarithmic_many_gap_six_chen_of_frozen (h : FrozenRightBound) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, Real.log (24 * (M : ℝ)) ≤
      96 * (Real.log 4 + 1) * ((gapSixChenFiveUpTo (24 * M)).card + 1 : ℝ) := by
  obtain ⟨δ, C, hδ, _, _, T, hBound⟩ := h
  let K : ℝ := 2 * (C * (12 : ℝ) ^ (1 - δ))
  have hPower : ∀ᶠ a : ℕ in atTop, K < (a : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop K)
  obtain ⟨U, hU⟩ := eventually_atTop.mp hPower
  refine ⟨max (max U T) 1, ?_⟩
  intro M hM
  have hUM : U ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hTM : T ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM₁ : 1 ≤ M := (le_max_right _ _).trans hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let X := 12 * M
  let Y := 24 * M
  have hXT : T ≤ X := by dsimp [X]; omega
  have hY : 1 < Y := by dsimp [Y]; omega
  have hYeq : Y = 2 * X := by dsimp [Y, X]; omega
  let f (i : ℕ) := 18 * M + 6 * i + 4
  let targets := (Finset.range M).image f
  have hTargets : ∀ n ∈ targets, n ∈ Finset.Icc (X + X / 2 + 1) (2 * X) ∧ n % 6 = 4 := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    have hiM := Finset.mem_range.mp hi
    simp only [Finset.mem_Icc]
    dsimp [X, f]
    omega
  have hSize : targets.card = M := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i _ j _ heq
    dsimp [f] at heq
    omega
  let good := targets.filter HasRepresentation
  have hBadCount : ((targets.filter (fun n => ¬HasRepresentation n)).card : ℝ) ≤
      C * (X : ℝ) ^ (1 - δ) := by
    refine le_trans ?_ (hBound X hXT)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hTarget, hBad⟩ := Finset.mem_filter.mp hn
    obtain ⟨hWindow, hResidue⟩ := hTargets n hTarget
    exact Finset.mem_filter.mpr ⟨hWindow, hResidue, hBad⟩
  have hBudget : C * (X : ℝ) ^ (1 - δ) ≤ (M : ℝ) / 2 := by
    have hXReal : (X : ℝ) = (12 : ℝ) * (M : ℝ) := by simp [X]
    have hScale := mul_lt_mul_of_pos_right (hU M hUM) (Real.rpow_pos_of_pos hMpos (1 - δ))
    rw [← Real.rpow_add hMpos, show δ + (1 - δ) = (1 : ℝ) by ring, Real.rpow_one] at hScale
    rw [hXReal, Real.mul_rpow (by norm_num) hMpos.le]
    dsimp [K] at hScale
    nlinarith only [hScale]
  have hPartitionNat : good.card + (targets.filter (fun n => ¬HasRepresentation n)).card = M :=
    (Finset.card_filter_add_card_filter_not HasRepresentation).trans hSize
  have hPartition : (good.card : ℝ) + ((targets.filter (fun n => ¬HasRepresentation n)).card : ℝ) =
      (M : ℝ) := by exact_mod_cast hPartitionNat
  have hGoodLower : (M : ℝ) / 2 ≤ (good.card : ℝ) := by
    linarith only [hPartition, hBadCount.trans hBudget]
  let Q := gapSixChenFiveUpTo Y
  let pairs := Nat.primesLE Y ×ˢ insert 3 Q
  let possible := pairs.image (fun pq => pq.1 + pq.2)
  have hSubset : good ⊆ possible := by
    intro n hn
    obtain ⟨hTarget, p, hpMem, hp, hq, hq₆⟩ := Finset.mem_filter.mp hn
    obtain ⟨hWindow, hResidue⟩ := hTargets n hTarget
    have hnY : n ≤ Y := (Finset.mem_Icc.mp hWindow).2.trans_eq hYeq.symm
    let q := n - p
    change ChenPrime q at hq
    change ChenPrime (q + 6) at hq₆
    have hpN : p ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hpMem)
    have hqN : q ≤ n := Nat.sub_le n p
    have hpq : p + q = n := by dsimp [q]; omega
    by_cases hp₃ : p = 3
    · refine Finset.mem_image.mpr ⟨(q, 3), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Nat.mem_primesLE.mpr ⟨hqN.trans hnY, hq.1⟩
      · exact Finset.mem_insert_self 3 Q
      · change q + 3 = n
        omega
    · have hq₅ := gap_six_residue hResidue hpq hp.1 hq.1 hq₆.1 hp₃
      have hqQ : q ∈ Q := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hqN.trans hnY)), hq₅, hq, hq₆⟩
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨?_, ?_⟩, hpq⟩
      · exact Nat.mem_primesLE.mpr ⟨hpN.trans hnY, hp.1⟩
      · exact Finset.mem_insert_of_mem hqQ
  have hGoodUpperNat : good.card ≤ Nat.primeCounting Y * (Q.card + 1) := calc
    good.card ≤ possible.card := Finset.card_le_card hSubset
    _ ≤ pairs.card := Finset.card_image_le
    _ = Nat.primeCounting Y * (insert 3 Q).card := by
      rw [Finset.card_product, Nat.primesLE_card_eq_primeCounting]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_insert_le 3 Q)
  have hGoodUpper : (M : ℝ) / 2 ≤ (Nat.primeCounting Y : ℝ) * ((Q.card : ℝ) + 1) :=
    hGoodLower.trans (by exact_mod_cast hGoodUpperNat)
  have hScaled : (M : ℝ) / 2 * Real.log (Y : ℝ) ≤
      2 * (Real.log 4 + 1) * (Y : ℝ) * ((Q.card : ℝ) + 1) := calc
    _ ≤ ((Nat.primeCounting Y : ℝ) * ((Q.card : ℝ) + 1)) * Real.log (Y : ℝ) :=
      mul_le_mul_of_nonneg_right hGoodUpper (Real.log_natCast_nonneg Y)
    _ = ((Nat.primeCounting Y : ℝ) * Real.log (Y : ℝ)) * ((Q.card : ℝ) + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (prime_counting_times_log_le Y hY) (by positivity)
  have hCancel : (M : ℝ) * Real.log (Y : ℝ) ≤
      (M : ℝ) * (96 * (Real.log 4 + 1) * ((Q.card : ℝ) + 1)) := by
    have hYReal : (Y : ℝ) = 24 * (M : ℝ) := by simp [Y]
    rw [hYReal] at hScaled ⊢
    nlinarith only [hScaled]
  simpa [Y, Q] using le_of_mul_le_mul_left hCancel hMpos

end Sol39Chen
