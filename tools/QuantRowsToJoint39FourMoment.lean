import QuantRowsToJoint39Moment
import ChenSixRoughWindow

/-!
# The four right-hand divisor factors in the mixed Chen cutoff

The four divisor factors are bounded by two adjacent-pair moments. Translating
the second pair by six preserves the local density. Its last factor permits
the prime five in the Euler bound and uses the divisor count of the stripped
value in the pointwise estimate.
-/

namespace QuantRowsToJoint39FourMoment

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel
open ChenAllResidueRows QuantRowsToJoint39Moment
open scoped Classical BigOperators Topology

open private ChenAllResidueRows.strip_dvd from ChenAllResidueRows
open private ChenSquareSample.RoughModel.tau_dvd ChenSquareSample.RoughModel.primes_eq from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment
open private ChenSixRoughWindow.rawRoots_card ChenSixRoughWindow.wheelRoots_card from
  ChenSixRoughWindow

theorem plain_five_branch {q : ℕ} (h : q % 150 = 11) :
    q % 5 = 1 ∧ (q + 2) % 5 = 3 ∧ (q + 6) % 5 = 2 ∧
      (q + 8) % 5 = 4 ∧ stripFive (q + 8) = q + 8 := by
  have h5 : ¬ 5 ∣ q + 8 := by omega
  exact ⟨by omega, by omega, by omega, by omega, by rw [stripFive, ite_eq_right h5]⟩

theorem stripped_five_branch {q : ℕ} (h : q % 150 = 47) :
    q % 5 = 2 ∧ (q + 2) % 5 = 4 ∧ (q + 6) % 5 = 3 ∧
      (q + 8) % 25 = 5 ∧ stripFive (q + 8) = (q + 8) / 5 ∧
      (stripFive (q + 8)) % 30 = 11 := by
  have h5 : 5 ∣ q + 8 := by omega
  refine ⟨by omega, by omega, by omega, by omega, by rw [stripFive, ite_eq_left h5], ?_⟩
  rw [stripFive, ite_eq_left h5]
  omega

theorem prime_dvd_strip_iff {p t : ℕ} (hp : p.Prime) (hP : p ≠ 5) :
    p ∣ stripFive t ↔ p ∣ t := by
  refine ⟨fun h => h.trans (ChenAllResidueRows.strip_dvd t), ?_⟩
  intro h
  by_cases h5 : 5 ∣ t
  · rw [stripFive, ite_eq_left h5]
    have hd : p ∣ t / 5 * 5 := (Nat.div_mul_cancel h5).symm ▸ h
    refine (hp.dvd_mul.mp hd).resolve_right ?_
    intro hP5
    exact hP (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hP5).resolve_left hp.ne_one)
  · simpa only [stripFive, ite_eq_right h5] using h

theorem five_euler_factor : primeProduct ({5} : Finset ℕ) = (5 / 4 : ℝ) := by
  norm_num [primeProduct]

noncomputable def rightDivisorMoment (m q : ℕ) : ℝ :=
  divisorMoment m q *
    (((q + 6).divisors.card : ℝ) ^ m * ((stripFive (q + 8)).divisors.card : ℝ) ^ m)

private theorem square_pair_moment (m q : ℕ) :
    (divisorMoment m q) ^ 2 = divisorMoment (2 * m) q := by
  simp only [divisorMoment, mul_pow, ← pow_mul, Nat.mul_comm m 2]

theorem right_moment_le_adjacent_pair_moments (m q : ℕ) :
    rightDivisorMoment m q ≤ (divisorMoment (2 * m) q + divisorMoment (2 * m) (q + 6)) / 2 := by
  have htau := ChenSquareSample.RoughModel.tau_dvd (by omega : 0 < q + 8)
    (ChenAllResidueRows.strip_dvd (q + 8))
  have hPow : ((stripFive (q + 8)).divisors.card : ℝ) ^ m ≤ ((q + 8).divisors.card : ℝ) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr htau) m
  have hProd : rightDivisorMoment m q ≤ divisorMoment m q * divisorMoment m (q + 6) := by
    simp only [rightDivisorMoment, divisorMoment, show q + 6 + 2 = q + 8 by omega]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hPow (by positivity)) (by positivity)
  apply hProd.trans
  rw [← square_pair_moment m q, ← square_pair_moment m (q + 6)]
  nlinarith only [sq_nonneg (divisorMoment m q - divisorMoment m (q + 6))]

private noncomputable def shiftedRoots (R : (p : ℕ) → Finset (ZMod p)) (p : ℕ) : Finset (ZMod p) :=
  (R p).image (fun a => a + 6)

private theorem shiftedRoots_card (R : (p : ℕ) → Finset (ZMod p)) (p : ℕ) :
    (shiftedRoots R p).card = (R p).card :=
  card_image_of_injective _ (fun _ _ h => add_right_cancel h)

private theorem shiftedRoots_mass (R : (p : ℕ) → Finset (ZMod p)) (p : ℕ) :
    localMass (shiftedRoots R) p = localMass R p := by
  simp only [localMass, shiftedRoots_card]

private theorem shiftedRoots_density (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ) :
    density (shiftedRoots R) z = density R z := by
  simp only [density, shiftedRoots_mass]

private theorem shifted_sifted {R : (p : ℕ) → Finset (ZMod p)} {y X q : ℕ}
    (hq : q ∈ sifted R y 0 X) : q + 6 ∈ sifted (shiftedRoots R) y 0 (X + 6) := by
  obtain ⟨hIn, hLocal⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.add_le_add_right (mem_Icc.mp hIn).2 6⟩, ?_⟩
  intro p hp hBad
  obtain ⟨a, ha, hEq⟩ := mem_image.mp hBad
  have hAddr : a = (q : ZMod p) := add_right_cancel (by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hEq)
  exact hLocal p hp (hAddr ▸ ha)

private theorem cut_shift (X : ℕ) : FareyBrun.cut X 131072 ≤ FareyBrun.cut (X + 6) 131072 := by
  apply Nat.floor_le_floor
  exact Real.rpow_le_rpow (Nat.cast_nonneg X) (Nat.cast_le.mpr (by omega)) (by positivity)

noncomputable def comparisonRatio (X y : ℕ) : ℝ :=
  (1 + Real.log ((X : ℝ) + 3)) / (1 + Real.log ((y : ℝ) + 1))

private theorem comparisonRatio_shift (X y : ℕ) :
    comparisonRatio (X + 6) y ≤ 2 * comparisonRatio X y := by
  have hBase : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  have hBound : ((X + 6 : ℕ) : ℝ) + 3 ≤ ((X : ℝ) + 3) ^ 2 := by
    push_cast
    nlinarith only [hBase, sq_nonneg (X : ℝ)]
  have hLog := Real.log_le_log (by positivity : 0 < ((X + 6 : ℕ) : ℝ) + 3) hBound
  rw [Real.log_pow] at hLog
  have hNum :
      1 + Real.log (((X + 6 : ℕ) : ℝ) + 3) ≤ 2 * (1 + Real.log ((X : ℝ) + 3)) := by
    norm_num at hLog
    push_cast
    linarith only [hLog]
  have hDen : 0 ≤ 1 + Real.log ((y : ℝ) + 1) := by
    have hy := Real.log_nonneg (show 1 ≤ (y : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) y])
    linarith only [hy]
  simpa only [comparisonRatio, mul_div_assoc] using div_le_div_of_nonneg_right hNum hDen

private theorem one_le_comparisonRatio {X y : ℕ} (hy : y ≤ X) : 1 ≤ comparisonRatio X y := by
  have hD : 0 < 1 + Real.log ((y : ℝ) + 1) := by
    have hy := Real.log_nonneg (show 1 ≤ (y : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) y])
    linarith
  have hC : (y : ℝ) ≤ X := Nat.cast_le.mpr hy
  have hLog : Real.log ((y : ℝ) + 1) ≤ Real.log ((X : ℝ) + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  unfold comparisonRatio
  exact (one_le_div hD).2 (by linarith)

/-- The four right-hand divisor factors admit one relative six-root
    bound, with the same target density and logarithmic cutoff comparison. -/
theorem relative_four_right_moment (m : ℕ) :
    ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (R : (p : ℕ) → Finset (ZMod p)) (A : Finset ℕ) (y z : ℕ),
        y ≤ z → z ≤ FareyBrun.cut X 131072 →
        (∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) →
        A ⊆ sifted R y 0 X →
        (∀ q ∈ A, 0 < q ∧ ∀ p ∈ y.primesLE,
          ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ stripFive (q + 8)) →
        (∑ q ∈ A, rightDivisorMoment m q) ≤
          C * (X : ℝ) * density R z * comparisonRatio X y ^ D := by
  obtain ⟨C₁, D₁, hC₁, hFirst⟩ := relative_divisor_moment_six (2 * m)
  have hFive (p : ℕ) (hp : p ∈ ({5} : Finset ℕ)) : p.Prime := by
    rw [mem_singleton.mp hp]
    decide
  obtain ⟨C₂, D₂, hC₂, hSecond⟩ := relative_divisor_moment_six_allowing {5} hFive (2 * m)
  have hShift : Tendsto (fun X : ℕ => X + 6) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_ge_atTop N] with X hX
    omega
  refine ⟨C₁ + 2 * C₂ * 2 ^ D₂, D₁ + D₂, by positivity, ?_⟩
  filter_upwards [hFirst, hShift.eventually hSecond, eventually_ge_atTop (6 : ℕ)] with
    X h₁ h₂ hX R A y z hyz hz hLocal hA hRough
  let V := density R z
  let L := comparisonRatio X y
  let shiftedA := A.image (fun q => q + 6)
  have hY : y ≤ X := hyz.trans
    (hz.trans ((FareyBrun.cut_le_sqrt X 131072 (by omega) (by decide)).trans (Nat.sqrt_le_self X)))
  have hL : 1 ≤ L := one_le_comparisonRatio hY
  have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local R z (fun p hp => (hLocal p hp).2)
  have hShiftLocal (p : ℕ) (hp : p.Prime) :
      (shiftedRoots R p).card ≤ 6 ∧ localMass (shiftedRoots R) p ≤ 4 / 5 := by
    simpa only [shiftedRoots_card, shiftedRoots_mass] using hLocal p hp
  have hShiftA : shiftedA ⊆ sifted (shiftedRoots R) y 0 (X + 6) := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    exact shifted_sifted (hA hq)
  have hShiftClean (t : ℕ) (ht : t ∈ shiftedA) :
      0 < t ∧ ∀ p ∈ y.primesLE, p ∉ ({5} : Finset ℕ) → ¬ p ∣ t ∧ ¬ p ∣ t + 2 := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    refine ⟨by omega, ?_⟩
    intro p hp hP
    have hNe : p ≠ 5 := fun h => hP (mem_singleton.mpr h)
    have hPrime := (Nat.mem_primesLE.mp hp).2
    obtain ⟨_, _, hSix, hEight⟩ := (hRough q hq).2 p hp
    refine ⟨hSix, ?_⟩
    rw [show q + 6 + 2 = q + 8 by omega]
    exact fun h => hEight ((prime_dvd_strip_iff hPrime hNe).mpr h)
  have hFirstBound := h₁ R A y z hyz hz hLocal hA
    (fun q hq => ⟨(hRough q hq).1, fun p hp => ⟨((hRough q hq).2 p hp).1, ((hRough q hq).2 p hp).2.1⟩⟩)
  have hSecondBound := h₂ (shiftedRoots R) shiftedA y z hyz (hz.trans (cut_shift X))
    hShiftLocal hShiftA hShiftClean
  have hTranslate : (∑ t ∈ shiftedA, divisorMoment (2 * m) t) =
      ∑ q ∈ A, divisorMoment (2 * m) (q + 6) := by
    unfold shiftedA
    exact sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)
  change (∑ q ∈ A, divisorMoment (2 * m) q) ≤ C₁ * (X : ℝ) * V * L ^ D₁ at hFirstBound
  change (∑ t ∈ shiftedA, divisorMoment (2 * m) t) ≤
    C₂ * ((X + 6 : ℕ) : ℝ) * density (shiftedRoots R) z * comparisonRatio (X + 6) y ^ D₂ at hSecondBound
  rw [hTranslate, shiftedRoots_density] at hSecondBound
  have hShiftScale : ((X + 6 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    exact_mod_cast (show X + 6 ≤ 2 * X by omega)
  have hShiftL : 0 ≤ comparisonRatio (X + 6) y :=
    zero_le_one.trans (one_le_comparisonRatio (hy := by omega))
  have hFirstPow : L ^ D₁ ≤ L ^ (D₁ + D₂) := pow_le_pow_right₀ hL (by omega)
  have hSecondPow : comparisonRatio (X + 6) y ^ D₂ ≤ 2 ^ D₂ * L ^ (D₁ + D₂) := calc
    _ ≤ (2 * L) ^ D₂ := pow_le_pow_left₀ hShiftL (comparisonRatio_shift X y) D₂
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) (by positivity)
  let main := (X : ℝ) * V * L ^ (D₁ + D₂)
  have hA₁ : (∑ q ∈ A, divisorMoment (2 * m) q) ≤ C₁ * main := by
    apply hFirstBound.trans
    exact (mul_le_mul_of_nonneg_left hFirstPow (by positivity)).trans_eq (by dsimp [main]; ring)
  have hA₂ : (∑ q ∈ A, divisorMoment (2 * m) (q + 6)) ≤ (2 * C₂ * 2 ^ D₂) * main := by
    apply hSecondBound.trans
    calc
      _ ≤ (C₂ * (2 * (X : ℝ)) * V) * (2 ^ D₂ * L ^ (D₁ + D₂)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hShiftScale hC₂.le) hV)
          hSecondPow (by positivity) (by positivity)
      _ = _ := by dsimp [main]; ring
  have hMain : 0 ≤ main := by dsimp only [main]; positivity
  calc
    _ ≤ ∑ q ∈ A, (divisorMoment (2 * m) q + divisorMoment (2 * m) (q + 6)) / 2 :=
      sum_le_sum fun q _ => right_moment_le_adjacent_pair_moments m q
    _ ≤ (C₁ + 2 * C₂ * 2 ^ D₂) * main := by
      rw [← sum_div, sum_add_distrib]
      nlinarith only [hA₁, hA₂, mul_nonneg hC₁.le hMain,
        mul_nonneg (by positivity : 0 ≤ 2 * C₂ * 2 ^ D₂) hMain]
    _ = _ := by dsimp [main, V, L]; ring

/-- Six forbidden residues in the true right variable. The fixed wheel has
    already dealt with 2, 3, 5 and 7. -/
noncomputable def rightRoots (T p : ℕ) : Finset (ZMod p) :=
  if 7 < p then ChenSixRoughWindow.rawRoots T p else ∅

theorem rightRoots_local (T : ℕ) (p : ℕ) (hp : p.Prime) :
    (rightRoots T p).card ≤ 6 ∧ localMass (rightRoots T) p ≤ 4 / 5 := by
  by_cases h : 7 < p
  · have hCard : (rightRoots T p).card ≤ 6 := by
      rw [rightRoots, ite_eq_left h]
      exact ChenSixRoughWindow.rawRoots_card T p
    have hp₁ : 11 ≤ p := by
      by_contra! hp₁
      interval_cases p
      · exact (by decide : ¬ Nat.Prime 8) hp
      · exact (by decide : ¬ Nat.Prime 9) hp
      · exact (by decide : ¬ Nat.Prime 10) hp
    have h11 : (11 : ℝ) ≤ p := by exact_mod_cast hp₁
    have h6 : ((rightRoots T p).card : ℝ) ≤ 6 := by exact_mod_cast hCard
    refine ⟨hCard, ?_⟩
    rw [localMass, div_le_iff₀ (Nat.cast_pos.mpr hp.pos)]
    linarith only [h11, h6]
  · norm_num [rightRoots, localMass, h]

private theorem prime_dvd_1050_iff {p : ℕ} (hp : p.Prime) : p ∣ 1050 ↔ p ≤ 7 := by
  constructor
  · intro hd
    have hProduct : (1050 : ℕ) = 2 * 3 * 5 * 5 * 7 := by decide
    rw [hProduct] at hd
    simp only [hp.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h) | h
    all_goals exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · intro hBound
    have hLower := hp.two_le
    interval_cases p
    · decide
    · decide
    · exact ((by decide : ¬ Nat.Prime 4) hp).elim
    · decide
    · exact ((by decide : ¬ Nat.Prime 6) hp).elim
    · decide

/-- Affine reparametrization q = 1050 i + a preserves the exact density
    used in the true right-hand coordinate. -/
theorem wheel_density_eq_right_density (T a z : ℕ) :
    density (ChenSixRoughWindow.wheelRoots T a) z = density (rightRoots T) z := by
  unfold density
  apply prod_congr rfl
  intro p hp
  have hPrime := Nat.prime_of_mem_primesLE hp
  rw [localMass, localMass, ChenSixRoughWindow.wheelRoots_card T a p hPrime]
  by_cases h7 : 7 < p
  · have hNo : ¬ p ∣ 1050 := fun h => (not_le_of_gt h7) ((prime_dvd_1050_iff hPrime).mp h)
    rw [rightRoots, ite_eq_left h7, ite_eq_right hNo]
  · have hYes : p ∣ 1050 := (prime_dvd_1050_iff hPrime).mpr (by omega)
    rw [rightRoots, ite_eq_right h7, ite_eq_left hYes, card_empty]

private theorem avoid_raw_roots_iff {T q p : ℕ} (hQT : q ≤ T) :
    (q : ZMod p) ∉ ChenSixRoughWindow.rawRoots T p ↔
      ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ q + 8 ∧
        ¬ p ∣ T - q ∧ ¬ p ∣ T - q + 2 := by
  have hRight (j : ℕ) : (q : ZMod p) ≠ -(j : ZMod p) ↔ ¬ p ∣ q + j := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    exact not_congr ⟨fun h => by rw [h, neg_add_cancel], fun h => by linear_combination h⟩
  have hLeft (j : ℕ) : (q : ZMod p) ≠ (T : ZMod p) + (j : ZMod p) ↔ ¬ p ∣ T - q + j := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hQT]
    exact not_congr ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩
  simp only [ChenSixRoughWindow.rawRoots, mem_insert, mem_singleton, not_or]
  exact and_congr (by simpa using hRight 0) (and_congr (hRight 2)
    (and_congr (hRight 6) (and_congr (hRight 8)
      (and_congr (by simpa using hLeft 0) (hLeft 2)))))

theorem mem_sifted_rightRoots_iff {T X y q : ℕ} (hQT : q ≤ T) :
    q ∈ sifted (rightRoots T) y 0 X ↔ q ≤ X ∧ ∀ p ∈ y.primesLE, 7 < p →
      ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ q + 8 ∧
        ¬ p ∣ T - q ∧ ¬ p ∣ T - q + 2 := by
  simp only [sifted, mem_filter, mem_Icc, Nat.zero_le, true_and, ChenSquareSample.RoughModel.primes_eq]
  constructor
  · rintro ⟨hX, h⟩
    refine ⟨hX, fun p hp h7 => (avoid_raw_roots_iff hQT).mp ?_⟩
    simpa only [rightRoots, ite_eq_left h7] using h p hp
  · rintro ⟨hX, h⟩
    refine ⟨hX, fun p hp => ?_⟩
    by_cases h7 : 7 < p
    · rw [rightRoots, ite_eq_left h7]
      exact (avoid_raw_roots_iff hQT).mpr (h p hp h7)
    · simp [rightRoots, h7]

/-- The two rows mod 150 handle 2, 3 and 5. The chosen mod-7 row supplies
    the additional four right-hand nondivisibility conditions. -/
def rightWheel (q : ℕ) : Prop :=
  (q % 150 = 11 ∨ q % 150 = 47) ∧
    ¬ 7 ∣ q ∧ ¬ 7 ∣ q + 2 ∧ ¬ 7 ∣ q + 6 ∧ ¬ 7 ∣ q + 8

theorem rightWheel_of_modEq {q a : ℕ} (h : q ≡ a [MOD 1050]) (ha : rightWheel a) :
    rightWheel q := by
  obtain ⟨h150, h₀, h₂, h₆, h₈⟩ := ha
  have hMod150 : q % 150 = a % 150 := h.of_dvd (by decide : 150 ∣ 1050)
  have hMod7 : q ≡ a [MOD 7] := h.of_dvd (by decide : 7 ∣ 1050)
  have transferred (k : ℕ) (hk : ¬ 7 ∣ a + k) : ¬ 7 ∣ q + k := by
    intro hDiv
    exact hk (Nat.modEq_zero_iff_dvd.mp
      ((hMod7.add_right k).symm.trans (Nat.modEq_zero_iff_dvd.mpr hDiv)))
  exact ⟨hMod150.symm ▸ h150,
    by simpa only [Nat.add_zero] using transferred 0 (by simpa only [Nat.add_zero] using h₀),
    transferred 2 h₂, transferred 6 h₆, transferred 8 h₈⟩

private theorem clean_right_at_small_prime {p q : ℕ} (hp : p.Prime) (hp7 : p ≤ 7)
    (hRow : rightWheel q) :
    ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ stripFive (q + 8) := by
  have hp2 := hp.two_le
  obtain ⟨h150, h7q, h7q2, h7q6, h7q8⟩ := hRow
  interval_cases p
  · refine ⟨by rcases h150 with h | h <;> omega, by rcases h150 with h | h <;> omega,
      by rcases h150 with h | h <;> omega, ?_⟩
    intro h
    have hRaw := h.trans (ChenAllResidueRows.strip_dvd (q + 8))
    rcases h150 with h | h <;> omega
  · refine ⟨by rcases h150 with h | h <;> omega, by rcases h150 with h | h <;> omega,
      by rcases h150 with h | h <;> omega, ?_⟩
    intro h
    have hRaw := h.trans (ChenAllResidueRows.strip_dvd (q + 8))
    rcases h150 with h | h <;> omega
  · exact ((by decide : ¬ Nat.Prime 4) hp).elim
  · rcases h150 with h | h
    · obtain ⟨h₀, h₂, h₆, h₈, hs⟩ := plain_five_branch h
      rw [hs]
      omega
    · obtain ⟨h₀, h₂, h₆, _, _, hs⟩ := stripped_five_branch h
      omega
  · exact ((by decide : ¬ Nat.Prime 6) hp).elim
  · exact ⟨h7q, h7q2, h7q6, fun h => h7q8 (h.trans (ChenAllResidueRows.strip_dvd (q + 8)))⟩

/-- This is the relative moment on the actual right variable and its wheel.
    The ambient scale and the two cutoffs are unchanged from the six-root
    debit bound. -/
theorem relative_four_right_moment_on_wheel (m : ℕ) :
    ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (T : ℕ) (A : Finset ℕ) (y z : ℕ),
        y ≤ z → z ≤ FareyBrun.cut X 131072 →
        A ⊆ sifted (rightRoots T) y 0 X →
        (∀ q ∈ A, 0 < q ∧ q ≤ T ∧ rightWheel q) →
        (∑ q ∈ A, rightDivisorMoment m q) ≤
          C * (X : ℝ) * density (rightRoots T) z * comparisonRatio X y ^ D := by
  obtain ⟨C, D, hC, hMoment⟩ := relative_four_right_moment m
  refine ⟨C, D, hC, hMoment.mono ?_⟩
  intro X hX T A y z hyz hz hA hWheel
  apply hX (rightRoots T) A y z hyz hz (rightRoots_local T) hA
  intro q hq
  obtain ⟨hqPos, hqT, hqRow⟩ := hWheel q hq
  refine ⟨hqPos, fun p hp => ?_⟩
  by_cases h7 : 7 < p
  · obtain ⟨h₀, h₂, h₆, h₈, _, _⟩ := ((mem_sifted_rightRoots_iff hqT).mp (hA hq)).2 p hp h7
    exact ⟨h₀, h₂, h₆, fun h => h₈ (h.trans (ChenAllResidueRows.strip_dvd (q + 8)))⟩
  · exact clean_right_at_small_prime (Nat.prime_of_mem_primesLE hp) (by omega) hqRow

/-- Use the same physical block and scale as the doubled Chen weight. In an
    auxiliary last-occupied-block application, y is the bottom of that block
    and z is the full small cutoff of the original Chen weight. -/
theorem physical_right_slice_moment (m : ℕ) :
    ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T : ℕ) (A : Finset ℕ) (y z : ℕ),
        y ≤ z → z ≤ FareyBrun.cut (3 * N) 131072 →
        (∀ q ∈ A, q ∈ Ioc N (2 * N) ∧ q ≤ T ∧ rightWheel q ∧
          ∀ p ∈ y.primesLE, 7 < p →
            ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ q + 8 ∧
              ¬ p ∣ T - q ∧ ¬ p ∣ T - q + 2) →
        (∑ q ∈ A, rightDivisorMoment m q) ≤
          C * ((3 * N : ℕ) : ℝ) * density (rightRoots T) z * comparisonRatio (3 * N) y ^ D := by
  obtain ⟨C, D, hC, hMoment⟩ := relative_four_right_moment_on_wheel m
  have hScale : Tendsto (fun N : ℕ => 3 * N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with N hN
    omega
  refine ⟨C, D, hC, (hScale.eventually hMoment).mono ?_⟩
  intro N hN T A y z hyz hz hA
  have hSift : A ⊆ sifted (rightRoots T) y 0 (3 * N) := by
    intro q hq
    obtain ⟨hBlock, hQT, _, hRough⟩ := hA q hq
    have hqUpper := (mem_Ioc.mp hBlock).2
    exact (mem_sifted_rightRoots_iff hQT).mpr ⟨by omega, hRough⟩
  exact hN T A y z hyz hz hSift fun q hq => by
    obtain ⟨hBlock, hQT, hWheel, _⟩ := hA q hq
    exact ⟨(Nat.zero_le N).trans_lt (mem_Ioc.mp hBlock).1, hQT, hWheel⟩

#print axioms plain_five_branch
#print axioms stripped_five_branch
#print axioms right_moment_le_adjacent_pair_moments
#print axioms relative_four_right_moment
#print axioms mem_sifted_rightRoots_iff
#print axioms wheel_density_eq_right_density
#print axioms relative_four_right_moment_on_wheel
#print axioms physical_right_slice_moment

end QuantRowsToJoint39FourMoment
