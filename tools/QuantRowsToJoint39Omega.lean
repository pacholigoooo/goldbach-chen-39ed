import QuantRowsToJoint39Assembly
import QuantRowsToJoint39Auxiliary

/-!
# A relative exponential moment for the two additional right forms

After the rough square terms are removed, the product of the two divisor
counts controls the total factor count with multiplicity. The four-form
Brun moment is used at the same six-root density as the lower count.
-/

namespace QuantRowsToJoint39Omega

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary
open ChenAllResidueRows
open scoped Classical Topology

open private ChenAllResidueRows.strip_dvd from ChenAllResidueRows
open private QuantRowsToJoint39Auxiliary.strip_pos from QuantRowsToJoint39Auxiliary
open private ChenSquareSample.WindowModel.distinct_divisors
  ChenSquareSample.RoughModel.tau_pos ChenSquareSample.ChenMinor.tendsto_triple_nat
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

noncomputable def squarefreeJoint (N T w Y : ℕ) : Finset ℕ :=
  (jointRight N T w Y).filter (fun q => Squarefree (q + 6) ∧ Squarefree (stripFive (q + 8)))

def jointFactors (q : ℕ) : ℕ :=
  (q + 6).primeFactorsList.length + (stripFive (q + 8)).primeFactorsList.length

noncomputable def boundedJoint (N T w Y K : ℕ) : Finset ℕ :=
  (squarefreeJoint N T w Y).filter (fun q => jointFactors q < K)

private theorem stripFive_injOn_block (N : ℕ) :
    Set.InjOn (fun q => stripFive (q + 8)) (Ioc N (2 * N) : Set ℕ) := by
  intro q hq r hr he
  obtain ⟨hq₁, hq₂⟩ := mem_Ioc.mp hq
  obtain ⟨hr₁, hr₂⟩ := mem_Ioc.mp hr
  change stripFive (q + 8) = stripFive (r + 8) at he
  by_cases hq5 : 5 ∣ q + 8 <;> by_cases hr5 : 5 ∣ r + 8
  · simp only [stripFive, ite_eq_left hq5, ite_eq_left hr5] at he
    have hqMul := Nat.div_mul_cancel hq5
    have hrMul := Nat.div_mul_cancel hr5
    omega
  · simp only [stripFive, ite_eq_left hq5, ite_eq_right hr5] at he
    have hqMul := Nat.div_mul_cancel hq5
    omega
  · simp only [stripFive, ite_eq_right hq5, ite_eq_left hr5] at he
    have hrMul := Nat.div_mul_cancel hr5
    omega
  · simp only [stripFive, ite_eq_right hq5, ite_eq_right hr5] at he
    omega

/-- Both repeated-prime tails use the exact rough-square bound. The stripped
    eighth form is injective on the physical interval. -/
theorem joint_squarefree_loss {N T w Y : ℕ} (hN : 8 ≤ N) (hY : 0 < Y) :
    (jointRight N T w Y).card ≤ (squarefreeJoint N T w Y).card + 2 * (3 * N / Y) := by
  let B := 3 * N
  let S := jointRight N T w Y
  let A₆ := S.filter (fun q => ¬ Squarefree (q + 6))
  let A₈ := S.filter (fun q => ¬ Squarefree (stripFive (q + 8)))
  let R := (Icc 1 B).filter (fun t => Rough Y t ∧ ¬ Squarefree t)
  have hR : R.card ≤ B / Y := rough_square_loss B Y hY
  have h₆ : A₆.image (fun q => q + 6) ⊆ R := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    obtain ⟨hS, hBad⟩ := mem_filter.mp hq
    obtain ⟨hqI, _, _, _, _, _, _, _, _, _, hClean, _, _⟩ := mem_filter.mp hS
    have hqB := (mem_Ioc.mp hqI).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by unfold B; omega⟩,
      (clean_rough (by omega)).mp hClean, hBad⟩
  have h₈ : A₈.image (fun q => stripFive (q + 8)) ⊆ R := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    obtain ⟨hS, hBad⟩ := mem_filter.mp hq
    obtain ⟨hqI, _, _, _, _, _, _, _, _, _, _, hClean, _⟩ := mem_filter.mp hS
    have hqB := (mem_Ioc.mp hqI).2
    have hPos := QuantRowsToJoint39Auxiliary.strip_pos q
    have hLe := Nat.le_of_dvd (by omega : 0 < q + 8) (ChenAllResidueRows.strip_dvd (q + 8))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hPos, hLe.trans (by unfold B; omega)⟩,
      (clean_rough hPos).mp hClean, hBad⟩
  have hC₆ : A₆.card ≤ B / Y := by
    rw [← card_image_of_injective A₆ (fun _ _ h => Nat.add_right_cancel h : Function.Injective (· + 6))]
    exact (card_le_card h₆).trans hR
  have hC₈ : A₈.card ≤ B / Y := by
    have hInj : Set.InjOn (fun q => stripFive (q + 8)) (A₈ : Set ℕ) :=
      (stripFive_injOn_block N).mono (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1)
    rw [← card_image_of_injOn hInj]
    exact (card_le_card h₈).trans hR
  let Bad := S.filter (fun q => ¬ (Squarefree (q + 6) ∧ Squarefree (stripFive (q + 8))))
  have hSub : Bad ⊆ A₆ ∪ A₈ := by
    intro q hq
    obtain ⟨hqS, hBad⟩ := mem_filter.mp hq
    rcases not_and_or.mp hBad with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hqS, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hqS, h⟩)
  have hBad : Bad.card ≤ A₆.card + A₈.card := (card_le_card hSub).trans (card_union_le _ _)
  have hPart : (squarefreeJoint N T w Y).card + Bad.card = S.card :=
    card_filter_add_card_filter_not (s := S)
      (fun q => Squarefree (q + 6) ∧ Squarefree (stripFive (q + 8)))
  change S.card ≤ _ + 2 * (B / Y)
  omega

private theorem squarefree_divisor_power {n : ℕ} (h : Squarefree n) :
    (2 : ℝ)^n.primeFactorsList.length ≤ (n.divisors.card : ℝ) := by
  have hc : n.primeFactors.card = n.primeFactorsList.length :=
    List.toFinset_card_of_nodup h.nodup_primeFactorsList
  rw [← hc]
  exact_mod_cast ChenSquareSample.WindowModel.distinct_divisors (Nat.pos_of_ne_zero h.ne_zero)

private theorem factor_power_le_right_moment {q : ℕ} (hq : 0 < q)
    (h₆ : Squarefree (q + 6)) (h₈ : Squarefree (stripFive (q + 8))) :
    (2 : ℝ)^jointFactors q ≤ rightDivisorMoment 1 q := by
  have hD : 1 ≤ divisorMoment 1 q := by
    unfold divisorMoment
    simp only [pow_one]
    exact one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos hq))
      (Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos (by omega)))
  calc
    _ ≤ ((q + 6).divisors.card : ℝ) * ((stripFive (q + 8)).divisors.card : ℝ) := by
      rw [jointFactors, pow_add]
      exact mul_le_mul (squarefree_divisor_power h₆) (squarefree_divisor_power h₈)
        (by positivity) (by positivity)
    _ ≤ _ := by
      unfold rightDivisorMoment
      simp only [pow_one]
      exact le_mul_of_one_le_left (by positivity) hD

private theorem six_clean_of_joint {N T w Y q : ℕ} (hY : Y ≤ w) (hq : q ∈ jointRight N T w Y) :
    q ∈ Ioc N (2 * N) ∧ q ≤ T ∧ rightWheel q ∧
      ∀ p ∈ Y.primesLE, 7 < p → ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ q + 8 ∧
        ¬ p ∣ T - q ∧ ¬ p ∣ T - q + 2 := by
  obtain ⟨hqI, hpI, _, _, hq₀, hq₂, hp₀, hp₂, _, _, hq₆, hq₈, hWheel⟩ := mem_filter.mp hq
  have hqT : q ≤ T := by have := (mem_Ioc.mp hpI).1; omega
  refine ⟨hqI, hqT, hWheel, fun p hp h7 => ?_⟩
  have hPrime := Nat.prime_of_mem_primesLE hp
  exact ⟨clean_mono hY hq₀ p hp, clean_mono hY hq₂ p hp, hq₆ p hp,
    fun hd => hq₈ p hp ((prime_dvd_strip_iff hPrime (by omega)).mpr hd),
    clean_mono hY hp₀ p hp, clean_mono hY hp₂ p hp⟩

/-- The tail for the total number of prime factors on the two additional
    right forms. Both exponential moments use the literal anchor density. -/
theorem eventually_joint_factor_tail :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T w Y K : ℕ) (ζ : ℝ),
        2 ≤ Y → Y ≤ w → w ≤ FareyBrun.cut (3 * N) 131072 →
        0 < ζ → ζ ≤ 1 → ζ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (Y : ℝ) →
        (((squarefreeJoint N T w Y).filter (fun q => K ≤ jointFactors q)).card : ℝ) ≤
          C * ((3 * N : ℕ) : ℝ) * density (rightRoots T) w * (1 / ζ)^D / (2 : ℝ)^K := by
  obtain ⟨C, D, hC, hMoment⟩ := physical_right_slice_moment 1
  refine ⟨C, D, hC, (hMoment).mono ?_⟩
  intro N hMoment T w Y K ζ hY hYw hw hζ hζ₁ hlog
  let B := 3 * N
  let Bad := (squarefreeJoint N T w Y).filter (fun q => K ≤ jointFactors q)
  let V := density (rightRoots T) w
  have hMass := hMoment T Bad Y w hYw hw
    (fun _ hq => six_clean_of_joint hYw (mem_filter.mp (mem_filter.mp hq).1).1)
  have hRatio : comparisonRatio B Y ≤ 1 / ζ := full_log_ratio hζ hζ₁ (by omega) hlog
  have hRatio₀ : 0 ≤ comparisonRatio B Y := by
    unfold comparisonRatio
    have h₁ := Real.log_nonneg (show 1 ≤ (B : ℝ) + 3 by linarith only [Nat.cast_nonneg (α := ℝ) B])
    have h₂ := Real.log_nonneg (show 1 ≤ (Y : ℝ) + 1 by linarith only [Nat.cast_nonneg (α := ℝ) Y])
    exact div_nonneg (by linarith only [h₁]) (by linarith only [h₂])
  have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local _ _
    (fun p hp => (rightRoots_local T p hp).2)
  have hCap : (∑ q ∈ Bad, rightDivisorMoment 1 q) ≤ C * (B : ℝ) * V * (1 / ζ)^D :=
    hMass.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRatio₀ hRatio _)
      (mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg B)) hV))
  apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
  calc
    _ = ∑ _q ∈ Bad, (2 : ℝ)^K := by simp [Bad, mul_comm]
    _ ≤ ∑ q ∈ Bad, rightDivisorMoment 1 q := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hS, hK⟩ := mem_filter.mp hq
      obtain ⟨hq, hs₆, hs₈⟩ := mem_filter.mp hS
      have hq₀ := (Nat.zero_le N).trans_lt (mem_Ioc.mp (mem_filter.mp hq).1).1
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK).trans
        (factor_power_le_right_moment hq₀ hs₆ hs₈)
    _ ≤ _ := hCap

private theorem eventually_relative_square_loss {ζ ε : ℝ} (hζ : 0 < ζ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ T w Y : ℕ, w ≤ 3 * N → 2 ≤ Y →
      ζ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (Y : ℝ) →
      ((2 * (3 * N / Y) : ℕ) : ℝ) ≤ ε * (N : ℝ) * density (rightRoots T) w := by
  obtain ⟨A₀, hA₀, hLower⟩ := eventually_density_log
  have hSmall := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually
    (ChenPrescribedProgressions.log_power_le 6 hζ (show 0 < ε * A₀ / 6 by positivity))
  filter_upwards [hLower, hSmall, eventually_ge_atTop (2 : ℕ)] with N hLower hSmall hN T w Y hw hY hlog
  let B := 3 * N
  let L := Real.log (B : ℝ)
  have hB : 0 < (B : ℝ) := Nat.cast_pos.mpr (show 0 < B by unfold B; omega)
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (show 1 < B by unfold B; omega))
  have hY₀ : 0 < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPow : (B : ℝ)^ζ ≤ (Y : ℝ) := by
    rw [Real.rpow_def_of_pos hB, ← Real.exp_log hY₀]
    apply Real.exp_le_exp.mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log hB (by linarith)) hζ.le).trans hlog
  have hQ : L^6 ≤ (ε * A₀ / 6) * (Y : ℝ) :=
    hSmall.trans (mul_le_mul_of_nonneg_left hPow (by positivity))
  have hNorm : 6 / (Y : ℝ) ≤ ε * (A₀ / L^6) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hY₀ (pow_pos hL 6)]
    linarith only [hQ]
  calc
    _ ≤ 2 * ((B : ℝ) / (Y : ℝ)) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.cast_div_le (α := ℝ) (m := B) (n := Y)) (by norm_num)
    _ = (N : ℝ) * (6 / (Y : ℝ)) := by unfold B; push_cast; ring
    _ ≤ (N : ℝ) * (ε * (A₀ / L^6)) := mul_le_mul_of_nonneg_left hNorm (Nat.cast_nonneg _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hLower T w hw) hε.le) (Nat.cast_nonneg _)).trans_eq (by ring)

/-- Quantitative loss from the relative positive count to a squarefree
    two-form factor-count cutoff. The two removals each spend at most a
    quarter of the original lower-bound coefficient. -/
theorem eventually_bounded_joint_from_relative :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ (ζ a : ℝ), 0 < ζ → ζ ≤ 1 → 0 < a →
      ∀ᶠ N : ℕ in atTop, ∀ (T w Y K : ℕ),
        2 ≤ Y → Y ≤ w → w ≤ 3 * N → w ≤ FareyBrun.cut (3 * N) 131072 →
        ζ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (Y : ℝ) →
        a * (N : ℝ) * density (rightRoots T) w ≤ ((jointRight N T w Y).card : ℝ) →
        12 * C * (1 / ζ)^D ≤ a * (2 : ℝ)^K →
        (a / 2) * (N : ℝ) * density (rightRoots T) w ≤ ((boundedJoint N T w Y K).card : ℝ) := by
  obtain ⟨C, D, hC, hTail⟩ := eventually_joint_factor_tail
  refine ⟨C, D, hC, ?_⟩
  intro ζ a hζ hζ₁ ha
  filter_upwards [hTail, eventually_relative_square_loss hζ (show 0 < a / 4 by positivity),
    eventually_ge_atTop (8 : ℕ)] with N hTail hSq hN T w Y K hY hYw hwB hw hLog hLower hK
  let V := density (rightRoots T) w
  let Bad := (squarefreeJoint N T w Y).filter (fun q => K ≤ jointFactors q)
  have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local _ _
    (fun p hp => (rightRoots_local T p hp).2)
  have hScale : 3 * C * (1 / ζ)^D / (2 : ℝ)^K ≤ a / 4 := by
    apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
    linarith only [hK]
  have hTail' : (Bad.card : ℝ) ≤ (a / 4) * (N : ℝ) * V := by
    apply (hTail T w Y K ζ hY hYw hw hζ hζ₁ hLog).trans
    have h := mul_le_mul_of_nonneg_right hScale (mul_nonneg (Nat.cast_nonneg N) hV)
    convert h using 1 <;> push_cast <;> ring
  have hSq' : ((jointRight N T w Y).card : ℝ) ≤
      (squarefreeJoint N T w Y).card + (a / 4) * (N : ℝ) * V := calc
    _ ≤ (↑((squarefreeJoint N T w Y).card + 2 * (3 * N / Y)) : ℝ) :=
      Nat.cast_le.mpr (joint_squarefree_loss hN (by omega))
    _ ≤ _ := by
      have h := hSq T w Y hwB hY hLog
      push_cast at h ⊢
      exact add_le_add le_rfl h
  have hPart : ((boundedJoint N T w Y K).card : ℝ) + (Bad.card : ℝ) =
      ((squarefreeJoint N T w Y).card : ℝ) := by
    exact_mod_cast (show (boundedJoint N T w Y K).card + Bad.card = (squarefreeJoint N T w Y).card by
      simpa only [boundedJoint, Bad, not_lt] using
        card_filter_add_card_filter_not (s := squarefreeJoint N T w Y) (fun q => jointFactors q < K))
  linarith only [hLower, hSq', hTail', hPart]

def logFactorCap (K₀ D Q : ℕ) : ℕ :=
  K₀ + (4 * D + 12) * (Nat.log 2 Q + 1)

/-- At the canonical choices H=Q and ζ=γ/4, a logarithmic rank cutoff makes
    the exponential factor tail less than the prescribed part of the main
    term. -/
theorem log_factor_cap_pays {C c₀ : ℝ} (hC : 0 < C) (hc₀ : 0 < c₀) (D b' : ℕ) :
    ∃ K₀ : ℕ, ∀ Q ≥ 1,
      let ζ := maskExponent (rankAlpha Q) Q b' / 4
      let a := (c₀ * rankAlpha Q ^ 2)^2 / 100800
      12 * C * (1 / ζ)^D ≤ a * (2 : ℝ)^logFactorCap K₀ D Q := by
  let P := (2 : ℝ)^42 * ((b' : ℝ) + 2)
  let J := 4 * D + 12
  have hDen : 0 < c₀^2 / 100800 := by positivity
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt (12 * C * P^D / (c₀^2 / 100800))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨K₀, ?_⟩
  intro Q hQ ζ a
  let x : ℝ := Q
  have hx₁ : 1 ≤ x := Nat.one_le_cast.mpr hQ
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hζ : 0 < ζ := by unfold ζ maskExponent rankAlpha; positivity
  have hPos : 0 < x + (b' : ℝ) + 1 := by positivity
  have hInv : 1 / ζ ≤ P * x^4 := by
    have hLin : x + (b' : ℝ) + 1 ≤ ((b' : ℝ) + 2) * x := by
      nlinarith only [mul_nonneg (show 0 ≤ (b' : ℝ) + 1 by positivity) (sub_nonneg.mpr hx₁)]
    calc
      _ = ((2 : ℝ)^42 * (x + (b' : ℝ) + 1)) * x^3 := by
        unfold ζ maskExponent rankAlpha
        change 1 / ((1 / x^3 / ((2 : ℝ)^40 * (x + (b' : ℝ) + 1))) / 4) = _
        field_simp [hx.ne', hPos.ne']
        ring
      _ ≤ ((2 : ℝ)^42 * (((b' : ℝ) + 2) * x)) * x^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLin (by positivity)) (by positivity)
      _ = _ := by unfold P; ring
  have hPower : (1 / ζ)^D ≤ P^D * x^(4 * D) := by
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (by positivity : 0 ≤ 1 / ζ) hInv D
  have hSmall : x ≤ (2 : ℝ)^(Nat.log 2 Q + 1) := by
    unfold x
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Q).le
  have hSmallPow : x^J ≤ (2 : ℝ)^(J * (Nat.log 2 Q + 1)) := by
    simpa only [← pow_mul, Nat.mul_comm (Nat.log 2 Q + 1) J] using pow_le_pow_left₀ hx.le hSmall J
  have hCoef : 12 * C * P^D ≤ (c₀^2 / 100800) * (2 : ℝ)^K₀ := by
    simpa only [mul_comm] using (div_le_iff₀ hDen).mp hK₀.le
  apply le_of_mul_le_mul_right _ (pow_pos hx 12)
  calc
    _ ≤ (12 * C * P^D) * x^J := by
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPower (by positivity : 0 ≤ 12 * C)) (pow_nonneg hx.le 12)
      apply h.trans_eq
      unfold J
      rw [pow_add]
      ring
    _ ≤ ((c₀^2 / 100800) * (2 : ℝ)^K₀) * (2 : ℝ)^(J * (Nat.log 2 Q + 1)) :=
      mul_le_mul hCoef hSmallPow (pow_nonneg hx.le _) (by positivity)
    _ = (c₀^2 / 100800) * (2 : ℝ)^logFactorCap K₀ D Q := by
      rw [logFactorCap, pow_add]
      unfold J
      ring
    _ = _ := by
      unfold a rankAlpha
      change c₀^2 / 100800 * (2 : ℝ)^logFactorCap K₀ D Q =
        ((c₀ * (1 / x^3)^2)^2 / 100800) * (2 : ℝ)^logFactorCap K₀ D Q * x^12
      field_simp [hx.ne']

#print axioms joint_squarefree_loss
#print axioms eventually_joint_factor_tail
#print axioms eventually_bounded_joint_from_relative
#print axioms log_factor_cap_pays

end QuantRowsToJoint39Omega
