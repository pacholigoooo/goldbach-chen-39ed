import QuantRowsToJoint39OmegaFinal

/-! Use the first divisor moment on the shifted adjacent pair itself. The
Euler product for comparing sieve cutoffs and the Euler product for the
divisor moment have separate upper limits. -/

namespace Chen39ShiftPairOmega

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Omega
open QuantRowsToJoint39Moment ChenAllResidueRows
open scoped Classical Topology
noncomputable section

open private QuantRowsToJoint39Moment.rough_divisor_moment_six
  QuantRowsToJoint39Moment.density_nonneg_local
  from QuantRowsToJoint39Moment
open private QuantRowsToJoint39FourMoment.shiftedRoots QuantRowsToJoint39FourMoment.shiftedRoots_card
  QuantRowsToJoint39FourMoment.shiftedRoots_mass QuantRowsToJoint39FourMoment.shiftedRoots_density
  QuantRowsToJoint39FourMoment.shifted_sifted QuantRowsToJoint39FourMoment.cut_shift
  from QuantRowsToJoint39FourMoment
open private QuantRowsToJoint39Omega.six_clean_of_joint QuantRowsToJoint39Omega.squarefree_divisor_power
  QuantRowsToJoint39Omega.eventually_relative_square_loss from QuantRowsToJoint39Omega
open private ChenAllResidueRows.strip_dvd from ChenAllResidueRows
open private ChenSquareSample.RoughModel.tau_dvd from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def bandEuler (y w : ℕ) : ℝ := primeProduct (w.primesLE \ y.primesLE)

private theorem bandEuler_nonneg (y w : ℕ) : 0 ≤ bandEuler y w :=
  zero_le_one.trans (product_one_le _ (fun _ hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1))

private theorem primeProduct_union_upper (P A : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hA : ∀ p ∈ A, p.Prime) :
    primeProduct (P ∪ A) ≤ primeProduct P * primeProduct A := by
  have hInter := product_one_le (P ∩ A) (fun p hp => hP p (mem_inter.mp hp).1)
  have hUnion := product_one_le (P ∪ A)
    (fun p hp => (mem_union.mp hp).elim (hP p) (hA p))
  calc
    _ ≤ primeProduct (P ∪ A) * primeProduct (P ∩ A) :=
      le_mul_of_one_le_right (zero_le_one.trans hUnion) hInter
    _ = _ := by unfold primeProduct; rw [prod_union_inter]

private theorem density_cut_seven (R : (p : ℕ) → Finset (ZMod p)) {y w : ℕ}
    (hy : 36 ≤ y) (hyw : y ≤ w) (hLocal : ∀ p, p.Prime →
      (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) :
    density R y ≤ density R w * bandEuler y w ^ 7 := by
  let P := w.primesLE \ y.primesLE
  have hSub : y.primesLE ⊆ w.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hyw, Nat.prime_of_mem_primesLE hp⟩
  have hProd : (∏ p ∈ P, (1 - localMass R p)) * density R y = density R w := prod_sdiff hSub
  have hEuler : 1 ≤ ∏ p ∈ P, ((1 - localMass R p) * (1 + 1 / ((p : ℝ) - 1))^7) := by
    apply one_le_prod₀
    intro p hp
    obtain ⟨hpW, hpY⟩ := mem_sdiff.mp hp
    have hPrime := Nat.prime_of_mem_primesLE hpW
    have hYp : y ≤ p := (lt_of_not_ge (fun h => hpY (Nat.mem_primesLE.mpr ⟨h, hPrime⟩))).le
    have hp36 : (36 : ℝ) ≤ p := by exact_mod_cast hy.trans hYp
    have hp₀ : (0 : ℝ) < p := by linarith only [hp36]
    have hp₁ : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp36]
    have hRec : 0 ≤ 1 / ((p : ℝ) - 1) := one_div_nonneg.mpr hp₁.le
    have hBern := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((p : ℝ) - 1) by linarith only [hRec]) 7
    norm_num only [Nat.cast_ofNat] at hBern
    have hMass : localMass R p ≤ 6 / (p : ℝ) := div_le_div_of_nonneg_right
      (by exact_mod_cast (hLocal p hPrime).1) hp₀.le
    have hBase : 0 ≤ 1 - localMass R p := by linarith only [(hLocal p hPrime).2]
    calc
      1 ≤ (1 - 6 / (p : ℝ)) * (1 + 7 * (1 / ((p : ℝ) - 1))) := by
        rw [show (1 - 6 / (p : ℝ)) * (1 + 7 * (1 / ((p : ℝ) - 1))) =
          1 + ((p : ℝ) - 36) / ((p : ℝ) * ((p : ℝ) - 1)) by
            field_simp [hp₀.ne', hp₁.ne']
            ring]
        exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hp36) (mul_nonneg hp₀.le hp₁.le))
      _ ≤ _ := mul_le_mul (sub_le_sub_left hMass 1) hBern (by positivity) hBase
  rw [prod_mul_distrib, prod_pow] at hEuler
  have hV := QuantRowsToJoint39Moment.density_nonneg_local R y (fun p hp => (hLocal p hp).2)
  have h := mul_le_mul_of_nonneg_right hEuler hV
  change 1 * density R y ≤ ((∏ p ∈ P, (1 - localMass R p)) * bandEuler y w ^ 7) * density R y at h
  rwa [one_mul, mul_right_comm, hProd] at h

private theorem shift_pair_dominates {q : ℕ}
    (h₆ : Squarefree (q + 6)) (h₈ : Squarefree (stripFive (q + 8))) :
    (2 : ℝ)^jointFactors q ≤ ((q + 6).divisors.card : ℝ) * (q + 8).divisors.card := by
  have hτ := ChenSquareSample.RoughModel.tau_dvd (by omega : 0 < q + 8)
    (ChenAllResidueRows.strip_dvd (q + 8))
  rw [jointFactors, pow_add]
  exact mul_le_mul (QuantRowsToJoint39Omega.squarefree_divisor_power h₆)
    ((QuantRowsToJoint39Omega.squarefree_divisor_power h₈).trans (Nat.cast_le.mpr hτ))
    (by positivity) (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
/-- One first moment of the two extra shifts bounds the total factor tail.
Only the primes up to the true Chen cutoff enter the density comparison. -/
theorem eventually_shift_pair_factor_tail :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (T w Y K : ℕ), 36 ≤ Y → Y ≤ w → w ≤ FareyBrun.cut (3 * N) 131072 →
        (((squarefreeJoint N T w Y).filter (fun q => K ≤ jointFactors q)).card : ℝ) ≤
          C * ((3 * N : ℕ) : ℝ) * density (rightRoots T) w *
            bandEuler Y w ^ 7 * bandEuler Y (3 * N + 8) ^ D / (2 : ℝ)^K := by
  have hFive (p : ℕ) (hp : p ∈ ({5} : Finset ℕ)) : p.Prime := by
    obtain rfl := mem_singleton.mp hp
    decide
  obtain ⟨C, D, hC, hMoment⟩ := QuantRowsToJoint39Moment.rough_divisor_moment_six
    upper_progressions_six absorbed_rounding_six ({5} : Finset ℕ) hFive 1
  have hScale : Tendsto (fun N : ℕ => 3 * N + 6) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with N hN
    omega
  refine ⟨2 * C * (5 / 4 : ℝ)^D, D, by positivity, ?_⟩
  filter_upwards [hScale.eventually hMoment, eventually_ge_atTop (2 : ℕ)] with N hMoment hN
  intro T w Y K hY hYw hw
  let B := 3 * N
  let S := (squarefreeJoint N T w Y).filter (fun q => K ≤ jointFactors q)
  let A := S.image (fun q => q + 6)
  let R := QuantRowsToJoint39FourMoment.shiftedRoots (rightRoots T)
  let P := (B + 8).primesLE \ Y.primesLE
  have hLocal (p : ℕ) (hp : p.Prime) : (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5 := by
    simpa only [R, QuantRowsToJoint39FourMoment.shiftedRoots_card,
      QuantRowsToJoint39FourMoment.shiftedRoots_mass] using rightRoots_local T p hp
  have hSupport : A ⊆ sifted R Y 0 (B + 6) := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    have hJ : q ∈ jointRight N T w Y := (mem_filter.mp (mem_filter.mp hq).1).1
    obtain ⟨hqI, hqT, _, hqClean⟩ := QuantRowsToJoint39Omega.six_clean_of_joint hYw hJ
    have hUpper := (mem_Ioc.mp hqI).2
    have hBase : q ∈ sifted (rightRoots T) Y 0 B :=
      (mem_sifted_rightRoots_iff hqT).mpr ⟨by unfold B; omega, hqClean⟩
    exact QuantRowsToJoint39FourMoment.shifted_sifted hBase
  have hClean (t : ℕ) (ht : t ∈ A) : 0 < t ∧
      ∀ p ∈ Y.primesLE, p ∉ ({5} : Finset ℕ) → ¬p ∣ t ∧ ¬p ∣ t + 2 := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    have hJ : q ∈ jointRight N T w Y := (mem_filter.mp (mem_filter.mp hq).1).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h₆, h₈, _⟩ := mem_filter.mp hJ
    refine ⟨by omega, fun p hp hpFive => ⟨h₆ p hp, ?_⟩⟩
    have hpP := Nat.prime_of_mem_primesLE hp
    have hpNe : p ≠ 5 := fun h => hpFive (mem_singleton.mpr h)
    exact fun h => h₈ p hp ((prime_dvd_strip_iff hpP hpNe).mpr h)
  have hDiv := hMoment R A Y ((hYw.trans hw).trans (QuantRowsToJoint39FourMoment.cut_shift B))
    hLocal hSupport hClean
  have hImage :
      (∑ t ∈ A, (t.divisors.card : ℝ)^1 * ((t+2).divisors.card : ℝ)^1) =
        ∑ q ∈ S, ((q+6).divisors.card : ℝ) * (q+8).divisors.card := by
    unfold A
    rw [sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
    simp only [pow_one]
  rw [hImage] at hDiv
  have hDensity : density R Y ≤ density (rightRoots T) w * bandEuler Y w ^ 7 := by
    simpa only [R, QuantRowsToJoint39FourMoment.shiftedRoots_density] using
      density_cut_seven R hY hYw hLocal
  have hEuler (p : ℕ) (hp : p ∈ P) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hUnion : primeProduct (P ∪ {5}) ≤ bandEuler Y (B + 8) * (5 / 4 : ℝ) := by
    simpa only [P, bandEuler, five_euler_factor] using
      (primeProduct_union_upper P ({5} : Finset ℕ) hEuler hFive)
  have hU₀ : 0 ≤ primeProduct (P ∪ {5}) :=
    zero_le_one.trans (product_one_le _ (fun p hp => (mem_union.mp hp).elim (hEuler p) (hFive p)))
  have hV₀ : 0 ≤ density (rightRoots T) w :=
    QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun p hp => (rightRoots_local T p hp).2)
  have hR₀ : 0 ≤ density R Y :=
    QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun p hp => (hLocal p hp).2)
  have hB : ((B + 6 : ℕ) : ℝ) ≤ 2 * (B : ℝ) := by
    exact_mod_cast (show B + 6 ≤ 2 * B by unfold B; omega)
  have hDiv' : (∑ q ∈ S, ((q+6).divisors.card : ℝ) * (q+8).divisors.card) ≤
      (2 * C * (5 / 4 : ℝ)^D) * (B : ℝ) * density (rightRoots T) w *
        bandEuler Y w ^ 7 * bandEuler Y (B + 8) ^ D := calc
    _ ≤ C * ((B + 6 : ℕ) : ℝ) * density R Y * primeProduct (P ∪ {5}) ^ D := hDiv
    _ ≤ C * (2 * (B : ℝ)) * (density (rightRoots T) w * bandEuler Y w ^ 7) *
        (bandEuler Y (B + 8) * (5 / 4 : ℝ)) ^ D :=
      mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left hB hC.le) hDensity hR₀ (by positivity))
        (pow_le_pow_left₀ hU₀ hUnion D) (pow_nonneg hU₀ _) (by
          exact mul_nonneg (by positivity) (mul_nonneg hV₀ (pow_nonneg (bandEuler_nonneg ..) _)))
    _ = _ := by rw [mul_pow]; ring
  apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) K)).mpr
  calc
    _ = ∑ _q ∈ S, (2 : ℝ)^K := by simp [S, mul_comm]
    _ ≤ ∑ q ∈ S, ((q+6).divisors.card : ℝ) * (q+8).divisors.card := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hSq, hK⟩ := mem_filter.mp hq
      obtain ⟨_, h₆, h₈⟩ := mem_filter.mp hSq
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hK).trans (shift_pair_dominates h₆ h₈)
    _ ≤ _ := hDiv'

set_option maxHeartbeats 1200000 in
theorem eventually_split_bounded_joint_from_relative :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ (ζ a : ℝ), 0 < ζ → 0 < a →
      ∀ᶠ N : ℕ in atTop, ∀ (T w Y K : ℕ),
        36 ≤ Y → Y ≤ w → w ≤ 3 * N → w ≤ FareyBrun.cut (3 * N) 131072 →
        ζ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (Y : ℝ) →
        a * (N : ℝ) * density (rightRoots T) w ≤ ((jointRight N T w Y).card : ℝ) →
        12 * C * bandEuler Y w ^ 7 * bandEuler Y (3 * N + 8) ^ D ≤ a * (2 : ℝ)^K →
        (a / 2) * (N : ℝ) * density (rightRoots T) w ≤ ((boundedJoint N T w Y K).card : ℝ) := by
  obtain ⟨C, D, hC, hTail⟩ := eventually_shift_pair_factor_tail
  refine ⟨C, D, hC, ?_⟩
  intro ζ a hζ ha
  filter_upwards [hTail, QuantRowsToJoint39Omega.eventually_relative_square_loss hζ
    (show 0 < a / 4 by positivity), eventually_ge_atTop (8 : ℕ)] with N hTail hSq hN
  intro T w Y K hY hYw hw hwCut hLog hLower hPay
  let V := density (rightRoots T) w
  let Bad := (squarefreeJoint N T w Y).filter (fun q => K ≤ jointFactors q)
  have hV : 0 ≤ V :=
    QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun p hp => (rightRoots_local T p hp).2)
  have hScale : 3 * C * bandEuler Y w ^ 7 * bandEuler Y (3 * N + 8) ^ D /
      (2 : ℝ)^K ≤ a / 4 := by
    apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
    linarith only [hPay]
  have hBad : (Bad.card : ℝ) ≤ (a / 4) * (N : ℝ) * V := by
    apply (hTail T w Y K hY hYw hwCut).trans
    have h := mul_le_mul_of_nonneg_right hScale (mul_nonneg (Nat.cast_nonneg N) hV)
    convert h using 1 <;> push_cast <;> ring
  have hSquare : ((jointRight N T w Y).card : ℝ) ≤
      (squarefreeJoint N T w Y).card + (a / 4) * (N : ℝ) * V := calc
    _ ≤ (↑((squarefreeJoint N T w Y).card + 2 * (3 * N / Y)) : ℝ) :=
      Nat.cast_le.mpr (joint_squarefree_loss hN (by omega))
    _ ≤ _ := by
      have h := hSq T w Y hw (show 2 ≤ Y by omega) hLog
      push_cast at h ⊢
      exact add_le_add le_rfl h
  have hPart : ((boundedJoint N T w Y K).card : ℝ) + (Bad.card : ℝ) =
      ((squarefreeJoint N T w Y).card : ℝ) := by
    exact_mod_cast (show (boundedJoint N T w Y K).card + Bad.card = (squarefreeJoint N T w Y).card by
      simpa only [boundedJoint, Bad, not_lt] using
        card_filter_add_card_filter_not (s := squarefreeJoint N T w Y) (fun q => jointFactors q < K))
  linarith only [hPart, hSquare, hLower, hBad]

#print axioms eventually_shift_pair_factor_tail
#print axioms eventually_split_bounded_joint_from_relative

end
end Chen39ShiftPairOmega

