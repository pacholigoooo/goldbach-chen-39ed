import ChenNearRightRoughLogCount
import ChenSquareTailLittleO

/-!
The original-window lower bound supplies genuine ordered Chen pairs.
The uniform square-tail estimate is subtracted from each good target's
actual witness set. The small-prime exclusions certify that every
remaining witness has squarefree shifted values.
-/

namespace ChenNearRightSquarefreeLogCount

open Finset Filter
open ChenNearRightRows ChenNearRightRoughLogCount
open ChenNearRightMultiplicity ChenAllResidueRows
open ChenSquareTailLittleO
open scoped Classical

/-- Both shifted values and the original value before stripping a possible five are squarefree. -/
def SquarefreeShifts (q : ℕ) : Prop :=
  Squarefree (q + 6) ∧ Squarefree (stripFive (q + 8)) ∧ Squarefree (q + 8)

noncomputable def squarefreeAnchored (X z n : ℕ) (β : ℝ) : Finset ℕ :=
  (centralNearAnchored X z n β).filter SquarefreeShifts

private theorem squarefree_of_stripped {t : ℕ} (hfree : Squarefree (stripFive t))
    (hFive : ¬ 5 ∣ stripFive t) : Squarefree t := by
  by_cases hdiv : 5 ∣ t
  · have hProduct : 5 * stripFive t = t := by
      simpa only [stripFive, ite_eq_left hdiv, Nat.mul_comm] using Nat.div_mul_cancel hdiv
    have hPrime : Nat.Prime 5 := by decide
    rw [← hProduct, squarefree_mul_iff]
    exact ⟨Nat.coprime_iff_isRelPrime.mp (hPrime.coprime_iff_not_dvd.mpr hFive),
      hPrime.prime.squarefree, hfree⟩
  · simpa only [stripFive, ite_eq_right hdiv] using hfree

/-- A near endpoint with no large square divisor has all three squarefree shifts. -/
theorem squarefree_shifts_of_no_large_square {z n q : ℕ} (hz : 5 ≤ z)
    (hq : q ∈ nearEndpoints z n)
    (hNoLarge : ∀ r : ℕ, r.Prime → z < r →
      (¬ r ^ 2 ∣ q + 6) ∧ ¬ r ^ 2 ∣ stripFive (q + 8)) : SquarefreeShifts q := by
  obtain ⟨_, _, _, hSmall⟩ := (mem_filter.mp hq).2
  have hAll (r : ℕ) (hr : r.Prime) :
      (¬ r * r ∣ q + 6) ∧ ¬ r * r ∣ stripFive (q + 8) := by
    by_cases hle : r ≤ z
    · obtain ⟨hSix, hEight⟩ := hSmall r hr hle
      exact ⟨fun h => hSix ((dvd_mul_right r r).trans h),
        fun h => hEight ((dvd_mul_right r r).trans h)⟩
    · simpa only [pow_two] using hNoLarge r hr (lt_of_not_ge hle)
  have hSix := Nat.squarefree_iff_prime_squarefree.mpr (fun r hr => (hAll r hr).1)
  have hEight := Nat.squarefree_iff_prime_squarefree.mpr (fun r hr => (hAll r hr).2)
  exact ⟨hSix, hEight, squarefree_of_stripped hEight (hSmall 5 (by decide) hz).2⟩

private theorem anchored_bad_subset {X n : ℕ} {β c : ℝ} (hX : 120 ≤ X) (hβ : 0 < β)
    (hz : 5 ≤ sieveCut c X) :
    ((centralNearAnchored X (sieveCut c X) n β).filter (fun q => ¬ SquarefreeShifts q)) ⊆
      roughBad X n (β / 2) c := by
  intro q hq
  obtain ⟨hAnchor, hNot⟩ := mem_filter.mp hq
  have hCentral : q ∈ ChenNearRightAbundance.centralNear X (sieveCut c X) n :=
    (mem_filter.mp hAnchor).1
  have hNear : q ∈ nearEndpoints (sieveCut c X) n := (mem_filter.mp hCentral).1
  have hWitness : ∃ r : ℕ, r.Prime ∧ sieveCut c X < r ∧
      (r ^ 2 ∣ q + 6 ∨ r ^ 2 ∣ stripFive (q + 8)) := by
    by_contra hNone
    apply hNot (squarefree_shifts_of_no_large_square hz hNear ?_)
    intro r hr hLarge
    exact ⟨fun h => hNone ⟨r, hr, hLarge, Or.inl h⟩,
      fun h => hNone ⟨r, hr, hLarge, Or.inr h⟩⟩
  obtain ⟨r, hr, hLarge, hSq⟩ := hWitness
  have hLargeReal : c * Real.log (X : ℝ) < (r : ℝ) := by
    exact lt_of_not_ge (fun h => (not_le_of_gt hLarge) (Nat.le_floor h))
  exact mem_filter.mpr ⟨(mem_filter.mp hNear).1,
    fun ℓ hℓ hℓX => anchor_prime_exclusions_at_X hX hβ hAnchor hℓ hℓX,
    r, hr, hLargeReal, hSq⟩

/-- For every target outside the original anchored exceptional set, at least
half of its actual anchored witnesses survive with the specified squarefree shifts. -/
theorem near_pairs_logarithmic_squarefree :
    ∃ β c K δ : ℝ, 0 < β ∧ β < 1 / 262144 ∧ 0 < c ∧ 0 < K ∧ 0 < δ ∧ δ < 1 ∧
      ∃ X₀ : ℕ, ∀ X ≥ X₀,
        let z := sieveCut c X
        let H := K * (X : ℝ) /
          (Chen39NextPositive.scaleLog X ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)
        let bad := (ChenPowerRows.window X).filter (fun n =>
          ((centralNearAnchored X z n β).card : ℝ) < H)
        ((bad.card : ℝ) ≤ 16 * (X : ℝ) ^ (1 - δ)) ∧
          ∀ n ∈ ChenPowerRows.window X, n ∉ bad →
            ((centralNearAnchored X z n β).card : ℝ) / 2 ≤
              ((squarefreeAnchored X z n β).card : ℝ) ∧
            H / 2 ≤ ((squarefreeAnchored X z n β).card : ℝ) := by
  obtain ⟨β, c, K, δ, hβ, hβsmall, hc, hK, hδ, hδsmall, X₀, hNear⟩ :=
    near_pairs_logarithmic_anchored
  let A := (4 : ℝ) ^ 4 * (1 + Real.log (c + 2)) ^ 6
  have hA : 0 < A := by
    have hLog : 0 ≤ Real.log (c + 2) := Real.log_nonneg (by linarith only [hc])
    dsimp only [A]
    positivity
  let ε := K / (2 * A)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hLogAtTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hTail := rough_bad_card_uniform_little_o (half_pos hβ) hc ε hε
  refine ⟨β, c, K, δ, hβ, hβsmall, hc, hK, hδ, hδsmall, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (max 120 X₀), hTail, hLogAtTop.eventually_ge_atTop (5 / c)]
    with X hX hTailX hLogX
  dsimp only
  have hX120 : 120 ≤ X := (le_max_left ..).trans hX
  have hXX₀ : X₀ ≤ X := (le_max_right ..).trans hX
  let z := sieveCut c X
  have hz : 5 ≤ z := by
    change (5 : ℝ) / c ≤ Real.log (X : ℝ) at hLogX
    exact Nat.le_floor (by simpa only [Nat.cast_ofNat, mul_comm] using (div_le_iff₀ hc).mp hLogX)
  let D := Chen39NextPositive.scaleLog X ^ 4 * Real.log ((z : ℝ) + 2) ^ 6
  let G := Real.log (X : ℝ) ^ 4 * logLogFactor X ^ 6
  let H := K * (X : ℝ) / D
  have hD : 0 < D := by
    have hZ : 0 < Real.log ((z : ℝ) + 2) :=
      Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) z])
    exact mul_pos (pow_pos (Chen39NextPositive.scale_log_pos X) _) (pow_pos hZ _)
  have hDenom : D ≤ A * G := logarithmic_denominator_comparison hX120 hc
  refine ⟨hNear X hXX₀, ?_⟩
  intro n hn hNot
  let S := centralNearAnchored X z n β
  have hn₂ : n ≤ 2 * X := (mem_Icc.mp (mem_filter.mp hn).1).2
  have hS : H ≤ (S.card : ℝ) := le_of_not_gt (fun h => hNot (mem_filter.mpr ⟨hn, h⟩))
  have hTailHalf : ((roughBad X n (β / 2) c).card : ℝ) ≤ H / 2 := by
    refine (hTailX n hn₂).trans ?_
    change ε * (X : ℝ) / G ≤ (K * (X : ℝ) / D) / 2
    calc
      _ = (K * (X : ℝ) / 2) / (A * G) := by dsimp only [ε]; ring
      _ ≤ (K * (X : ℝ) / 2) / D := div_le_div_of_nonneg_left (by positivity) hD hDenom
      _ = _ := by ring
  have hRejected : (((S.filter (fun q => ¬ SquarefreeShifts q)).card) : ℝ) ≤ H / 2 :=
    (Nat.cast_le.mpr (card_le_card (anchored_bad_subset (n := n) hX120 hβ hz))).trans hTailHalf
  have hPart : ((squarefreeAnchored X z n β).card : ℝ) +
      (((S.filter (fun q => ¬ SquarefreeShifts q)).card) : ℝ) = (S.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) SquarefreeShifts
  change (S.card : ℝ) / 2 ≤ ((squarefreeAnchored X z n β).card : ℝ) ∧
    H / 2 ≤ ((squarefreeAnchored X z n β).card : ℝ)
  constructor <;> linarith only [hS, hRejected, hPart]

#print axioms ChenSquareTailLittleO.rough_bad_card_uniform_little_o
#print axioms ChenNearRightSquarefreeLogCount.squarefree_shifts_of_no_large_square
#print axioms ChenNearRightSquarefreeLogCount.near_pairs_logarithmic_squarefree

end ChenNearRightSquarefreeLogCount

