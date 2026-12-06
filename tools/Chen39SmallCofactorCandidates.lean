import ChenNearRightProductSquarefree
import Chen39SmallCofactorSupport

/-!
# Physical candidates for small-cofactor removal

The existing squarefree candidates are kept in their original block
and original target window. The power cutoff is reduced on the same
four anchor forms.
-/

namespace Chen39SmallCofactorCandidates

open Finset Filter
open ChenNearRightAbundance ChenNearRightMultiplicity ChenNearRightRoughLogCount
open ChenNearRightSquarefreeLogCount ChenNearRightProductSquarefree
open ChenSquareSample.BrunCut Chen39SmallCofactorSupport Chen39SymmetricSquareSieve
open scoped Classical

structure CandidateData (X n q w : ℕ) : Prop where
  right_block : q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5))
  left_block : n - q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5))
  le_target : q ≤ n
  mod_six : q % 6 = 5
  genuine : Sol39Chen.ChenPrime (n - q) ∧ Sol39Chen.ChenPrime q
  square_cut : w ^ 2 < q + 6
  anchor_clean : Clean w (n - q) ∧ Clean w (n - q + 2) ∧ Clean w q ∧ Clean w (q + 2)
  shift_squarefree : Squarefree (q + 6) ∧ Squarefree (q + 8)
  product_squarefree : Squarefree (fullProduct n q)

/-- Even after squaring the floored inner cutoff, it is no larger than the
    lower edge of either physical summand interval. -/
theorem cutoff_square_le_scale {X : ℕ} {ξ : ℝ} (hX : 120 ≤ X) (hξ : ξ ≤ 1 / 8192) :
    ⌊(X : ℝ) ^ ξ⌋₊ ^ 2 ≤ 3 * X / 5 := by
  let w := ⌊(X : ℝ) ^ ξ⌋₊
  have hX₀ : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hX₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hX₉ : (9 : ℝ) ≤ X := by exact_mod_cast (show 9 ≤ X by omega)
  have hSqrt : Real.sqrt (X : ℝ) ≤ (X : ℝ) / 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith only [mul_nonneg hX₀ (sub_nonneg.mpr hX₉)]
  have hScale : (X : ℝ) ≤ 3 * ((3 * X / 5 : ℕ) : ℝ) := by
    exact_mod_cast (show X ≤ 3 * (3 * X / 5) by omega)
  have hFloor : (w : ℝ) ≤ (X : ℝ) ^ ξ := Nat.floor_le (Real.rpow_nonneg hX₀ _)
  have hPower : ((w : ℝ) ^ 2) ≤ ((3 * X / 5 : ℕ) : ℝ) := by
    calc
      _ ≤ ((X : ℝ) ^ ξ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hFloor _
      _ = (X : ℝ) ^ (ξ * 2) := by rw [Real.rpow_mul hX₀, Real.rpow_ofNat]
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX₁ (by linarith only [hξ])
      _ = Real.sqrt (X : ℝ) := (Real.sqrt_eq_rpow _).symm
      _ ≤ _ := by linarith only [hSqrt, hScale]
  exact_mod_cast hPower

/-- The labelled cofactor estimate applies to the actual sparse-square
    candidates, with the same target and summand in every field. -/
theorem mem_candidate {X z n q : ℕ} {β ξ : ℝ} (hX : 120 ≤ X) (hβ : 0 < β)
    (hξ : ξ ≤ min (β / 2) (1 / 8192)) (hq : q ∈ productSquarefreeAnchored X z n β) :
    CandidateData X n q ⌊(X : ℝ) ^ ξ⌋₊ := by
  let w := ⌊(X : ℝ) ^ ξ⌋₊
  obtain ⟨hSquarefree, hProduct⟩ := mem_filter.mp hq
  obtain ⟨hAnchor, hShifts⟩ := mem_filter.mp hSquarefree
  have hCentral : q ∈ centralNear X z n := (mem_filter.mp hAnchor).1
  obtain ⟨hNear, hRight, hLeft⟩ := mem_filter.mp hCentral
  obtain ⟨hRange, hpChen, hqChen, hMod, _⟩ := mem_filter.mp hNear
  have hqn : q ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hRange)
  have hBound : w ^ 2 < q + 6 :=
    ((cutoff_square_le_scale hX (hξ.trans (min_le_right ..))).trans_lt (mem_Ioc.mp hRight).1).trans
      (by omega)
  have hCut (ℓ : ℕ) (hℓ : ℓ ∈ w.primesLE) :
      ¬ ℓ ∣ q ∧ ¬ ℓ ∣ q + 2 ∧ ¬ ℓ ∣ n - q ∧ ¬ ℓ ∣ n - q + 2 := by
    obtain ⟨hℓw, hPrime⟩ := Nat.mem_primesLE.mp hℓ
    have h₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hPow : (X : ℝ) ^ ξ ≤ (X : ℝ) ^ (β / 2) :=
      Real.rpow_le_rpow_of_exponent_le h₁ (hξ.trans (min_le_left ..))
    have hFloor : (w : ℝ) ≤ (X : ℝ) ^ ξ :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact anchor_prime_exclusions_at_X hX hβ hAnchor hPrime
      ((Nat.cast_le.mpr hℓw).trans (hFloor.trans hPow))
  exact ⟨hRight, hLeft, hqn, hMod, ⟨hpChen, hqChen⟩, hBound,
    ⟨fun ℓ hℓ => (hCut ℓ hℓ).2.2.1, fun ℓ hℓ => (hCut ℓ hℓ).2.2.2,
      fun ℓ hℓ => (hCut ℓ hℓ).1, fun ℓ hℓ => (hCut ℓ hℓ).2.1⟩,
    ⟨hShifts.1, hShifts.2.2⟩, hProduct⟩

theorem small_cofactor_of_candidate {X n q w Y : ℕ} (h : CandidateData X n q w)
    (hY : Y ≤ w) (hTwo : (q + 6).primeFactorsList.length = 2) (hSmall : (q + 6).minFac ≤ Y) :
    lambdaTwo (q + 8) = 0 ∨
      ∃ r ∈ Y.primesLE, ∃ s ∈ insert 1 w.primesLE,
        r.Coprime s ∧ survivesLabels n w r s q ∧
          lambdaTwo (q + 6) * lambdaTwo (q + 8) ≤
            4 * Real.log ((n + 8 : ℕ) : ℝ)^2 * Real.log (r : ℝ) * cofactorLog n s :=
  small_cofactor_pointwise h.le_target hY h.mod_six h.square_cut h.anchor_clean
    h.shift_squarefree.1 h.shift_squarefree.2 hTwo hSmall

/-- The existing power-saving exception set and its explicit logarithmic
    candidate count apply with any fixed inner exponent in the stated range. -/
theorem near_pairs_logarithmic_physical_candidates :
    ∃ β c K δ : ℝ, 0 < β ∧ β < 1 / 262144 ∧ 0 < c ∧ 0 < K ∧ 0 < δ ∧ δ < 1 ∧
      ∀ ξ : ℝ, 0 < ξ → ξ ≤ min (β / 2) (1 / 8192) →
        ∃ X₀ : ℕ, ∀ X ≥ X₀,
          let z := ChenNearRightRows.sieveCut c X
          let w := ⌊(X : ℝ) ^ ξ⌋₊
          let H := K * (X : ℝ) /
            (Chen39NextPositive.scaleLog X ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)
          let bad := (ChenPowerRows.window X).filter (fun n =>
            ((centralNearAnchored X z n β).card : ℝ) < H)
          11 ≤ w ∧ ((bad.card : ℝ) ≤ 16 * (X : ℝ) ^ (1 - δ)) ∧
            ∀ n ∈ ChenPowerRows.window X, n ∉ bad →
              let A := productSquarefreeAnchored X z n β
              H / 4 ≤ (A.card : ℝ) ∧ ∀ q ∈ A, CandidateData X n q w := by
  obtain ⟨β, c, K, δ, hβ, hβ', hc, hK, hδ, hδ', T, hCount⟩ := near_pairs_logarithmic_product_squarefree
  refine ⟨β, c, K, δ, hβ, hβ', hc, hK, hδ, hδ', ?_⟩
  intro ξ hξ₀ hξ
  have hPow := (tendsto_rpow_atTop hξ₀).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨W, hW⟩ := eventually_atTop.mp (hPow.eventually_ge_atTop (11 : ℝ))
  refine ⟨max T (max W 120), ?_⟩
  intro X hX z w H bad
  have hXT : T ≤ X := (le_max_left ..).trans hX
  have hXW : W ≤ X := (le_max_left W 120).trans ((le_max_right ..).trans hX)
  have hX120 : 120 ≤ X := (le_max_right W 120).trans ((le_max_right ..).trans hX)
  have hw : 11 ≤ w := Nat.le_floor (hW X hXW)
  obtain ⟨hBad, hGood⟩ := hCount X hXT
  refine ⟨hw, hBad, ?_⟩
  intro n hn hNB A
  exact ⟨(hGood n hn hNB).2, fun q hq => mem_candidate hX120 hβ hξ hq⟩

#print axioms cutoff_square_le_scale
#print axioms mem_candidate
#print axioms small_cofactor_of_candidate
#print axioms near_pairs_logarithmic_physical_candidates

end Chen39SmallCofactorCandidates
