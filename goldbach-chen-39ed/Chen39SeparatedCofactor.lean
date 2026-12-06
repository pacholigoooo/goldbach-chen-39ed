import Chen39MiddleCofactor

/-! A convolution of two target-independent arithmetic functions for the
    middle-range test. Cross-square collisions cost a power of the scale. -/

namespace Chen39SeparatedCofactor

open Finset Filter Sol39Chen Chen39SymmetricSquareSieve Chen39CofactorLowerTail
open Chen39MiddleCofactor ChenHighBandAsymptotic ChenSquareSample.BrunCut
open ChenNearRightRoughLogCount ChenNearRightSquarefreeLogCount ChenNearRightProductSquarefree
open scoped Classical Topology
open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg Chen39SymmetricSquareSieve.lambdaTwo_upper
  from Chen39SymmetricSquareSieve
open private Chen39SmallCofactorEstimate.scale_log from Chen39SmallCofactorEstimate
noncomputable section

def anchor (X : ℕ) (β : ℝ) (t : ℕ) : Prop :=
  t ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧ ChenPrime t ∧
    Clean (ChenRoughQuantitativeBox39.roughCutoff (3 * X / 5) β) t ∧
    Clean (ChenRoughQuantitativeBox39.roughCutoff (3 * X / 5) β) (t + 2)

def rightSupport (X z : ℕ) (β : ℝ) (q : ℕ) : Prop :=
  anchor X β q ∧ q % 6 = 5 ∧ (∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z →
    ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ ChenAllResidueRows.stripFive (q + 8)) ∧ SquarefreeShifts q

def survivesMiddle (Y U q : ℕ) : ℝ :=
  if (q + 6).primeFactorsList.length = 2 ∧ Y < (q + 6).minFac ∧ (q + 6).minFac < U
    then 0 else rightWeight q

def leftFactor (X : ℕ) (β : ℝ) (p : ℕ) : ℝ := if anchor X β p then 1 else 0

def rightFactor (X z : ℕ) (β : ℝ) (q : ℕ) : ℝ :=
  if rightSupport X z β q then survivesMiddle (subpowerCut X) (highCut X (subpowerCut X)) q else 0

def convolution (X z n : ℕ) (β : ℝ) : ℝ :=
  ∑ q ∈ range (n + 1), leftFactor X β (n - q) * rightFactor X z β q

theorem mem_separated {X z n q : ℕ} {β : ℝ} :
    q ∈ squarefreeAnchored X z n β ↔ q ≤ n ∧ anchor X β (n - q) ∧ rightSupport X z β q := by
  constructor
  · intro h
    obtain ⟨ha, hsf⟩ := mem_filter.mp h
    obtain ⟨hc, hq₀, hq₂, hp₀, hp₂⟩ := mem_filter.mp ha
    obtain ⟨he, hqb, hpb⟩ := mem_filter.mp hc
    obtain ⟨hr, hp, hq, hm, hclean⟩ := mem_filter.mp he
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hr), ⟨hpb, hp, hp₀, hp₂⟩,
      ⟨hqb, hq, hq₀, hq₂⟩, hm, hclean, hsf⟩
  · rintro ⟨hn, ⟨hpb, hp, hp₀, hp₂⟩, ⟨hqb, hq, hq₀, hq₂⟩, hm, hclean, hsf⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (by omega), hp, hq, hm, hclean⟩, hqb, hpb⟩, hq₀, hq₂, hp₀, hp₂⟩, hsf⟩

theorem convolution_eq (X z n : ℕ) (β : ℝ) :
    convolution X z n β = ∑ q ∈ squarefreeAnchored X z n β,
      survivesMiddle (subpowerCut X) (highCut X (subpowerCut X)) q := by
  have hset : squarefreeAnchored X z n β =
      (range (n + 1)).filter (fun q => anchor X β (n - q) ∧ rightSupport X z β q) := by
    ext q
    simp only [mem_separated, mem_filter, mem_range, Nat.lt_succ_iff]
  rw [hset, sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases h : anchor X β (n - q) <;> by_cases h' : rightSupport X z β q <;>
    simp [leftFactor, rightFactor, h, h']

theorem sum_survives (S : Finset ℕ) (Y U : ℕ) :
    (∑ q ∈ S, survivesMiddle Y U q) = (∑ q ∈ S, rightWeight q) - middleWeight S Y U := by
  simp only [middleWeight, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  unfold survivesMiddle
  split_ifs <;> simp

theorem weight_range {n q : ℕ} (hq : q ≤ n) (Y U : ℕ) :
    0 ≤ survivesMiddle Y U q ∧ survivesMiddle Y U q ≤ 4 * Real.log ((n + 8 : ℕ) : ℝ) ^ 4 := by
  have h6 := Chen39SymmetricSquareSieve.lambdaTwo_nonneg (q + 6)
  have h8 := Chen39SymmetricSquareSieve.lambdaTwo_nonneg (q + 8)
  have h6' := Chen39SymmetricSquareSieve.lambdaTwo_upper (show q + 6 ≤ n + 8 by omega)
  have h8' := Chen39SymmetricSquareSieve.lambdaTwo_upper (show q + 8 ≤ n + 8 by omega)
  unfold survivesMiddle
  split_ifs
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨mul_nonneg h6 h8, (mul_le_mul h6' h8' h8 (by positivity)).trans_eq (by ring)⟩

theorem convolution_le_central_add {X z n : ℕ} {β : ℝ} (hX : 120 ≤ X) (hn : 0 < n)
    (hβ : 0 < β) (hcut : (8 : ℝ) ≤ (X : ℝ) ^ (β / 2)) :
    convolution X z n β ≤ centralRemainder X z n β +
      ((productBad X n (β / 2)).card : ℝ) * (4 * Real.log ((n + 8 : ℕ) : ℝ) ^ 4) := by
  let Y := subpowerCut X
  let U := highCut X Y
  let A := squarefreeAnchored X z n β
  let D := A.filter (fun q => ¬Squarefree (fullProduct n q))
  let P := productSquarefreeAnchored X z n β
  let B := 4 * Real.log ((n + 8 : ℕ) : ℝ) ^ 4
  have hsplit : (∑ q ∈ P, survivesMiddle Y U q) + ∑ q ∈ D, survivesMiddle Y U q =
      ∑ q ∈ A, survivesMiddle Y U q :=
    sum_filter_add_sum_filter_not A (fun q => Squarefree (fullProduct n q)) _
  have hsub : D ⊆ productBad X n (β / 2) := by
    intro q hq
    obtain ⟨hqA, hnot⟩ := mem_filter.mp hq
    by_contra h
    exact hnot (product_squarefree_of_not_bad hX hn hβ hcut hqA h)
  have hbad : (∑ q ∈ D, survivesMiddle Y U q) ≤ ((productBad X n (β / 2)).card : ℝ) * B := calc
    _ ≤ ∑ _q ∈ D, B := sum_le_sum fun q hq => (weight_range (mem_separated.mp (mem_filter.mp hq).1).1 Y U).2
    _ = (D.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by dsimp [B]; positivity)
  rw [convolution_eq]
  change (∑ q ∈ A, survivesMiddle Y U q) ≤ _ + _
  rw [← hsplit]
  exact add_le_add (sum_survives P Y U).le hbad

theorem eventually_cross_charge {η ε : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X →
      ((productBad X n η).card : ℝ) * (4 * Real.log ((n + 8 : ℕ) : ℝ) ^ 4) ≤
        ε * X / Real.log X ^ 2 := by
  let C := 64 / η + 12
  have hC : 0 < C := by dsimp [C]; positivity
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht := Real.tendsto_log_atTop.comp hc
  have hh := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) hη).bound
    (show 0 < ε / (64 * C) by positivity)
  filter_upwards [hc.eventually hh, ht.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop hη).comp hc).eventually_ge_atTop 8,
    eventually_ge_atTop (120 : ℕ)] with X hlog hT hcut hX
  intro n hn hn'
  let T := Real.log (X : ℝ)
  change 1 ≤ T at hT
  change 8 ≤ (X : ℝ) ^ η at hcut
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hTp := zero_lt_one.trans_le hT
  change ‖Real.log (X : ℝ) ^ (6 : ℝ)‖ ≤ ε / (64 * C) * ‖(X : ℝ) ^ η‖ at hlog
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hlog
  have hscale := Chen39SmallCofactorEstimate.scale_log (by omega : 8 ≤ X) hn'
  have hcard := product_bad_card_le hX (by omega : 0 < n) hn' hη hη' ((by norm_num : (2 : ℝ) ≤ 8).trans hcut)
  have hp := Real.rpow_nonneg hx.le (1 - η)
  apply (le_div_iff₀ (sq_pos_of_pos hTp)).mpr
  calc
    _ ≤ (C * (X : ℝ) ^ (1 - η)) * (4 * (2 * T) ^ 4) * T ^ 2 := by gcongr
    _ = (64 * C * (X : ℝ) ^ (1 - η)) * T ^ 6 := by ring
    _ ≤ (64 * C * (X : ℝ) ^ (1 - η)) * (ε / (64 * C) * (X : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ε * X := by
      have hm : (X : ℝ) ^ (1 - η) * (X : ℝ) ^ η = X := by
        rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
      calc
        _ = ε * ((X : ℝ) ^ (1 - η) * (X : ℝ) ^ η) := by field_simp
        _ = _ := by rw [hm]

theorem failure_convolution_small {β ε : ℝ} (hβ : 0 < β) (hβ' : β ≤ 2) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n, X ≤ n → n ≤ 2 * X → ∀ z, ¬HasRepresentation n →
      convolution X z n β ≤ ε * X / Real.log X ^ 2 := by
  have hhalf : 0 < β / 2 := by positivity
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [failure_central_small hβ (half_pos hε),
    eventually_cross_charge hhalf (by linarith only [hβ']) (half_pos hε),
    ((tendsto_rpow_atTop hhalf).comp hc).eventually_ge_atTop 8,
    eventually_ge_atTop (120 : ℕ)] with X hmid hcross hcut hX
  intro n hn hn' z hf
  apply (convolution_le_central_add hX (by omega) hβ hcut).trans
  exact (add_le_add (hmid n hn hn' z hf) (hcross n hn hn')).trans_eq (by ring)

def lowConvolution (X z : ℕ) (β ε : ℝ) : Finset ℕ :=
  (ChenPowerRows.window X).filter (fun n => convolution X z n β ≤ ε * X / Real.log X ^ 2)

def ConvolutionLowerTail (z : ℕ → ℕ) (β ε : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T,
    ((lowConvolution X (z X) β ε).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

theorem frozen_of_convolution_lower_tail {β ε : ℝ} {z : ℕ → ℕ}
    (hβ : 0 < β) (hβ' : β ≤ 2) (hε : 0 < ε) (h : ConvolutionLowerTail z β ε) :
    FrozenRightBound := by
  obtain ⟨δ, C, hd, hd', hC, T, hT⟩ := h
  obtain ⟨U, hU⟩ := eventually_atTop.mp (failure_convolution_small hβ hβ' hε)
  refine ⟨δ, C, hd, hd', hC, max T U, fun X hX => ?_⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card (t := lowConvolution X (z X) β ε) ?_))
    (hT X ((le_max_left ..).trans hX))
  intro n hn
  obtain ⟨hw, hm, hf⟩ := mem_filter.mp hn
  obtain ⟨hl, hh⟩ := mem_Icc.mp hw
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw, hm⟩,
    hU X ((le_max_right ..).trans hX) n (by omega) hh _ hf⟩

#print axioms convolution_eq
#print axioms convolution_le_central_add
#print axioms eventually_cross_charge
#print axioms failure_convolution_small
#print axioms frozen_of_convolution_lower_tail

end
end Chen39SeparatedCofactor
