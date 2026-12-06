import RightWindowHits

namespace Chen39Third

open Finset Filter Sol39ChenObstruction
open scoped Classical Topology

def ChenPrimesLE (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter (fun p => P2 (p + 2))

@[simp] theorem mem_chenPrimesLE {N p : ℕ} :
    p ∈ ChenPrimesLE N ↔ p ≤ N ∧ LeftEndpoint p := by
  simp only [ChenPrimesLE, mem_filter, Nat.mem_primesLE, and_assoc]

/-- The first coordinate in the existing right-window capacity may be restricted to Chen primes. -/
theorem good_card_le_chen_capacity (X : ℕ) :
    (Good X).card ≤ (ChenPrimesLE (2 * X)).card * (6 + (LiftedUpTo (2 * X)).card) := by
  let P := ChenPrimesLE (2 * X)
  let Q := range 6 ∪ LiftedUpTo (2 * X)
  let f : ℕ × ℕ → ℕ := fun z => z.1 + z.2
  have hSub : Good X ⊆ (P ×ˢ Q).image f := by
    intro n hn
    obtain ⟨hCandidate, hRep⟩ := mem_filter.mp hn
    obtain ⟨hInterval, hnMod⟩ := mem_filter.mp hCandidate
    have hnMax := (mem_Icc.mp hInterval).2
    obtain ⟨p, hpRange, hp, hRight⟩ := hRep
    let q := n - p
    have hq : RightEndpoint q := hRight
    have hpLe : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hpRange)
    have hsum : p + q = n := Nat.add_sub_of_le hpLe
    have hpP : p ∈ P := mem_chenPrimesLE.mpr ⟨hpLe.trans hnMax, hp⟩
    have hqP : q ∈ P := mem_chenPrimesLE.mpr ⟨by omega, hq.1⟩
    by_cases hpLarge : 5 < p
    · have hqQ : q ∈ Q := by
        by_cases hqLarge : 5 < q
        · apply mem_union_right
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),
            lifted_of_representation hnMod hp.1 hpLarge hqLarge hq hsum⟩
        · exact mem_union_left _ (mem_range.mpr (by omega))
      exact mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hpP, hqQ⟩, hsum⟩
    · exact mem_image.mpr ⟨(q, p), mem_product.mpr ⟨hqP, mem_union_left _
          (mem_range.mpr (by omega))⟩, by dsimp [f]; omega⟩
  have hQ : Q.card ≤ 6 + (LiftedUpTo (2 * X)).card := by
    simpa [Q] using (card_union_le (range 6) (LiftedUpTo (2 * X)))
  calc
    _ ≤ ((P ×ˢ Q).image f).card := card_le_card hSub
    _ ≤ P.card * Q.card := by rw [← card_product]; exact card_image_le
    _ ≤ _ := Nat.mul_le_mul_left _ hQ

-- The following count is the same arithmetic progression used in RightWindowHits.
private theorem candidate_count {X : ℕ} (hX : 360 ≤ X) :
    (X : ℝ) / 120 ≤ ((Candidates X).card : ℝ) := by
  let f := fun j : ℕ => 30 * (X / 20 + 1 + j) + 16
  have h : (range (X / 60 - 2)).card ≤ (Candidates X).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      have hj' := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
        by dsimp [f]; omega⟩
    · intro i _ j _ he
      dsimp [f] at he
      omega
  rw [card_range] at h
  have hNat : X ≤ 120 * (Candidates X).card := by omega
  have hReal : (X : ℝ) ≤ 120 * ((Candidates X).card : ℝ) := by exact_mod_cast hNat
  linarith only [hReal]

private theorem good_count_of_frozen (h : FrozenClaim) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / 240 ≤ ((Good X).card : ℝ) := by
  obtain ⟨δ, C, hδ, _, _, T, hWindow⟩ := h
  have hPower := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hPower.eventually_ge_atTop (240 * C), eventually_ge_atTop (max T 360)]
    with X hLarge hX
  have hXT := (le_max_left T 360).trans hX
  have hX360 := (le_max_right T 360).trans hX
  have hXPos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hPow : (X : ℝ) ^ (1 - δ) * (X : ℝ) ^ δ = X := by
    rw [← Real.rpow_add hXPos, sub_add_cancel, Real.rpow_one]
  have hError : C * (X : ℝ) ^ (1 - δ) ≤ (X : ℝ) / 240 := by
    calc
      _ = ((X : ℝ) ^ (1 - δ) * (240 * C)) / 240 := by ring
      _ ≤ ((X : ℝ) ^ (1 - δ) * (X : ℝ) ^ δ) / 240 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLarge (Real.rpow_nonneg hXPos.le _)) (by norm_num)
      _ = _ := by rw [hPow]
  have hBad : ((Bad X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
    refine le_trans ?_ (hWindow X hXT)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hCandidate, hBad⟩ := mem_filter.mp hn
    obtain ⟨hInterval, hnMod⟩ := mem_filter.mp hCandidate
    exact mem_filter.mpr ⟨hInterval, by omega, hBad⟩
  have hPart : ((Good X).card : ℝ) + ((Bad X).card : ℝ) = ((Candidates X).card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := Candidates X) HasRepresentation)
  linarith only [candidate_count hX360, hPart, hBad.trans hError]

/-- The analytic upper bound isolated from the finite capacity argument. -/
def ChenCapacityEstimate : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
    ((ChenPrimesLE (2 * X)).card : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
      K * (X : ℝ) * (1 + Real.log (Real.log (X : ℝ)))

/-- A Chen-prime upper bound turns a power saving in the frozen window into a
log-squared over log-log lower bound for the union of the lifted triple families. -/
theorem frozen_lifted_count_from_chen_capacity (hFrozen : FrozenClaim)
    (hChen : ChenCapacityEstimate) :
    ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, (Real.log (X : ℝ)) ^ 2 ≤
      480 * K * (1 + Real.log (Real.log (X : ℝ))) * ((LiftedUpTo (2 * X)).card : ℝ) := by
  obtain ⟨K, hK, hChen⟩ := hChen
  refine ⟨K, hK, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [good_count_of_frozen hFrozen, hChen, eventually_ge_atTop (2 : ℕ),
    hLog.eventually_ge_atTop (max 1 (2880 * K))] with X hGood hCount hX hLarge
  let L := Real.log (X : ℝ)
  let V := 1 + Real.log L
  let Q : ℝ := (LiftedUpTo (2 * X)).card
  have hXPos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hLarge
  have hLPos : 0 < L := zero_lt_one.trans_le hL₁
  have hVL : V ≤ L := by dsimp [V]; linarith only [Real.log_le_sub_one_of_pos hLPos]
  have hV₀ : 0 ≤ V := by dsimp [V]; linarith only [Real.log_nonneg hL₁]
  have hLarge' : 2880 * K ≤ L := (le_max_right _ _).trans hLarge
  have hQ₀ : 0 ≤ Q := Nat.cast_nonneg _
  have hCap : (X : ℝ) / 240 ≤ ((ChenPrimesLE (2 * X)).card : ℝ) * (6 + Q) :=
    hGood.trans (by
      dsimp [Q]
      exact_mod_cast good_card_le_chen_capacity X)
  have hQuant : L ^ 2 ≤ 240 * K * V * (6 + Q) := by
    apply le_of_mul_le_mul_left _ hXPos
    have hLower := mul_le_mul_of_nonneg_right hCap (sq_nonneg L)
    have hUpper := mul_le_mul_of_nonneg_right hCount (by positivity : 0 ≤ 6 + Q)
    change ((ChenPrimesLE (2 * X)).card : ℝ) * L ^ 2 * (6 + Q) ≤
      K * (X : ℝ) * V * (6 + Q) at hUpper
    nlinarith only [hLower, hUpper]
  have hSmall : L ≤ 240 * K * (6 + Q) := by
    apply le_of_mul_le_mul_left _ hLPos
    have h := hQuant.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hVL (by positivity : 0 ≤ 240 * K)) (by positivity : 0 ≤ 6 + Q))
    nlinarith only [h]
  have hQ₆ : 6 ≤ Q := by
    have hMul : K * 12 ≤ K * (6 + Q) := by nlinarith only [hSmall, hLarge']
    linarith only [le_of_mul_le_mul_left hMul hK]
  calc
    _ ≤ 240 * K * V * (6 + Q) := hQuant
    _ ≤ 240 * K * V * (2 * Q) :=
      mul_le_mul_of_nonneg_left (by linarith only [hQ₆]) (by positivity)
    _ = _ := by dsimp only [V, Q, L]; ring

end Chen39Third
