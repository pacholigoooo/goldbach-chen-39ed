import Chen39ThirdNecessary

namespace Chen39WeightedLift

open Finset Filter Chen39Third Sol39ChenObstruction
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open scoped Classical Topology

open private Sol39ChenObstruction.prime_of_five_mul_P2 from RightWindowHits
open private Chen39Third.good_count_of_frozen from Chen39ThirdCapacity
open private Chen39Third.scale_square from Chen39ThirdNecessary

noncomputable def lifted17 (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun q => ∃ a : ℕ, q = 30 * a + 17 ∧ FirstTriple a

noncomputable def lifted23 (N : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun q => ∃ a : ℕ, q = 30 * a + 23 ∧ SecondTriple a

theorem lifted_classes_partition (N : ℕ) :
    (LiftedUpTo N).card = (lifted17 N).card + (lifted23 N).card := by
  have hUnion : lifted17 N ∪ lifted23 N = LiftedUpTo N := by
    ext q
    simp only [lifted17, lifted23, LiftedUpTo, LiftedTriple, mem_union, mem_filter]
    constructor
    · rintro (⟨hm, h17⟩ | ⟨hm, h23⟩)
      · exact ⟨hm, Or.inl h17⟩
      · exact ⟨hm, Or.inr h23⟩
    · rintro ⟨hm, h17 | h23⟩
      · exact Or.inl ⟨hm, h17⟩
      · exact Or.inr ⟨hm, h23⟩
  have hDisjoint : Disjoint (lifted17 N) (lifted23 N) := by
    apply Finset.disjoint_left.mpr
    intro q h₁ h₂
    obtain ⟨_, a, ha, _⟩ := mem_filter.mp h₁
    obtain ⟨_, b, hb, _⟩ := mem_filter.mp h₂
    omega
  rw [← hUnion, card_union_of_disjoint hDisjoint]

def fiveCofactorPrimes (N : ℕ) : Finset ℕ :=
  N.primesLE.filter fun p => 5 ∣ p + 2 ∧ ((p + 2) / 5).Prime

/-- On the second lifted branch, the left endpoint also has one factor 5
in its Chen shift. The cutoff excludes the small endpoint with quotient 1. -/
theorem left_cofactor_of_lifted23 {n p q a : ℕ} (hN : n % 30 = 16)
    (hs : p + q = n) (hq : q = 30 * a + 23) (_hp : 5 < p) (hChen : P2 (p + 2)) :
    5 ∣ p + 2 ∧ ((p + 2) / 5).Prime := by
  have hDiv : 5 ∣ p + 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have hFact : 5 * ((p + 2) / 5) = p + 2 := Nat.mul_div_cancel' hDiv
  have hQuot : 1 < (p + 2) / 5 := by omega
  exact ⟨hDiv, Sol39ChenObstruction.prime_of_five_mul_P2 hQuot (by rwa [hFact])⟩

/-- Separating the two right endpoint classes preserves their different
left endpoint capacities. Each representation with a summand at most five
is charged to the separate finite allowance. -/
theorem good_card_le_weighted_capacity (X : ℕ) :
    (Good X).card ≤
      (ChenPrimesLE (2 * X)).card * (6 + (lifted17 (2 * X)).card) +
      (fiveCofactorPrimes (2 * X)).card * (lifted23 (2 * X)).card := by
  let P := ChenPrimesLE (2 * X)
  let A := range 6 ∪ lifted17 (2 * X)
  let P₅ := fiveCofactorPrimes (2 * X)
  let B := lifted23 (2 * X)
  let f : ℕ × ℕ → ℕ := fun u => u.1 + u.2
  have hSub : Good X ⊆ ((P ×ˢ A).image f) ∪ ((P₅ ×ˢ B).image f) := by
    intro n hn
    obtain ⟨hCandidate, hRep⟩ := mem_filter.mp hn
    obtain ⟨hInterval, hMod⟩ := mem_filter.mp hCandidate
    have hnMax := (mem_Icc.mp hInterval).2
    obtain ⟨p, hpRange, hChen, hRight⟩ := hRep
    let q := n - p
    have hpLe : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hpRange)
    have hSum : p + q = n := Nat.add_sub_of_le hpLe
    have hpP : p ∈ P := mem_chenPrimesLE.mpr ⟨hpLe.trans hnMax, hChen⟩
    have hqP : q ∈ P := mem_chenPrimesLE.mpr ⟨by omega, hRight.1⟩
    by_cases hpBig : 5 < p
    · by_cases hqBig : 5 < q
      · rcases lifted_of_representation hMod hChen.1 hpBig hqBig hRight hSum with
          ⟨a, hq, h17⟩ | ⟨a, hq, h23⟩
        · have hqA : q ∈ A := mem_union_right _ <|
            mem_filter.mpr ⟨mem_range.mpr (by omega), a, hq, h17⟩
          exact mem_union_left _ (mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hpP, hqA⟩, hSum⟩)
        · have hp₅ : p ∈ P₅ := mem_filter.mpr
            ⟨Nat.mem_primesLE.mpr ⟨hpLe.trans hnMax, hChen.1⟩,
              left_cofactor_of_lifted23 hMod hSum hq hpBig hChen.2⟩
          have hqB : q ∈ B := mem_filter.mpr ⟨mem_range.mpr (by omega), a, hq, h23⟩
          exact mem_union_right _ (mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hp₅, hqB⟩, hSum⟩)
      · have hqA : q ∈ A := mem_union_left _ (mem_range.mpr (by omega))
        exact mem_union_left _ (mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hpP, hqA⟩, hSum⟩)
    · have hpA : p ∈ A := mem_union_left _ (mem_range.mpr (by omega))
      exact mem_union_left _ (mem_image.mpr
        ⟨(q, p), mem_product.mpr ⟨hqP, hpA⟩, by dsimp [f]; omega⟩)
  have hA : A.card ≤ 6 + (lifted17 (2 * X)).card := by
    simpa only [A, card_range] using card_union_le (range 6) (lifted17 (2 * X))
  calc
    _ ≤ (((P ×ˢ A).image f) ∪ ((P₅ ×ˢ B).image f)).card := card_le_card hSub
    _ ≤ ((P ×ˢ A).image f).card + ((P₅ ×ˢ B).image f).card := card_union_le _ _
    _ ≤ (P ×ˢ A).card + (P₅ ×ˢ B).card := Nat.add_le_add card_image_le card_image_le
    _ = P.card * A.card + P₅.card * B.card := by rw [card_product, card_product]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hA) _

private theorem five_cofactor_card_le_tail (N L : ℕ) :
    (fiveCofactorPrimes N).card ≤ L + (CofactorTail 5 L ((N + 2) / 5)).card := by
  let f : ℕ → ℕ := fun p => (p + 2) / 5
  let A := Icc 1 L
  let B := CofactorTail 5 L ((N + 2) / 5)
  have hFact (p : ℕ) (hp : p ∈ fiveCofactorPrimes N) : 5 * f p = p + 2 :=
    Nat.mul_div_cancel' (mem_filter.mp hp).2.1
  have hInj : (fiveCofactorPrimes N).card ≤ (A ∪ B).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      obtain ⟨hpM, _, hQuot⟩ := mem_filter.mp hp
      obtain ⟨hpN, hpP⟩ := Nat.mem_primesLE.mp hpM
      by_cases hLow : f p ≤ L
      · exact mem_union_left _ (mem_Icc.mpr ⟨hQuot.one_le, hLow⟩)
      · have h : f p ≤ (N + 2) / 5 := by have := hFact p hp; omega
        have he : 5 * f p - 2 = p := by have := hFact p hp; omega
        exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, h⟩,
          hQuot, he.symm ▸ hpP⟩)
    · intro p hp q hq he
      have hP := hFact p hp
      have hQ := hFact q hq
      omega
  calc
    _ ≤ A.card + B.card := hInj.trans (card_union_le _ _)
    _ = _ := by simp [A, B, Nat.card_Icc]

/-- Only a single cofactor sieve is necessary for the forced factor 5. -/
theorem five_cofactor_capacity :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((fiveCofactorPrimes (2 * X)).card : ℝ) * Real.log (X : ℝ) ^ 2 ≤ C * (X : ℝ) := by
  obtain ⟨C, hC, hSieve⟩ := Conjectures.TwinPrimes.CofactorTwoLinearSieve
  refine ⟨54 + 2 * C * 4096, by positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [CentralSelberg.scales2, eventually_ge_atTop (3 : ℕ),
    hLog.eventually_ge_atTop (max 1 (32 * Real.log 4 + 1))]
    with X hScales hX hBig
  change max 1 (32 * Real.log 4 + 1) ≤ Real.log (X : ℝ) at hBig
  obtain ⟨L, hL₂, _, hSc, hErr⟩ := hScales
  let U := Real.log (X : ℝ)
  let W := Real.log (L : ℝ)
  let Z := (2 * X + 2) / 5
  have hU : 1 ≤ U := (le_max_left _ _).trans hBig
  have hL : 3 ≤ L := by
    by_contra! h
    have hL₄ : (L : ℝ) + 1 ≤ 4 := by exact_mod_cast (show L + 1 ≤ 4 by omega)
    have hUpper := Real.log_le_log (by positivity : 0 < (L : ℝ) + 1) hL₄
    have hLower := (le_max_right 1 (32 * Real.log 4 + 1)).trans hBig
    linarith only [hSc, hUpper, hLower]
  have hW : 0 < W := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hW₂ : 0 < W ^ 2 := sq_pos_of_pos hW
  have hLSq : (L : ℝ) + 1 ≤ (L : ℝ) ^ 2 := by
    have hℓ : (2 : ℝ) ≤ L := by exact_mod_cast hL₂
    have hProd : 0 ≤ ((L : ℝ) - 2) * (L : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hℓ) (Nat.cast_nonneg L)
    nlinarith only [hℓ, hProd]
  have hLogSq := Real.log_le_log (by positivity : 0 < (L : ℝ) + 1) hLSq
  rw [Real.log_pow] at hLogSq
  norm_num at hLogSq
  have hRatio : U ^ 2 / W ^ 2 ≤ 4096 := by
    have hUle : U ≤ 64 * W := by dsimp [U, W]; linarith only [hSc, hLogSq]
    apply (div_le_iff₀ hW₂).mpr
    exact (pow_le_pow_left₀ (by linarith only [hU] : 0 ≤ U) hUle 2).trans_eq (by ring)
  have hPoint (Y : ℕ) (hY : L ≤ Y) :
      ((CofactorTail 5 Y (2 * Y)).card : ℝ) ≤ (C / W ^ 2) * (Y : ℝ) := by
    have hWle := Real.log_le_log (by positivity : 0 < (L : ℝ))
      (by exact_mod_cast hY : (L : ℝ) ≤ Y)
    have hPow := pow_le_pow_left₀ hW.le hWle 2
    calc
      _ ≤ C * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 :=
        hSieve Y 5 (hL.trans hY) (by decide) (by decide)
      _ ≤ C * (Y : ℝ) / W ^ 2 := div_le_div_of_nonneg_left (by positivity) hW₂ hPow
      _ = _ := by ring
  have hTail := cumulative_tail_of_dyadic (fun s => s.Prime ∧ (5 * s - 2).Prime)
    (show 1 ≤ L by omega) (div_nonneg hC.le hW₂.le) hPoint Z
  have hZ : (Z : ℝ) ≤ X := by
    have hZN : Z ≤ X := by dsimp [Z]; omega
    exact_mod_cast hZN
  have hCharge : (2 * (C / W ^ 2) * (Z : ℝ)) * U ^ 2 ≤ (2 * C * 4096) * (X : ℝ) := by
    calc
      _ = (2 * C * (Z : ℝ)) * (U ^ 2 / W ^ 2) := by ring
      _ ≤ (2 * C * (X : ℝ)) * 4096 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hZ (by positivity))
          hRatio (div_nonneg (sq_nonneg _) hW₂.le) (by positivity)
      _ = _ := by ring
  have hSmall : (L : ℝ) * U ^ 2 ≤ 54 * (X : ℝ) := by
    have hBound : (L : ℝ) ≤ 1 + (L : ℝ) + (L : ℝ) ^ 2 := by linarith [sq_nonneg (L : ℝ)]
    exact (mul_le_mul_of_nonneg_right hBound (sq_nonneg U)).trans (Chen39Third.scale_square hL₂ hErr)
  have hCard : ((fiveCofactorPrimes (2 * X)).card : ℝ) ≤
      (L : ℝ) + ((CofactorTail 5 L Z).card : ℝ) := by
    dsimp [Z]
    exact_mod_cast five_cofactor_card_le_tail (2 * X) L
  have hCard' := hCard.trans (add_le_add le_rfl hTail)
  have hScaled := mul_le_mul_of_nonneg_right hCard' (sq_nonneg U)
  linarith only [hScaled, hSmall, hCharge]

/-- The frozen assertion imposes a weighted lower bound on the two disjoint
lifted endpoint families. Only the 17 mod 30 family incurs the log-log loss. -/
theorem frozen_lifted_weighted (hFrozen : FrozenClaim) :
    ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      Real.log (X : ℝ) ^ 2 ≤ K *
        ((1 + Real.log (Real.log (X : ℝ))) * ((lifted17 (2 * X)).card : ℝ) +
          ((lifted23 (2 * X)).card : ℝ)) := by
  obtain ⟨C₁, hC₁, hChen⟩ := chen_capacity_estimate
  obtain ⟨C₂, hC₂, hFive⟩ := five_cofactor_capacity
  let C := max C₁ C₂
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine ⟨480 * C, by positivity, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Chen39Third.good_count_of_frozen hFrozen, hChen, hFive,
    eventually_ge_atTop (3 : ℕ), hLog.eventually_ge_atTop (max 1 (2880 * C))]
    with X hGood hChenX hFiveX hX hLarge
  let U := Real.log (X : ℝ)
  let V := 1 + Real.log U
  let A : ℝ := (lifted17 (2 * X)).card
  let B : ℝ := (lifted23 (2 * X)).card
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU : 1 ≤ U := (le_max_left _ _).trans hLarge
  have hUPos : 0 < U := zero_lt_one.trans_le hU
  have hV : 0 ≤ V := by dsimp [V]; linarith only [Real.log_nonneg hU]
  have hVU : V ≤ U := by dsimp [V]; linarith only [Real.log_le_sub_one_of_pos hUPos]
  have hCap : (X : ℝ) / 240 ≤ ((ChenPrimesLE (2 * X)).card : ℝ) * (6 + A) +
      ((fiveCofactorPrimes (2 * X)).card : ℝ) * B := hGood.trans (by
        dsimp [A, B]
        exact_mod_cast good_card_le_weighted_capacity X)
  have h₁ : ((ChenPrimesLE (2 * X)).card : ℝ) * U ^ 2 ≤ C * (X : ℝ) * V :=
    hChenX.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le) hV)
  have h₂ : ((fiveCofactorPrimes (2 * X)).card : ℝ) * U ^ 2 ≤ C * (X : ℝ) :=
    hFiveX.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le)
  have hCombined : (X : ℝ) / 240 * U ^ 2 ≤ C * (X : ℝ) * V * (6 + A) + C * (X : ℝ) * B := by
    have hLo := mul_le_mul_of_nonneg_right hCap (sq_nonneg U)
    have hUp₁ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 6 + A)
    have hUp₂ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ B)
    linarith only [hLo, hUp₁, hUp₂]
  have hScaled : U ^ 2 ≤ 240 * C * (V * (6 + A) + B) := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [hCombined]
  have hUC : 2880 * C ≤ U := (le_max_right _ _).trans hLarge
  have hFinite : 1440 * C * V ≤ U ^ 2 / 2 := by
    calc
      _ ≤ 1440 * C * U := mul_le_mul_of_nonneg_left hVU (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hUC hUPos.le]
  change U ^ 2 ≤ 480 * C * (V * A + B)
  linarith only [hScaled, hFinite]

end Chen39WeightedLift
