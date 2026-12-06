import Chen39ThirdCapacity
import Conjectures.TwinPrimes.CofactorTwoLinearSieve

namespace Chen39Third

open Finset Sol39ChenObstruction
open scoped Classical

def TwinPrimesLE (N : ℕ) : Finset ℕ :=
  (Nat.primesLE N).filter (fun p => (p + 2).Prime)

def SmallerFactorPrimes (N : ℕ) : Finset ℕ :=
  (Nat.primesLE (Nat.sqrt (N + 2))).filter (fun r => 2 < r)

def CofactorTail (r L Z : ℕ) : Finset ℕ :=
  (Ioc L Z).filter (fun s => s.Prime ∧ (r * s - 2).Prime)

private theorem sorted_prime_factors_of_composite_P2 {n : ℕ} (hn : 1 < n)
    (hn₂ : P2 n) (hnP : ¬ n.Prime) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ r * s = n := by
  have hProd := Nat.prod_primeFactorsList (n := n) (by omega)
  cases hList : n.primeFactorsList with
  | nil =>
    simp [hList] at hProd
    omega
  | cons r rs =>
    have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hList])
    cases rs with
    | nil =>
      have hEq : r = n := by simpa [hList] using hProd
      exact (hnP (hEq ▸ hr)).elim
    | cons s ss =>
      have hs : s.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hList])
      have hLen : ss.length = 0 := by
        change n.primeFactorsList.length ≤ 2 at hn₂
        rw [hList] at hn₂
        simp only [List.length_cons] at hn₂
        omega
      have hNil : ss = [] := List.length_eq_zero_iff.mp hLen
      have hEq : r * s = n := by simpa [hList, hNil] using hProd
      rcases le_total r s with h | h
      · exact ⟨r, s, hr, hs, h, hEq⟩
      · exact ⟨s, r, hs, hr, h, by rwa [mul_comm]⟩

/-- Split off the twin-prime part and small products. The remaining cofactors
are controlled with the smaller odd prime factor as the sieve parameter. -/
theorem chen_card_le_twin_and_cofactor_tails (N L : ℕ) :
    (ChenPrimesLE N).card ≤ 1 + (TwinPrimesLE N).card + L ^ 2 +
      ∑ r ∈ SmallerFactorPrimes N, (CofactorTail r L ((N + 2) / r)).card := by
  let f : ℕ × ℕ → ℕ := fun z => z.1 * z.2 - 2
  let twin := insert 2 (TwinPrimesLE N)
  let box := ((Icc 1 L) ×ˢ (Icc 1 L)).image f
  let large (r : ℕ) := (CofactorTail r L ((N + 2) / r)).image (fun s => r * s - 2)
  let U := (SmallerFactorPrimes N).biUnion large
  have hSub : ChenPrimesLE N ⊆ (twin ∪ box) ∪ U := by
    intro p hp
    obtain ⟨hpN, hp, hp₂⟩ := mem_chenPrimesLE.mp hp
    by_cases hpTwo : p = 2
    · subst p
      exact mem_union_left _ (mem_union_left _ (mem_insert_self _ _))
    by_cases hpTwin : (p + 2).Prime
    · exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem
        (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN, hp⟩, hpTwin⟩)))
    obtain ⟨r, s, hr, hs, hRS, hProd⟩ :=
      sorted_prime_factors_of_composite_P2 (n := p + 2) (by omega) hp₂ hpTwin
    have hEq : r * s - 2 = p := by omega
    by_cases hsL : s ≤ L
    · have hrI : r ∈ Icc 1 L := mem_Icc.mpr ⟨hr.one_le, hRS.trans hsL⟩
      have hsI : s ∈ Icc 1 L := mem_Icc.mpr ⟨hs.one_le, hsL⟩
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(r, s), mem_product.mpr ⟨hrI, hsI⟩, hEq⟩))
    · have hrTwo : 2 < r := by
        have hpOdd := hp.odd_of_ne_two hpTwo
        obtain ⟨a, ha⟩ := hpOdd
        have hr₂ := hr.two_le
        by_contra! h
        have he : r = 2 := by omega
        rw [he] at hProd
        omega
      have hrRoot : r ≤ Nat.sqrt (N + 2) := Nat.le_sqrt.mpr
        ((Nat.mul_le_mul_left r hRS).trans (hProd.le.trans (Nat.add_le_add_right hpN 2)))
      have hrMem : r ∈ SmallerFactorPrimes N :=
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hrRoot, hr⟩, hrTwo⟩
      have hS : s ≤ (N + 2) / r := (Nat.le_div_iff_mul_le hr.pos).mpr (by
        rw [Nat.mul_comm, hProd]
        exact Nat.add_le_add_right hpN 2)
      have hsMem : s ∈ CofactorTail r L ((N + 2) / r) :=
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hS⟩, hs, hEq.symm ▸ hp⟩
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨r, hrMem, mem_image.mpr ⟨s, hsMem, hEq⟩⟩)
  have hTwin : twin.card ≤ 1 + (TwinPrimesLE N).card := by
    simpa only [twin, Nat.add_comm] using card_insert_le 2 (TwinPrimesLE N)
  have hBox : box.card ≤ L ^ 2 := by
    calc
      _ ≤ ((Icc 1 L) ×ˢ (Icc 1 L)).card := card_image_le
      _ = _ := by rw [card_product, pow_two]; simp
  have hU : U.card ≤ ∑ r ∈ SmallerFactorPrimes N, (CofactorTail r L ((N + 2) / r)).card :=
    card_biUnion_le.trans (sum_le_sum (fun r _ => card_image_le))
  calc
    _ ≤ ((twin ∪ box) ∪ U).card := card_le_card hSub
    _ ≤ (twin ∪ box).card + U.card := card_union_le _ _
    _ ≤ twin.card + box.card + U.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hTwin hBox) hU

/-- Sum a uniform upper bound over dyadic intervals above a fixed cutoff. -/
theorem cumulative_tail_of_dyadic (P : ℕ → Prop) [DecidablePred P]
    {L : ℕ} (hL : 1 ≤ L) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ Y : ℕ, L ≤ Y → (((Ioc Y (2 * Y)).filter P).card : ℝ) ≤ A * (Y : ℝ)) :
    ∀ Z : ℕ, (((Ioc L Z).filter P).card : ℝ) ≤ 2 * A * (Z : ℝ) := by
  intro Z
  induction Z using Nat.strong_induction_on with
  | ind Z ih =>
    by_cases h₁ : Z ≤ L
    · have hEmpty : Ioc L Z = ∅ := by
        ext n
        simp only [mem_Ioc, notMem_empty, iff_false]
        omega
      simpa [hEmpty] using
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA)
          (Nat.cast_nonneg (α := ℝ) Z))
    by_cases h₂ : Z ≤ 2 * L
    · have hSub : (Ioc L Z).filter P ⊆ (Ioc L (2 * L)).filter P := by
        intro p hp
        obtain ⟨hp, hP⟩ := mem_filter.mp hp
        obtain ⟨hl, hu⟩ := mem_Ioc.mp hp
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, hu.trans h₂⟩, hP⟩
      have hCnt : (((Ioc L Z).filter P).card : ℝ) ≤ (((Ioc L (2 * L)).filter P).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hSub)
      have hLZ : (L : ℝ) ≤ Z := by exact_mod_cast (show L ≤ Z by omega)
      have hmul := mul_le_mul_of_nonneg_left hLZ hA
      have hn := mul_nonneg hA (Nat.cast_nonneg (α := ℝ) Z)
      exact hCnt.trans ((h L le_rfl).trans (by linarith only [hmul, hn]))
    let Y := (Z + 1) / 2
    have hLY : L ≤ Y := by dsimp [Y]; omega
    have hYZ : Y < Z := by dsimp [Y]; omega
    have hZ2Y : Z ≤ 2 * Y := by dsimp [Y]; omega
    have hStep : 3 * Y ≤ 2 * Z := by dsimp [Y]; omega
    have hSub : (Ioc L Z).filter P ⊆ (Ioc L Y).filter P ∪ (Ioc Y (2 * Y)).filter P := by
      intro n hn
      obtain ⟨hn, hP⟩ := mem_filter.mp hn
      obtain ⟨hnl, hnu⟩ := mem_Ioc.mp hn
      by_cases hnY : n ≤ Y
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnl, hnY⟩, hP⟩)
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_Ioc.mpr ⟨by omega, hnu.trans hZ2Y⟩, hP⟩)
    have hCard : (((Ioc L Z).filter P).card : ℝ) ≤
        (((Ioc L Y).filter P).card : ℝ) + (((Ioc Y (2 * Y)).filter P).card : ℝ) := by
      exact_mod_cast (card_le_card hSub).trans (card_union_le _ _)
    have hStepReal : 3 * (Y : ℝ) ≤ 2 * (Z : ℝ) := by exact_mod_cast hStep
    calc
      _ ≤ _ := hCard
      _ ≤ 2 * A * (Y : ℝ) + A * (Y : ℝ) := add_le_add (ih Y hYZ) (h Y hLY)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hStepReal hA]

/-- The composite part of the Chen-prime capacity follows from the accepted
odd-prime cofactor sieve, with a uniform constant for every cutoff. -/
theorem chen_card_le_cofactor_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ N L : ℕ, 3 ≤ L →
      ((ChenPrimesLE N).card : ℝ) ≤ 1 + ((TwinPrimesLE N).card : ℝ) + (L : ℝ) ^ 2 +
        (2 * C * ((N : ℝ) + 2) / (Real.log (L : ℝ)) ^ 2) *
          (∑ r ∈ SmallerFactorPrimes N, 1 / (r : ℝ)) := by
  obtain ⟨C, hC, hSieve⟩ := Conjectures.TwinPrimes.CofactorTwoLinearSieve
  refine ⟨C, hC, ?_⟩
  intro N L hL
  let A := C / (Real.log (L : ℝ)) ^ 2
  have hLogL : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hA : 0 ≤ A := div_nonneg hC.le (sq_nonneg _)
  have hPoint (r : ℕ) (hr : r ∈ SmallerFactorPrimes N) :
      ((CofactorTail r L ((N + 2) / r)).card : ℝ) ≤
        (2 * A * ((N : ℝ) + 2)) * (1 / (r : ℝ)) := by
    obtain ⟨hr, hr₂⟩ := mem_filter.mp hr
    have hrP := Nat.prime_of_mem_primesLE hr
    have hDyadic (Y : ℕ) (hYL : L ≤ Y) :
        ((CofactorTail r Y (2 * Y)).card : ℝ) ≤ A * (Y : ℝ) := by
      have hY : 3 ≤ Y := hL.trans hYL
      have hLog := Real.log_le_log (by exact_mod_cast (show 0 < L by omega))
        (by exact_mod_cast hYL : (L : ℝ) ≤ Y)
      have hPow := pow_le_pow_left₀ hLogL.le hLog 2
      calc
        _ ≤ C * (Y : ℝ) / (Real.log (Y : ℝ)) ^ 2 := hSieve Y r hY hrP hr₂
        _ ≤ C * (Y : ℝ) / (Real.log (L : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hLogL 2) hPow
        _ = _ := by dsimp [A]; ring
    have hTail := cumulative_tail_of_dyadic (fun s => s.Prime ∧ (r * s - 2).Prime)
      (show 1 ≤ L by omega) hA hDyadic ((N + 2) / r)
    have hrPos : 0 < (r : ℝ) := by exact_mod_cast hrP.pos
    have hQuot : (((N + 2) / r : ℕ) : ℝ) ≤ ((N : ℝ) + 2) / (r : ℝ) := by
      apply (le_div_iff₀ hrPos).mpr
      exact_mod_cast Nat.div_mul_le_self (N + 2) r
    calc
      _ ≤ 2 * A * (((N + 2) / r : ℕ) : ℝ) := hTail
      _ ≤ 2 * A * (((N : ℝ) + 2) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hQuot (by positivity)
      _ = _ := by ring
  have hCount := chen_card_le_twin_and_cofactor_tails N L
  have hReal : ((ChenPrimesLE N).card : ℝ) ≤
      1 + ((TwinPrimesLE N).card : ℝ) + (L : ℝ) ^ 2 +
        ∑ r ∈ SmallerFactorPrimes N, ((CofactorTail r L ((N + 2) / r)).card : ℝ) := by
    exact_mod_cast hCount
  have hSum := sum_le_sum hPoint
  rw [← mul_sum] at hSum
  refine hReal.trans (add_le_add le_rfl ?_)
  convert hSum using 1
  dsimp [A]
  ring

end Chen39Third
