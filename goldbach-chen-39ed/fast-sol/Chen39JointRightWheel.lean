import Chen39SixDivisorStock
import Chen39FiveAdjustedWeight
import Chen39FourRowCover
import Chen39FareyTrueTransfer

namespace Chen39JointRightWheel

open Finset Filter ArithmeticFunction Sol39Chen
open Chen39SixDivisorStock Chen39CaiSlidingBudget Chen39P10ShapeTrims Chen39P11QuotientOmega
open Chen39OddBuchstabCuts Chen39TrueChenShiftTransfer Chen39TrueRightRoughTransfer
open Chen39OneDimensionalTransfer Chen39CofactorChenCore Chen39FareyExceptional
open Chen39FareyDetector Chen39FareyPhysical Chen39FareyTail Chen39FourRowCover
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39WideWheel
open scoped Classical Topology
noncomputable section

open private capped_of_narrow right_data from Chen39AsymptoticSieveSign
open private second_nonneg from Chen39FiveAdjustedWeight
open private lambdaTwo_upper log_mono_nat from Chen39SymmetricSquareSieve
open private test test_iff periodic from Chen39FourRowCover

def wheels : Finset ℕ := {11, 311, 347, 647}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem wheel_table : ∀ t : Fin 1050, t.val % 6 = 4 →
    test t 11 ∨ test t 311 ∨ test t 347 ∨ test t 647 := by decide

theorem wheel_cover : Covers wheels := by
  intro n hn
  let t : Fin 1050 := ⟨n % 1050, Nat.mod_lt n (by decide)⟩
  have h6 : t.val % 6 = 4 := by dsimp only [t]; omega
  have lift {r : ℕ} (h : test t r) : compatibleRow n r :=
    (periodic h.1).mp ((test_iff t r).mpr h)
  rcases wheel_table t h6 with h | h | h | h
  · exact ⟨11, by decide, lift h⟩
  · exact ⟨311, by decide, lift h⟩
  · exact ⟨347, by decide, lift h⟩
  · exact ⟨647, by decide, lift h⟩

/-- The two difficult target classes can only select a wheel with a factor
five in the second right shift. -/
theorem hard_of_compatible {n r : ℕ} (hr : r ∈ wheels)
    (hn : n % 5 = 1 ∨ n % 5 = 4) (hc : compatibleRow n r) : r = 347 ∨ r = 647 := by
  have h5 : 5 ∈ (7 : ℕ).primesLE := by decide
  have h₀ : leftSlot n r % 5 ≠ 0 := fun h => hc.2.2.1 5 h5 (Nat.dvd_of_mod_eq_zero h)
  have h₂ : (leftSlot n r + 2) % 5 ≠ 0 := fun h => hc.2.2.2 5 h5 (Nat.dvd_of_mod_eq_zero h)
  simp only [wheels, mem_insert, mem_singleton] at hr
  unfold leftSlot at h₀ h₂
  rcases hr with rfl | rfl | rfl | rfl <;> omega

theorem wheel_five {r q : ℕ} (hr : r ∈ wheels) (hq : q % 1050 = r) :
    5 ∣ q + 8 ↔ r = 347 ∨ r = 647 := by
  simp only [wheels, mem_insert, mem_singleton] at hr
  rw [Nat.dvd_iff_mod_eq_zero]
  rcases hr with rfl | rfl | rfl | rfl <;> omega

def stock (X Z r : ℕ) : Finset ℕ := postRights (r % 150) r X Z

/-- One prime weight at q+6 and a squarefree P2 weight at q+8.
The latter uses the prime normalized cofactor when five is forced. -/
def jointWeight (q : ℕ) : ℝ :=
  vonMangoldt (q + 6) * Chen39FiveAdjustedWeight.secondWeight (q + 8)

def normalized (X q : ℕ) : ℝ := jointWeight q / (2 * Real.log (X : ℝ) ^ 3)

def data (X Z r : ℕ) (q : Fin (targetLength X)) : ℂ :=
  if (q : ℕ) ∈ stock X Z r then (normalized X q : ℂ) else 0

private theorem stock_narrow {X Z r q : ℕ} (hq : q ∈ stock X Z r) :
    q ∈ narrowRights (r % 150) r X Z := (mem_filter.mp hq).1

theorem stock_class {X Z r q : ℕ} (hq : q ∈ stock X Z r) : q % 1050 = r := by
  have hF := (mem_filter.mp (stock_narrow hq)).1
  have hT := (mem_filter.mp hF).1
  have hW := (mem_filter.mp hT).1
  exact (mem_filter.mp hW).2

theorem stock_disjoint {X Z r s : ℕ} (h : r ≠ s) : Disjoint (stock X Z r) (stock X Z s) :=
  disjoint_left.mpr fun _ hr hs => h ((stock_class hr).symm.trans (stock_class hs))

theorem joint_nonneg (q : ℕ) : 0 ≤ jointWeight q :=
  mul_nonneg vonMangoldt_nonneg (second_nonneg _)

theorem joint_upper {X q : ℕ} (h : q + 8 ≤ X) :
    jointWeight q ≤ 2 * Real.log (X : ℝ) ^ 3 := by
  let L := Real.log (X : ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have h6 := (vonMangoldt_le_log (n := q + 6)).trans (log_mono_nat (show q + 6 ≤ X by omega))
  have h8 : Chen39FiveAdjustedWeight.secondWeight (q + 8) ≤ 2 * L ^ 2 := by
    unfold Chen39FiveAdjustedWeight.secondWeight
    split_ifs
    · have hq := log_mono_nat h
      have hDiv := log_mono_nat ((Nat.div_le_self (q + 8) 5).trans h)
      have hm := mul_le_mul hq (vonMangoldt_le_log.trans hDiv) vonMangoldt_nonneg hL
      linarith only [hm, sq_nonneg L, sq L]
    · exact lambdaTwo_upper h
  exact (mul_le_mul h6 h8 (second_nonneg _) hL).trans_eq (by dsimp [L]; ring)

theorem normalized_bounds {X q : ℕ} (hX : 1 < X) (h : q + 8 ≤ X) :
    0 ≤ normalized X q ∧ normalized X q ≤ 1 := by
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  have hh : 0 < 2 * Real.log (X : ℝ) ^ 3 := mul_pos (by norm_num) (pow_pos hLog 3)
  exact ⟨div_nonneg (joint_nonneg _) hh.le, (div_le_one hh).mpr (joint_upper h)⟩

theorem data_bounded {X : ℕ} (hX : 120 ≤ X) (Z r : ℕ) (q : Fin (targetLength X)) :
    ‖data X Z r q‖ ≤ 1 := by
  by_cases hq : (q : ℕ) ∈ stock X Z r
  · have hU := (mem_Ioc.mp (right_data (stock_narrow hq)).1).2
    obtain ⟨h0,h1⟩ := normalized_bounds (by omega : 1 < X) (show (q : ℕ) + 8 ≤ X by omega)
    simpa [data, hq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] using h1
  · simp [data, hq]

private theorem stock_squarefree {X Z r q : ℕ} (hq : q ∈ stock X Z r) :
    Squarefree (q + 6) ∧ Squarefree (q + 8) := by
  have hN := stock_narrow hq
  have hSq₆ := (right_data hN).2.1
  have hSq := (mem_filter.mp (capped_of_narrow hN)).2.2.2.2
  have hSq₈ : Squarefree (q + 8) := hSq.squarefree_of_dvd (by
    refine ⟨q * (q + 2) * (q + 6), ?_⟩
    unfold Chen39OneSidedSquarefree.rightProduct
    ring)
  exact ⟨hSq₆,hSq₈⟩

private theorem joint_pos_of_normalized {X q : ℕ} (hX : 1 < X) (hPos : 0 < normalized X q) :
    0 < jointWeight q := by
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast hX)
  exact (div_pos_iff_of_pos_right (show 0 < 2 * Real.log (X : ℝ) ^ 3 by positivity)).mp hPos

theorem true_of_normalized_pos {X Z r q : ℕ} (hX : 1 < X) (hq : q ∈ stock X Z r)
    (hPos : 0 < normalized X q) : q ∈ trueRights X Z := by
  have hW' : 0 < Chen39FiveAdjustedWeight.weight q := by
    unfold Chen39FiveAdjustedWeight.weight
    rw [mul_assoc]
    exact mul_pos (Real.log_pos (by exact_mod_cast (show 1 < q + 6 by omega)))
      (joint_pos_of_normalized hX hPos)
  obtain ⟨hSq₆,hSq₈⟩ := stock_squarefree hq
  obtain ⟨h6,h8⟩ := Chen39FiveAdjustedWeight.support_shifts hSq₆ hSq₈ hW'
  have hN := stock_narrow hq
  have hShift := narrower_subset_shift _ _ _ _ hN
  have hChen := (mem_filter.mp hShift).2.2.2.1
  exact mem_filter.mpr ⟨(mem_filter.mp hShift).1, ⟨hChen, h6, h8⟩,
    right_clean_of_shift_right le_rfl hShift⟩

theorem hard_affine_primes {X Z n r q : ℕ} (hX : 1 < X)
    (hn : n % 5 = 1 ∨ n % 5 = 4) (hr : r ∈ wheels) (hc : compatibleRow n r)
    (hq : q ∈ stock X Z r) (hPos : 0 < normalized X q) :
    let u := (q + 8) / 5
    u.Prime ∧ (5 * u - 8).Prime ∧ (5 * u - 2).Prime := by
  let u := (q + 8) / 5
  have h5 := (wheel_five hr (stock_class hq)).mpr (hard_of_compatible hr hn hc)
  have hNum := Nat.mul_div_cancel' h5
  have hW := joint_pos_of_normalized hX hPos
  have hRight := pos_of_mul_pos_right hW vonMangoldt_nonneg
  have hLog : 0 ≤ Real.log ((q + 8 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  rw [Chen39FiveAdjustedWeight.secondWeight, ite_eq_left h5] at hRight
  have hU : u.Prime := Nat.squarefree_and_prime_pow_iff_prime.mp
    ⟨(stock_squarefree hq).2.squarefree_of_dvd (Nat.div_dvd_of_dvd h5),
      vonMangoldt_pos_iff.mp (pos_of_mul_pos_right hRight hLog)⟩
  have hR := (mem_filter.mp (true_of_normalized_pos hX hq hPos)).2.1
  have he₀ : 5 * u - 8 = q := by dsimp only [u]; omega
  have he₆ : 5 * u - 2 = q + 6 := by dsimp only [u]; omega
  have hQ : (5 * u - 8).Prime := he₀.symm ▸ hR.1.1
  have hT : (5 * u - 2).Prime := he₆.symm ▸ hR.2.1
  exact ⟨hU,hQ,hT⟩

private theorem row_geometry {X Z n r q : ℕ} (hX : 120 ≤ X)
    (hn : n ∈ ChenPowerRows.window X) (hq : q ∈ stock X Z r) :
    q ≤ n ∧ n - q ∈ Ioc (Chen39CofactorChenCore.scale X)
      (2 * Chen39CofactorChenCore.scale X) ∧ q < targetLength X := by
  obtain ⟨hL,hU⟩ := mem_Ioc.mp (right_data (stock_narrow hq)).1
  obtain ⟨hN₁,hN₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
  rw [mem_Ioc]
  unfold Chen39CofactorChenCore.scale targetLength
  omega

theorem physical_row_sum {X Z n r : ℕ} (hX : 120 ≤ X) (hn : n ∈ ChenPowerRows.window X)
    (D : ℕ) (w : ℕ → ℝ) :
    (sieveSum D (fun d => (w d : ℂ)) (data X Z r) n).re =
      ∑ q ∈ stock X Z r, normalized X q * leftValue D w (n - q) := by
  let S := stock X Z r
  have hS : ((range (targetLength X)).filter (· ∈ S)) = S := by
    ext q
    exact mem_filter.trans (and_iff_right_of_imp (fun h => mem_range.mpr (row_geometry hX hn h).2.2))
  have hSum : sieveSum D (fun d => (w d : ℂ)) (data X Z r) n =
      ∑ q : Fin (targetLength X), if (q : ℕ) ∈ S then
        ((normalized X q * leftValue D w (n - q) : ℝ) : ℂ) else 0 := by
    unfold sieveSum
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    by_cases hq : (q : ℕ) ∈ S
    · simp only [ite_eq_left hq, data, show (q : ℕ) ∈ stock X Z r from hq, ite_true]
      unfold leftValue
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      rw [← mul_sum, ← mul_sum, physical_indicator (mem_Icc.mp hd).1 (row_geometry hX hn hq).1]
      split <;> simp [mul_comm]
    · have hnq : (q : ℕ) ∉ stock X Z r := hq
      simp [data, hnq, hq]
  rw [hSum, Fin.sum_univ_eq_sum_range (fun q : ℕ => if q ∈ S then
    ((normalized X q * leftValue D w (n - q) : ℝ) : ℂ) else 0), ← sum_filter, hS]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- The weighted real part bounds the number of genuine right witnesses on a
left rough pair in the physical window. All conditions use the same q. -/
theorem lower_count {X Z D n r : ℕ} (hX : 120 ≤ X) (hn : n ∈ ChenPowerRows.window X)
    (w : ℕ → ℝ) (hw : LowerWeights D Z w) :
    (sieveSum D (fun d => (w d : ℂ)) (data X Z r) n).re ≤
      ((roughFiber X n Z (trueRights X Z)).card : ℝ) := by
  rw [physical_row_sum hX hn]
  let S := stock X Z r
  let good := S.filter (fun q => 0 < normalized X q ∧ Clean Z (n - q) ∧ Clean Z (n - q + 2))
  have hg : good ⊆ roughFiber X n Z (trueRights X Z) := by
    intro q hq
    obtain ⟨hs,hPos,hc⟩ := mem_filter.mp hq
    have h := row_geometry hX hn hs
    exact mem_filter.mpr ⟨true_of_normalized_pos (by omega) hs hPos,h.1,h.2.1,hc⟩
  calc _ ≤ ∑ q ∈ S, if 0 < normalized X q ∧ Clean Z (n - q) ∧ Clean Z (n - q + 2)
          then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro q hq
        have hU := (mem_Ioc.mp (right_data (stock_narrow hq)).1).2
        obtain ⟨h0,h1⟩ := normalized_bounds (by omega : 1 < X) (show q + 8 ≤ X by omega)
        by_cases hPos : 0 < normalized X q
        · by_cases hc : Clean Z (n - q) ∧ Clean Z (n - q + 2)
          · simp only [hPos, true_and, hc, ite_true]
            have hM := mul_le_mul_of_nonneg_left (hw (n - q)) h0
            simpa [hc] using hM.trans (by simpa [hc] using h1)
          · simpa [hPos, hc] using mul_le_mul_of_nonneg_left (hw (n - q)) h0
        · simp [le_antisymm (le_of_not_gt hPos) h0]
    _ = (good.card : ℝ) := by simp [good]
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hg)

#print axioms wheel_cover
#print axioms hard_of_compatible
#print axioms hard_affine_primes
#print axioms stock_disjoint
#print axioms data_bounded
#print axioms true_of_normalized_pos
#print axioms lower_count

end
end Chen39JointRightWheel
