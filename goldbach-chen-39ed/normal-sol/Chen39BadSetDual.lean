import Chen39AdjustedConvolution
import ChenNearRightRows

/-! The calibrated row margin can be tested only on actual failed targets.
The two existing Fourier errors are paid by the size of the test. The
remaining right discrepancy occurs with one sign and only on that row. -/

namespace Chen39BadSetDual

open Filter Finset Sol39Chen ChenSquareSample ChenSquareSample.ChenMinor Chen39SignedFourier
open Chen39CofactorModel Chen39SeparatedCofactor
open scoped Classical

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.fourier_mask
  ChenPrescribedProgressions.l2_conv_bound ChenPrescribedProgressions.range_pair_comm
  from Conjectures.Goldbach.ChenPrescribedProgressions
open private Chen39AdjustedConvolution.nonneg from Chen39AdjustedConvolution
open private Chen39FiveAdjustedWeight.weight_upper from Chen39FiveAdjustedWeight
open private ChenPowerRows.window_in_box ChenPowerRows.scale_tendsto from ChenPowerRows
open private ChenPrescribedProgressions.tendsto_triple_nat from Conjectures.Goldbach.ChenPrescribedProgressions
open private ChenRoughQuantitativeBox39.masked_rough_logarithmic_block from ChenRoughQuantitativeBox39

noncomputable section

def test (B : Finset ℕ) (l r : ℕ → ℝ) : ℝ :=
  ∑ n ∈ B, pairValue n l r

abbrev row (d a : ℕ) (f : ℕ → ℝ) := ChenPrescribedProgressions.mask d a f

def margin (N d : ℕ) (c J : ℝ) : ℝ :=
  c * blockLog N ^ 2 * (((3 * N : ℕ) : ℝ) / d) / (J * Chen39NextPositive.scaleLog N) ^ 4

def left (d a : ℕ) (m v : ℕ → ℝ) (p : ℕ) : ℝ := row d a m p - row d a v p

def right (X z d b : ℕ) (β : ℝ) : ℕ → ℝ :=
  row d b (Chen39AdjustedConvolution.right X z β)

def difference (X z d b : ℕ) (β α : ℝ) (ν : ℕ → ℝ) (q : ℕ) : ℝ :=
  right X z d b β q - α * row d b ν q

def rowNorm (N : ℕ) (f : ℕ → ℝ) : ℝ := Real.sqrt (∑ x ∈ Ioc N (2 * N), f x ^ 2)

private theorem row_nonnegative {d a : ℕ} {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) (p : ℕ) :
    0 ≤ row d a f p := by
  unfold row ChenPrescribedProgressions.mask
  split_ifs
  · exact hf _
  · exact le_rfl

private theorem row_outside {N d a : ℕ} {f : ℕ → ℝ}
    (hf : ∀ p, p ∉ Ioc N (2 * N) → f p = 0) (p : ℕ) (hp : p ∉ Ioc N (2 * N)) :
    row d a f p = 0 := by simp [row, ChenPrescribedProgressions.mask, hf p hp]

private theorem lower_mask {N d a p : ℕ} {β κ c J : ℝ} {ν m u v : ℕ → ℝ}
    (h : Calibrated N β κ c J ν m u v) :
    row d a m p + row d a u p - row d a v p ≤ row d a ν p := by
  unfold row ChenPrescribedProgressions.mask
  split_ifs
  · exact h.pointwise p
  · simp

theorem calibrated_reference {N d a b n : ℕ} {β κ c J : ℝ} {ν m u v : ℕ → ℝ}
    (h : Calibrated N β κ c J ν m u v)
    (hd : 1 ≤ d) (hD : (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ))
    (ha : a < d) (hb : b < d) (hc : Nat.Coprime (a * (a + 2) * b * (b + 2)) d)
    (hlo : 5 * (2 * N) ≤ 4 * n) (hhi : 4 * n ≤ 7 * (2 * N))
    (hSix : n % 6 = 4) (hs : n % d = (a + b) % d) :
    margin N d c J + pairValue n (row d b u) (row d a m) ≤
      pairValue n (left d a m v) (row d b ν) := by
  have hModel := h.rows d a b n hd hD ha hb hc hlo hhi hSix hs
  have hWeight : pairValue n (row d a m) (row d b m) +
      pairValue n (row d a m) (row d b u) - pairValue n (row d a m) (row d b v) ≤
      pairValue n (row d a m) (row d b ν) := by
    simp only [pairValue, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro p _
    rw [← mul_add, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (lower_mask h) (row_nonnegative (fun q => (h.nonneg q).2.1) _)
  rw [ChenPrescribedProgressions.range_pair_comm n (row d a m) (row d b u),
    ChenPrescribedProgressions.range_pair_comm n (row d a m) (row d b v)] at hWeight
  simp only [left, pairValue, sub_mul, sum_sub_distrib]
  change margin N d c J + pairValue n (row d b u) (row d a m) ≤
    pairValue n (row d a m) (row d b ν) - pairValue n (row d a v) (row d b ν)
  exact (by unfold margin; linarith only [hModel, hWeight])

theorem failed_corrected_row {X z d a b n : ℕ} {β κ c J : ℝ} {ν m u v : ℕ → ℝ}
    (h : Calibrated (box X) β κ c J ν m u v) (hf : ¬ HasRepresentation n) :
    pairValue n (left d a m v) (right X z d b β) +
      pairValue n (row d a u) (right X z d b β) ≤ 0 := by
  simp only [pairValue, ← sum_add_distrib]
  apply sum_nonpos
  intro p hp
  let q := n - p
  have hz : row d a ν p * right X z d b β q = 0 := by
    by_cases hν : ν p = 0
    · simp [row, ChenPrescribedProgressions.mask, hν]
    by_cases hright : rightSupport X z β q
    · have hw : Chen39FiveAdjustedWeight.weight q = 0 := by
        by_contra hw
        have hpw : 0 < Chen39FiveAdjustedWeight.weight q := by
          have hg := Chen39AdjustedConvolution.nonneg X z β q
          rw [Chen39AdjustedConvolution.right, ite_eq_left hright] at hg
          exact lt_of_le_of_ne hg (Ne.symm hw)
        have hsq := hright.2.2.2
        exact hf ⟨p, hp, (h.support p hν).2.1, hright.1.2.1,
          Chen39FiveAdjustedWeight.support_shifts hsq.1 hsq.2.2 hpw⟩
      simp [right, row, ChenPrescribedProgressions.mask, Chen39AdjustedConvolution.right, hright, hw]
    · simp [right, row, ChenPrescribedProgressions.mask, Chen39AdjustedConvolution.right, hright]
  calc
    _ = (row d a m p + row d a u p - row d a v p) * right X z d b β q := by
      dsimp only [left, q]
      ring
    _ ≤ row d a ν p * right X z d b β q := mul_le_mul_of_nonneg_right (lower_mask h)
      (row_nonnegative (Chen39AdjustedConvolution.nonneg X z β) _)
    _ = 0 := hz

private theorem pair_difference (X z d a b n : ℕ) (β α : ℝ) (ν m v : ℕ → ℝ) :
    pairValue n (left d a m v) (difference X z d b β α ν) =
      pairValue n (left d a m v) (right X z d b β) -
        α * pairValue n (left d a m v) (row d b ν) := by
  simp only [pairValue, difference, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  ring

theorem bad_test_split {X z d a b : ℕ} {B : Finset ℕ} {β κ c J α : ℝ} {ν m u v : ℕ → ℝ}
    (h : Calibrated (box X) β κ c J ν m u v) (hα : 0 ≤ α)
    (hd : 1 ≤ d) (hD : (d : ℝ) ≤ (box X : ℝ) ^ (1 / 32 : ℝ))
    (ha : a < d) (hb : b < d) (hc : Nat.Coprime (a * (a + 2) * b * (b + 2)) d)
    (hB : ∀ n ∈ B, ¬ HasRepresentation n ∧ 5 * (2 * box X) ≤ 4 * n ∧
      4 * n ≤ 7 * (2 * box X) ∧ n % 6 = 4 ∧ n % d = (a + b) % d) :
    α * margin (box X) d c J * (B.card : ℝ) ≤
      -test B (left d a m v) (difference X z d b β α ν) -
        test B (row d a u) (right X z d b β) - α * test B (row d b u) (row d a m) := by
  have hOne n (hn : n ∈ B) : α * margin (box X) d c J ≤
      -pairValue n (left d a m v) (difference X z d b β α ν) -
        pairValue n (row d a u) (right X z d b β) -
        α * pairValue n (row d b u) (row d a m) := by
    obtain ⟨hf, hlo, hhi, hsix, hs⟩ := hB n hn
    have hRef := mul_le_mul_of_nonneg_left (calibrated_reference h hd hD ha hb hc hlo hhi hsix hs) hα
    have hZero := failed_corrected_row (z := z) (d := d) (a := a) (b := b) h hf
    rw [pair_difference]
    linarith only [hRef, hZero]
  have hSum := sum_le_sum hOne
  simpa only [test, sum_sub_distrib, sum_neg_distrib, ← mul_sum, sum_const, nsmul_eq_mul] using
    (calc
      α * margin (box X) d c J * (B.card : ℝ) = ∑ _n ∈ B, α * margin (box X) d c J := by
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := hSum)

private theorem test_abs_le {N : ℕ} {B : Finset ℕ} {u g : ℕ → ℝ} {E : ℝ}
    (hB : B ⊆ range (4 * N + 1)) (hE : 0 ≤ E)
    (hu : ∀ p, p ∉ Ioc N (2 * N) → u p = 0) (hg : ∀ q, q ∉ Ioc N (2 * N) → g q = 0)
    (hFourier : FourierBound (Ioc N (2 * N)) u E) :
    |test B u g| ≤ E * Real.sqrt (B.card : ℝ) * rowNorm N g := by
  have hEnergy : (∑ n ∈ B, pairValue n u g ^ 2) ≤ E ^ 2 * ∑ q ∈ Ioc N (2 * N), g q ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => sq_nonneg _)).trans
      (ChenPrescribedProgressions.l2_conv_bound N u g hE hu hg hFourier)
  have hSqrt := Real.sqrt_le_sqrt hEnergy
  rw [Real.sqrt_mul (sq_nonneg E), Real.sqrt_sq hE] at hSqrt
  calc
    |test B u g| ≤ ∑ n ∈ B, |pairValue n u g| := abs_sum_le_sum_abs _ _
    _ ≤ Real.sqrt (∑ n ∈ B, pairValue n u g ^ 2) * Real.sqrt (B.card : ℝ) := by
      simpa only [mul_one, sq_abs, one_pow, sum_const, nsmul_eq_mul, mul_one] using
        (Real.sum_mul_le_sqrt_mul_sqrt B (fun n => |pairValue n u g|) (fun _ => 1))
    _ ≤ E * Real.sqrt (B.card : ℝ) * rowNorm N g := by
      rw [rowNorm, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hSqrt (Real.sqrt_nonneg _)

theorem bad_test_bound {X z d a b : ℕ} {B : Finset ℕ} {β κ c J α : ℝ} {ν m u v : ℕ → ℝ}
    (h : Calibrated (box X) β κ c J ν m u v) (hα : 0 ≤ α)
    (hd : 1 ≤ d) (hD : (d : ℝ) ≤ (box X : ℝ) ^ (1 / 32 : ℝ))
    (ha : a < d) (hb : b < d) (hc : Nat.Coprime (a * (a + 2) * b * (b + 2)) d)
    (hB : ∀ n ∈ B, ¬ HasRepresentation n ∧ 5 * (2 * box X) ≤ 4 * n ∧
      4 * n ≤ 7 * (2 * box X) ∧ n % 6 = 4 ∧ n % d = (a + b) % d) :
    α * margin (box X) d c J * (B.card : ℝ) ≤
      -test B (left d a m v) (difference X z d b β α ν) +
        (box X : ℝ) ^ (1 - κ) * Real.sqrt (B.card : ℝ) *
          (rowNorm (box X) (right X z d b β) + α * rowNorm (box X) (row d a m)) := by
  let N := Chen39CofactorModel.box X
  let E := (N : ℝ) ^ (1 - κ)
  have hE : 0 ≤ E := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hRange : B ⊆ range (4 * N + 1) := by
    intro n hn
    have hhi := (hB n hn).2.2.1
    exact mem_range.mpr (by change 4 * n ≤ 7 * (2 * N) at hhi; omega)
  have hU r : ∀ p, p ∉ Ioc N (2 * N) → row d r u p = 0 :=
    row_outside fun p hp => (h.outside p hp).1
  have hM : ∀ p, p ∉ Ioc N (2 * N) → row d a m p = 0 :=
    row_outside fun p hp => (h.outside p hp).2.2
  have hR : ∀ p, p ∉ Ioc N (2 * N) → right X z d b β p = 0 :=
    row_outside fun p hp => ite_eq_right fun hh : rightSupport X z β p => hp hh.1.1
  have haF := ChenPrescribedProgressions.fourier_mask hd ha h.fourier
  have hbF := ChenPrescribedProgressions.fourier_mask hd hb h.fourier
  have haErr := (neg_le_abs _).trans (test_abs_le hRange hE (hU a) hR haF)
  have hbErr := mul_le_mul_of_nonneg_left
    ((neg_le_abs _).trans (test_abs_le hRange hE (hU b) hM hbF)) hα
  have hSplit := bad_test_split (z := z) h hα hd hD ha hb hc hB
  change α * margin N d c J * (B.card : ℝ) ≤
    -test B (left d a m v) (difference X z d b β α ν) +
      E * Real.sqrt (B.card : ℝ) *
        (rowNorm N (right X z d b β) + α * rowNorm N (row d a m))
  linarith only [haErr, hbErr, hSplit]

theorem card_le_of_one_sided_test {B : Finset ℕ} {t E D : ℝ} (ht : 0 < t)
    (hTest : t * (B.card : ℝ) ≤ D + E * Real.sqrt (B.card : ℝ))
    (hD : D ≤ t * (B.card : ℝ) / 2) :
    (B.card : ℝ) ≤ (2 * E / t) ^ 2 := by
  let b := Real.sqrt (B.card : ℝ)
  have hbs : b ^ 2 = (B.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  by_cases hz : b = 0
  · simpa only [← hbs, hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] using sq_nonneg (2 * E / t)
  have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
  have hMul : (t * b) * b ≤ (2 * E) * b := by
    change t * (B.card : ℝ) ≤ D + E * b at hTest
    rw [← hbs] at hTest hD
    linarith only [hTest, hD]
  have hBnd : b ≤ 2 * E / t := (le_div_iff₀ ht).mpr
    (by rw [mul_comm]; exact le_of_mul_le_mul_right hMul hp)
  rw [← hbs]
  exact pow_le_pow_left₀ hb hBnd 2

def failedTargets (X : ℕ) : Finset ℕ :=
  (ChenPowerRows.window X).filter fun n => ¬ HasRepresentation n

def failedResidue (X d r : ℕ) : Finset ℕ :=
  (failedTargets X).filter fun n => n % d = r

theorem sum_failedResidue_cards (X d : ℕ) (hd : 0 < d) :
    (∑ r ∈ range d, ((failedResidue X d r).card : ℝ)) = ((failedTargets X).card : ℝ) := by
  have hm : ∀ n ∈ failedTargets X, n % d ∈ range d := fun n _ => mem_range.mpr (Nat.mod_lt n hd)
  simpa only [failedResidue, sum_const, nsmul_eq_mul, mul_one] using
    (sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ)))

def SiftedRow (z d r a b : ℕ) : Prop :=
  a < d ∧ b < d ∧ Nat.Coprime (a * (a + 2) * b * (b + 2)) d ∧ (a + b) % d = r ∧
    ∀ q : ℕ, q % d = b → q % 6 = 5 ∧ (q + 6).Coprime (primorial z) ∧
      (ChenAllResidueRows.stripFive (q + 8)).Coprime (primorial z)

/-- Each original failed-target class has a row respecting every prime in
the cutoff and the five-stripped form, with the same modulus for all targets. -/
theorem sifted_rows_exist (X z : ℕ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 150 * primorial z ∧ ∃ a b : ℕ → ℕ,
      ∀ r : ℕ, (failedResidue X d r).Nonempty → SiftedRow z d r (a r) (b r) := by
  obtain ⟨d, hd, _, hBound, hRows⟩ := ChenNearRightRows.rows_for_true_pair (primorial z) (primorial_pos _)
  have hSelect (r : ℕ) : ∃ ab : ℕ × ℕ,
      (failedResidue X d r).Nonempty → SiftedRow z d r ab.1 ab.2 := by
    by_cases h : (failedResidue X d r).Nonempty
    · obtain ⟨n, hn⟩ := h
      obtain ⟨hw, hr⟩ := mem_filter.mp hn
      have hn6 := (mem_filter.mp (mem_filter.mp hw).1).2
      obtain ⟨a, b, hcop, hs, he⟩ := hRows n hn6
      exact ⟨(a.val, b.val), fun _ => ⟨a.isLt, b.isLt, hcop, hs.symm.trans hr, he⟩⟩
    · exact ⟨(0, 0), fun hn => False.elim (h hn)⟩
  choose chosen hChosen using hSelect
  exact ⟨d, hd, hBound, fun r => (chosen r).1, fun r => (chosen r).2, hChosen⟩

def totalDefect (X z d : ℕ) (a b : ℕ → ℕ) (β α : ℝ) (ν m v : ℕ → ℝ) : ℝ :=
  ∑ r ∈ range d, -test (failedResidue X d r) (left d (a r) m v)
    (difference X z d (b r) β α ν)

def totalNorm (X z d : ℕ) (a b : ℕ → ℕ) (β α : ℝ) (m : ℕ → ℝ) : ℝ :=
  Real.sqrt (∑ r ∈ range d, (rowNorm (box X) (right X z d (b r) β) +
    α * rowNorm (box X) (row d (a r) m)) ^ 2)

/-- The signed discrepancy is summed over a partition of the original failed
targets. The only quadratic estimate concerns the two known Fourier errors. -/
theorem bad_test_total {X z d : ℕ} {a b : ℕ → ℕ} {β κ c J α : ℝ} {ν m u v : ℕ → ℝ}
    (hX : 120 ≤ X) (h : Calibrated (box X) β κ c J ν m u v) (hα : 0 ≤ α)
    (hd : 0 < d) (hD : (d : ℝ) ≤ (box X : ℝ) ^ (1 / 32 : ℝ))
    (hRows : ∀ r : ℕ, (failedResidue X d r).Nonempty → SiftedRow z d r (a r) (b r)) :
    α * margin (box X) d c J * ((failedTargets X).card : ℝ) ≤
      totalDefect X z d a b β α ν m v +
        (box X : ℝ) ^ (1 - κ) * Real.sqrt ((failedTargets X).card : ℝ) * totalNorm X z d a b β α m := by
  let N := Chen39CofactorModel.box X
  let E := (N : ℝ) ^ (1 - κ)
  let t := α * margin N d c J
  let B := failedResidue X d
  let δ := fun r => -test (B r) (left d (a r) m v) (difference X z d (b r) β α ν)
  let e := fun r => rowNorm N (right X z d (b r) β) + α * rowNorm N (row d (a r) m)
  have hEach (r : ℕ) : t * ((B r).card : ℝ) ≤ δ r + E * Real.sqrt ((B r).card : ℝ) * e r := by
    by_cases hNonempty : (B r).Nonempty
    · obtain ⟨ha, hb, hc, hr, _⟩ := hRows r hNonempty
      apply bad_test_bound h hα hd hD ha hb hc
      intro n hn
      obtain ⟨hw, hs⟩ := mem_filter.mp hn
      obtain ⟨hn, hf⟩ := mem_filter.mp hw
      obtain ⟨_, hlo, hhi, hSix⟩ := ChenPowerRows.window_in_box hX hn
      exact ⟨hf, hlo, hhi, hSix, hs.trans hr.symm⟩
    · have hEmpty := not_nonempty_iff_eq_empty.mp hNonempty
      simp [δ, test, hEmpty]
  have hTotal := sum_le_sum (s := range d) (fun r _ => hEach r)
  simp_rw [sum_add_distrib, mul_assoc, ← mul_sum] at hTotal
  have hCard := sum_failedResidue_cards X d hd
  change (∑ r ∈ range d, ((B r).card : ℝ)) = ((failedTargets X).card : ℝ) at hCard
  rw [hCard] at hTotal
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt (range d) (fun r => Real.sqrt ((B r).card : ℝ)) e
  simp only [Real.sq_sqrt (Nat.cast_nonneg _), hCard] at hCS
  have hErr := mul_le_mul_of_nonneg_left hCS (show 0 ≤ E from Real.rpow_nonneg (Nat.cast_nonneg _) _)
  change _ ≤ (∑ r ∈ range d, δ r) + E * Real.sqrt ((failedTargets X).card : ℝ) * Real.sqrt
    (∑ r ∈ range d, e r ^ 2)
  exact hTotal.trans (add_le_add (le_refl _) (by simpa only [mul_assoc] using hErr))

theorem frozen_count_of_total_check {X z d : ℕ} {a b : ℕ → ℕ} {β κ c J α : ℝ} {ν m u v : ℕ → ℝ}
    (hX : 120 ≤ X) (h : Calibrated (box X) β κ c J ν m u v) (hα : 0 ≤ α)
    (hd : 0 < d) (hD : (d : ℝ) ≤ (box X : ℝ) ^ (1 / 32 : ℝ))
    (hRows : ∀ r : ℕ, (failedResidue X d r).Nonempty → SiftedRow z d r (a r) (b r))
    (ht : 0 < α * margin (box X) d c J)
    (hCheck : totalDefect X z d a b β α ν m v ≤
      (α * margin (box X) d c J) * ((failedTargets X).card : ℝ) / 2) :
    ((failedTargets X).card : ℝ) ≤
      (2 * ((box X : ℝ) ^ (1 - κ) * totalNorm X z d a b β α m) /
        (α * margin (box X) d c J)) ^ 2 := by
  apply card_le_of_one_sided_test ht _ hCheck
  convert bad_test_total hX h hα hd hD hRows using 1
  ring

theorem actual_bounded_calibrations :
    ∃ β κ c J : ℝ, 0 < β ∧ β < 1 / 262144 ∧ 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ J ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in Filter.atTop, ∃ ν m u v : ℕ → ℝ,
        Calibrated N β κ c J ν m u v ∧ ∀ p ∈ Ioc N (2 * N), m p ≤ (N : ℝ) ^ e := by
  obtain ⟨β, κ, c, J, hβ, hβ', hκ, hκ', hc, hJ, h⟩ :=
    ChenRoughQuantitativeBox39.masked_rough_logarithmic_block
  refine ⟨β, κ, c, J, hβ, hβ', hκ, hκ', hc, hJ, ?_⟩
  intro e he
  filter_upwards [h e he] with N hN
  obtain ⟨ν, m, u, v, hpos, hs, hp, ho, hE, hf, hb, hr⟩ := hN
  refine ⟨ν, m, u, v, ⟨hpos, hs, hp, ho, hf, hb, hr⟩, fun p hp => ?_⟩
  exact (le_add_of_nonneg_left (hpos p).1).trans ((le_abs_self _).trans (hE p hp).2)

theorem frozen_of_eventual_dual_check {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 4)
    (hCheck : ∀ᶠ X : ℕ in Filter.atTop, ∃ (z d : ℕ) (a b : ℕ → ℕ) (β c J α : ℝ) (ν m u v : ℕ → ℝ),
      Calibrated (box X) β κ c J ν m u v ∧ 0 ≤ α ∧ 0 < d ∧ (d : ℝ) ≤ (box X : ℝ) ^ (1 / 32 : ℝ) ∧
      (∀ r : ℕ, (failedResidue X d r).Nonempty → SiftedRow z d r (a r) (b r)) ∧
      totalDefect X z d a b β α ν m v ≤ (α * margin (box X) d c J) * ((failedTargets X).card : ℝ) / 2 ∧
      (box X : ℝ) ^ (1 - κ / 4) ≤ α * margin (box X) d c J ∧
      totalNorm X z d a b β α m ≤ 2 * (box X : ℝ) ^ (1 / 2 + κ / 4)) :
    FrozenRightBound := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hCheck
  refine ⟨κ, 16, hκ, hκ'.trans_lt (by norm_num), by norm_num, max T 120, ?_⟩
  intro X hX
  obtain ⟨z, d, a, b, β, c, J, α, ν, m, u, v, hcal, hα, hd, hD, hRows, hDefect, hMargin, hNorm⟩ :=
    hT X ((le_max_left ..).trans hX)
  have hX' := (le_max_right T 120).trans hX
  let N := Chen39CofactorModel.box X
  let t := α * margin N d c J
  let F := totalNorm X z d a b β α m
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by dsimp [N, Chen39CofactorModel.box]; omega)
  have ht : 0 < t := (Real.rpow_pos_of_pos hN _).trans_le hMargin
  have hCard := frozen_count_of_total_check hX' hcal hα hd hD hRows ht hDefect
  have hExp : 1 - κ + (1 / 2 + κ / 4) = (1 - κ / 4) + ((1 - κ) / 2) := by ring
  have hDen : 2 * ((N : ℝ) ^ (1 - κ) * F) / t ≤ 4 * (N : ℝ) ^ ((1 - κ) / 2) := by
    apply (div_le_iff₀ ht).mpr
    calc
      _ ≤ 2 * ((N : ℝ) ^ (1 - κ) * (2 * (N : ℝ) ^ (1 / 2 + κ / 4))) := by gcongr
      _ = 4 * (N : ℝ) ^ ((1 - κ) / 2) * (N : ℝ) ^ (1 - κ / 4) := by
        rw [show 2 * ((N : ℝ) ^ (1 - κ) * (2 * (N : ℝ) ^ (1 / 2 + κ / 4))) =
          4 * ((N : ℝ) ^ (1 - κ) * (N : ℝ) ^ (1 / 2 + κ / 4)) by ring]
        rw [← Real.rpow_add hN, mul_assoc, ← Real.rpow_add hN, hExp, add_comm (1 - κ / 4)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hMargin (by positivity)
  have hPow : (4 * (N : ℝ) ^ ((1 - κ) / 2)) ^ 2 = 16 * (N : ℝ) ^ (1 - κ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hN.le]
    norm_num
  have hNX : (N : ℝ) ≤ X := Nat.cast_le.mpr (by dsimp [N, Chen39CofactorModel.box]; omega)
  have hRate : (N : ℝ) ^ (1 - κ) ≤ (X : ℝ) ^ (1 - κ) :=
    Real.rpow_le_rpow hN.le hNX (by linarith only [hκ'])
  have hNonneg : 0 ≤ 2 * ((N : ℝ) ^ (1 - κ) * F) / t := by dsimp [F, totalNorm]; positivity
  have hFinal := hCard.trans ((pow_le_pow_left₀ hNonneg hDen 2).trans
    (hPow.le.trans (mul_le_mul_of_nonneg_left hRate (by norm_num))))
  have hSame : ((Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ ¬HasRepresentation n)) =
      failedTargets X := by
    ext n
    simp only [failedTargets, ChenPowerRows.window, mem_filter, and_assoc]
  rw [hSame]
  exact hFinal

private theorem rowNorm_le {N : ℕ} {M : ℝ} {f : ℕ → ℝ} (hM : 0 ≤ M)
    (hf : ∀ q ∈ Ioc N (2 * N), |f q| ≤ M) : rowNorm N f ≤ Real.sqrt (N : ℝ) * M := by
  have hs : (∑ q ∈ Ioc N (2 * N), f q ^ 2) ≤ (N : ℝ) * M ^ 2 := calc
    _ ≤ ∑ _q ∈ Ioc N (2 * N), M ^ 2 := sum_le_sum fun q hq => by
      rw [← sq_abs (f q)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf q hq) 2
    _ = _ := by simp [Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul]
  unfold rowNorm
  have h := Real.sqrt_le_sqrt hs
  rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM] at h

private theorem corrected_le {X z d b q : ℕ} {β : ℝ} (hX : 120 ≤ X)
    (hq : q ∈ Ioc (box X) (2 * box X)) :
    |right X z d b β q| ≤ 2 * blockLog (box X) ^ 4 := by
  have hnonneg : 0 ≤ right X z d b β q :=
    row_nonnegative (Chen39AdjustedConvolution.nonneg X z β) _
  rw [abs_of_nonneg hnonneg]
  have hu := (mem_Ioc.mp hq).2
  have hB : q + 8 ≤ 3 * box X := by unfold Chen39CofactorModel.box at *; omega
  simp only [right, row, ChenPrescribedProgressions.mask, Chen39AdjustedConvolution.right]
  split_ifs
  · exact Chen39FiveAdjustedWeight.weight_upper hB
  all_goals positivity

private theorem totalNorm_power {X z d : ℕ} {a b : ℕ → ℕ} {β e : ℝ} {m : ℕ → ℝ}
    (hX : 120 ≤ X) (hd : 0 < d) (hD : (d : ℝ) ≤ (box X : ℝ) ^ e)
    (hm : ∀ p ∈ Ioc (box X) (2 * box X), 0 ≤ m p ∧ m p ≤ (box X : ℝ) ^ e)
    (hLog : 2 * blockLog (box X) ^ 4 ≤ (box X : ℝ) ^ e) :
    totalNorm X z d a b β 1 m ≤ 2 * (box X : ℝ) ^ (1 / 2 + 2 * e) := by
  let N := Chen39CofactorModel.box X
  let A := Real.sqrt (N : ℝ) * (N : ℝ) ^ e
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by dsimp [N, Chen39CofactorModel.box]; omega)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hg (r : ℕ) : rowNorm N (right X z d (b r) β) ≤ A :=
    rowNorm_le (by positivity) (fun q hq => (corrected_le hX hq).trans hLog)
  have hm' (r : ℕ) : rowNorm N (row d (a r) m) ≤ A := by
    apply rowNorm_le (by positivity)
    intro q hq
    unfold row ChenPrescribedProgressions.mask
    split_ifs
    · rw [abs_of_nonneg (hm q hq).1]
      exact (hm q hq).2
    · simp only [abs_zero]; positivity
  have hSq : (∑ r ∈ range d, (rowNorm N (right X z d (b r) β) +
      1 * rowNorm N (row d (a r) m)) ^ 2) ≤ (d : ℝ) * (2 * A) ^ 2 := calc
    _ ≤ ∑ _r ∈ range d, (2 * A) ^ 2 := sum_le_sum fun r _ => by
      apply pow_le_pow_left₀ (by unfold rowNorm; positivity) _ 2
      linarith only [hg r, hm' r]
    _ = _ := by simp [nsmul_eq_mul]
  have hRoot := Real.sqrt_le_sqrt hSq
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * A)] at hRoot
  calc
    _ ≤ Real.sqrt (d : ℝ) * (2 * A) := hRoot
    _ ≤ (N : ℝ) ^ e * (2 * A) :=
      mul_le_mul_of_nonneg_right ((Real.sqrt_le_self_iff.mpr (Or.inr (Nat.one_le_cast.mpr hd))).trans hD)
        (by positivity)
    _ = _ := by
      dsimp only [A]
      rw [Real.sqrt_eq_rpow]
      calc
        _ = 2 * (((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ e) * (N : ℝ) ^ e) := by ring
        _ = _ := by rw [← Real.rpow_add hN, ← Real.rpow_add hN]; congr 2; ring

private theorem margin_power {N d : ℕ} {c J e : ℝ} (hN : 0 < N) (hd : 0 < d)
    (hc : 0 < c) (hJ : 1 ≤ J) (hD : (d : ℝ) ≤ (N : ℝ) ^ e)
    (hLog : 1 ≤ blockLog N)
    (hScale : Chen39NextPositive.scaleLog N ^ 4 ≤ (c / J ^ 4) * (N : ℝ) ^ e) :
    (N : ℝ) ^ (1 - 2 * e) ≤ margin N d c J := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hJp : 0 < J := zero_lt_one.trans_le hJ
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hScale' : (J * Chen39NextPositive.scaleLog N) ^ 4 ≤ c * (N : ℝ) ^ e := by
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hScale (by positivity : 0 ≤ J ^ 4)).trans_eq ?_
    field_simp [hJp.ne']
  have hQ : (N : ℝ) ^ (1 - e) ≤ ((3 * N : ℕ) : ℝ) / d := by
    apply (le_div_iff₀ hdpos).mpr
    calc
      _ ≤ (N : ℝ) ^ (1 - e) * (N : ℝ) ^ e := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNr, sub_add_cancel, Real.rpow_one]
      _ ≤ _ := by push_cast; linarith only [hNr]
  unfold margin
  apply (le_div_iff₀ (pow_pos (mul_pos hJp (Chen39NextPositive.scale_log_pos N)) _)).mpr
  calc
    _ ≤ (N : ℝ) ^ (1 - 2 * e) * (c * (N : ℝ) ^ e) :=
      mul_le_mul_of_nonneg_left hScale' (by positivity)
    _ = c * (N : ℝ) ^ (1 - e) := by rw [mul_left_comm, ← Real.rpow_add hNr]; congr 2; ring
    _ ≤ c * (((3 * N : ℕ) : ℝ) / d) := mul_le_mul_of_nonneg_left hQ hc.le
    _ ≤ _ := by
      have hL : 1 ≤ blockLog N ^ 2 := one_le_pow₀ hLog
      have hh := mul_le_mul_of_nonneg_right hL (show 0 ≤ c * (((3 * N : ℕ) : ℝ) / d) by positivity)
      simpa only [one_mul, mul_left_comm (blockLog N ^ 2) c, ← mul_assoc] using hh

/-- The calibration and the common CRT rows supply the required powers of the
reference margin and both Fourier norms with comparison multiplier one. -/
theorem eventual_power_inputs :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧
      ∀ᶠ X : ℕ in atTop, ∃ (z d : ℕ) (a b : ℕ → ℕ) (β c J : ℝ) (ν m u v : ℕ → ℝ),
        Calibrated (box X) β κ c J ν m u v ∧ 0 < d ∧ (d : ℝ) ≤ (box X : ℝ) ^ (1 / 32 : ℝ) ∧
        (∀ r : ℕ, (failedResidue X d r).Nonempty → SiftedRow z d r (a r) (b r)) ∧
        (box X : ℝ) ^ (1 - κ / 4) ≤ margin (box X) d c J ∧
        totalNorm X z d a b β 1 m ≤ 2 * (box X : ℝ) ^ (1 / 2 + κ / 4) := by
  obtain ⟨β, κ, c, J, _, _, hκ, hκ', hc, hJ, hCal⟩ := actual_bounded_calibrations
  let e := κ / 8
  have he : 0 < e := by dsimp only [e]; positivity
  obtain ⟨s, _, hFit⟩ := ChenNearRightRows.primorial_fits (half_pos he)
  have hS1 := ChenRightWindowLogTwo.eventually_scale_log_pow_le 4 he (by norm_num : (0 : ℝ) < 1 / 2)
  have hS2 := ChenRightWindowLogTwo.eventually_scale_log_pow_le 4 he (show 0 < c / J ^ 4 by positivity)
  have hLogs : ∀ᶠ N : ℕ in atTop, 1 ≤ blockLog N :=
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
      ChenPrescribedProgressions.tendsto_triple_nat).eventually_ge_atTop 1
  refine ⟨κ, hκ, hκ', ?_⟩
  filter_upwards [eventually_ge_atTop (120 : ℕ), hFit, ChenPowerRows.scale_tendsto.eventually (hCal e he),
    ChenPowerRows.scale_tendsto.eventually hS1, ChenPowerRows.scale_tendsto.eventually hS2,
    ChenPowerRows.scale_tendsto.eventually hLogs] with X hX hFitX hCalX hS1X hS2X hLogsX
  let z := ChenNearRightRows.sieveCut s X
  let N := Chen39CofactorModel.box X
  obtain ⟨d, hd, hBound, a, b, hRows⟩ := sifted_rows_exist X z
  obtain ⟨ν, m, u, v, hcal, hm⟩ := hCalX
  have hNp : 0 < N := by dsimp [N, Chen39CofactorModel.box]; omega
  have hN₁ : 1 ≤ (N : ℝ) := Nat.one_le_cast.mpr hNp
  have hXNN : X ≤ N ^ 2 := by
    have h1 : X ≤ 3 * N := by dsimp [N, Chen39CofactorModel.box]; omega
    have h2 : 3 ≤ N := by dsimp [N, Chen39CofactorModel.box]; omega
    exact h1.trans (by simpa only [pow_two] using Nat.mul_le_mul_right N h2)
  have hD : (d : ℝ) ≤ (N : ℝ) ^ e := calc
    _ ≤ (X : ℝ) ^ (e / 2) := by
      exact (show (d : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast hBound).trans hFitX
    _ ≤ ((N : ℝ) ^ 2) ^ (e / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hXNN) (half_pos he).le
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      congr 1
      push_cast
      ring
  have hD' : (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) :=
    hD.trans (Real.rpow_le_rpow_of_exponent_le hN₁ (by dsimp only [e]; linarith))
  have hL : 2 * blockLog N ^ 4 ≤ (N : ℝ) ^ e := by
    have hLeak := pow_le_pow_left₀ (Real.log_natCast_nonneg (3 * N))
      (ChenRightWindowLogTwo.scale_log_ge_block_log N) 4
    change ChenRightWindowLogTwo.scaleLog N ^ 4 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ e at hS1X
    change 2 * Real.log ((3 * N : ℕ) : ℝ) ^ 4 ≤ _
    linarith only [hLeak, hS1X]
  have hM := margin_power hNp hd hc hJ hD hLogsX (show Chen39NextPositive.scaleLog N ^ 4 ≤ _ from hS2X)
  have hNorm := totalNorm_power (z := z) (a := a) (b := b) (β := β) hX hd hD
    (fun p hp => ⟨(hcal.nonneg p).2.1, hm p hp⟩) hL
  refine ⟨z, d, a, b, β, c, J, ν, m, u, v, hcal, hd, hD', hRows, ?_, ?_⟩
  · simpa only [show 2 * e = κ / 4 by dsimp only [e]; ring] using hM
  · simpa only [show 2 * e = κ / 4 by dsimp only [e]; ring] using hNorm

end

#print axioms calibrated_reference
#print axioms failed_corrected_row
#print axioms bad_test_bound
#print axioms card_le_of_one_sided_test
#print axioms sifted_rows_exist
#print axioms bad_test_total
#print axioms frozen_count_of_total_check
#print axioms actual_bounded_calibrations
#print axioms frozen_of_eventual_dual_check
#print axioms eventual_power_inputs

end Chen39BadSetDual
