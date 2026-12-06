import ChenZeroTransfer
import Conjectures.Goldbach.ChenPrescribedProgressions

/-!
# Separating the right endpoint Fourier estimate from the left sieve debit

The reference weight is nonnegative and need not be supported on true right
endpoints. The comparison weight is supported only on genuine gap-six Chen pairs.
The right Fourier error is tested against the genuine single Chen weight, so no
pointwise or energy bound on the signed left model is needed.
-/

namespace ChenRightReferenceTransfer

noncomputable section

open Finset ChenSquareSample ChenSquareSample.ChenMinor ChenZeroTransfer
open scoped Classical

open private ChenZeroTransfer.l2_conv_bound from ChenZeroTransfer
open private ChenPrescribedProgressions.range_pair_comm ChenPrescribedProgressions.fourier_mask
  ChenPrescribedProgressions.mask ChenPrescribedProgressions.primeSum_eq_sum
  from Conjectures.Goldbach.ChenPrescribedProgressions

def referenceSurplus (N : ℕ) (m v r : ℕ → ℝ) (n : ℕ) : ℝ :=
  pairValue n (leftModel N m v) r

/-- At power-saving Fourier precision a nonnegative reference has at most
error-sized mass in every residue class forbidden to the genuine endpoints. -/
theorem reference_mass_on_forbidden_class_le_error {N d a : ℕ} {r g : ℕ → ℝ} {Ψ : ℝ}
    (hd : 0 < d) (ha : a < d) (hr : ∀ q, 0 ≤ r q)
    (hg : ∀ q, g q ≠ 0 → q ∈ endpoints N)
    (hNoEndpoints : ∀ q ∈ endpoints N, q % d ≠ a)
    (hFourier : FourierBound (Ioc N (2 * N)) (fun q => r q - g q) Ψ) :
    (∑ q ∈ (Ioc N (2 * N)).filter (fun q => q % d = a), r q) ≤ Ψ := by
  have hgZero (q : ℕ) (hq : q % d = a) : g q = 0 := by
    by_contra hqg
    exact hNoEndpoints q (hg q hqg) hq
  have hMask := ChenPrescribedProgressions.fourier_mask hd ha hFourier 0
  have hSum : primeSum (Ioc N (2 * N)) (ChenPrescribedProgressions.mask d a (fun q => r q - g q)) 0 =
      Complex.ofReal (∑ q ∈ (Ioc N (2 * N)).filter (fun q => q % d = a), r q) := by
    rw [ChenPrescribedProgressions.primeSum_eq_sum, Complex.ofReal_sum, sum_filter]
    simp only [mul_zero, GoldbachTripleMomentCharacter.E, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one]
    apply sum_congr rfl
    intro q _
    change (↑(if q % d = a then r q - g q else 0) : ℂ) = if q % d = a then ↑(r q) else 0
    by_cases hq : q % d = a
    · simp [hq, hgZero q hq]
    · simp [hq]
  rw [hSum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg (fun q _ => hr q))] at hMask
  exact hMask

/-- The residue `4` is permitted for an ordinary left Chen weight, but is
forbidden in a right weight once `q+6` is required to be prime. -/
theorem reference_mass_four_mod_five_le_error {N : ℕ} {r g : ℕ → ℝ} {Ψ : ℝ}
    (hr : ∀ q, 0 ≤ r q) (hg : ∀ q, g q ≠ 0 → q ∈ endpoints N)
    (hFourier : FourierBound (Ioc N (2 * N)) (fun q => r q - g q) Ψ) :
    (∑ q ∈ (Ioc N (2 * N)).filter (fun q => q % 5 = 4), r q) ≤ Ψ := by
  apply reference_mass_on_forbidden_class_le_error (by decide) (by decide) hr hg _ hFourier
  intro q hq hq4
  have hdiv : 5 ∣ q + 6 := Nat.dvd_of_mod_eq_zero (by omega)
  rcases (Nat.dvd_prime (mem_filter.mp hq).2.2.1).mp hdiv with h | h <;> omega

private theorem genuine_convolution_zero {N n : ℕ} {ν g : ℕ → ℝ}
    (hν : ∀ p, ν p ≠ 0 → 3 < p ∧ IsChen p)
    (hg : ∀ q, g q ≠ 0 → q ∈ endpoints N) (hn : ¬Shared n) :
    pairValue n ν g = 0 := by
  apply sum_eq_zero
  intro p hp
  by_cases hq : g (n - p) = 0
  · rw [hq, mul_zero]
  · have hRight := (mem_filter.mp (hg (n - p) hq)).2
    have hLeft : ν p = 0 := by
      by_contra hpν
      exact hn ⟨p, hp, (hν p hpν).2, hRight⟩
    rw [hLeft, zero_mul]

private theorem reference_surplus_le_error {N n : ℕ} {κ e : ℝ} {ν m u v r g : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) (hr : ∀ q, 0 ≤ r q)
    (hg : ∀ q, g q ≠ 0 → q ∈ endpoints N) (hn : ¬Shared n) :
    referenceSurplus N m v r n ≤
      pairValue n (fun q => r q - g q) ν - pairValue n u r := by
  obtain ⟨hNonneg, hν, hMinor, hOut, _, _, _⟩ := hb
  have hLeft (p : ℕ) : leftModel N m v p + u p ≤ ν p := by
    by_cases hp : p ∈ Ioc N (2 * N)
    · simp only [leftModel, hp, ite_true]
      linarith only [hMinor p]
    · simpa only [leftModel, hp, ite_false, (hOut p hp).1, add_zero] using (hNonneg p).1
  have hConv : referenceSurplus N m v r n + pairValue n u r ≤ pairValue n ν r := by
    simp only [referenceSurplus, pairValue, ← sum_add_distrib, ← add_mul]
    exact sum_le_sum (fun p _ => mul_le_mul_of_nonneg_right (hLeft p) (hr (n - p)))
  have hDiff : pairValue n (fun q => r q - g q) ν = pairValue n ν r := by
    rw [ChenPrescribedProgressions.range_pair_comm n (fun q => r q - g q) ν]
    have hh : pairValue n ν (fun q => r q - g q) = pairValue n ν r - pairValue n ν g := by
      simp only [pairValue, mul_sub, sum_sub_distrib]
    rw [hh, genuine_convolution_zero hν hg hn, sub_zero]
  linarith only [hConv, hDiff]

/-- A reference lower bound can be transferred with two independent Fourier errors.
The left error is paid against the reference energy. The right error is paid
against the energy of the genuine single Chen weight. -/
theorem square_reference_surplus_on_failures {N : ℕ} {κ e Ψ : ℝ} {ν m u v r g : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) (hr : ∀ q, 0 ≤ r q)
    (hrOut : ∀ q, q ∉ Ioc N (2 * N) → r q = 0)
    (hg : ∀ q, g q ≠ 0 → q ∈ endpoints N)
    (hFourier : FourierBound (Ioc N (2 * N)) (fun q => r q - g q) Ψ)
    (S : Finset ℕ) (hS : S ⊆ range (4 * N + 1)) (hFail : ∀ n ∈ S, ¬Shared n) :
    ∑ n ∈ S, (max 0 (referenceSurplus N m v r n)) ^ 2 ≤
      2 * ((((N : ℝ) ^ (1 - κ)) ^ 2) * (∑ q ∈ Ioc N (2 * N), r q ^ 2) +
        Ψ ^ 2 * (∑ p ∈ Ioc N (2 * N), ν p ^ 2)) := by
  let E (n : ℕ) := pairValue n u r
  let F (n : ℕ) := pairValue n (fun q => r q - g q) ν
  have hνOut (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : ν p = 0 := by
    linarith only [(hb.1 p).1, (hb.1 p).2, (hb.2.2.2.1 p hp).2]
  have hDiffOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : r q - g q = 0 := by
    have hgq : g q = 0 := by
      by_contra hneq
      exact hq (mem_filter.mp (hg q hneq)).1
    rw [hrOut q hq, hgq, sub_self]
  have hEnergyE := ChenZeroTransfer.l2_conv_bound N u r
    (fun p hp => (hb.2.2.2.1 p hp).1) hrOut hb.2.2.2.2.2.1
  have hEnergyF := ChenZeroTransfer.l2_conv_bound N (fun q => r q - g q) ν hDiffOut hνOut hFourier
  have hPoint (n : ℕ) (hn : n ∈ S) :
      (max 0 (referenceSurplus N m v r n)) ^ 2 ≤ 2 * (E n ^ 2 + F n ^ 2) := by
    have hRef : referenceSurplus N m v r n ≤ F n - E n :=
      reference_surplus_le_error hb hr hg (hFail n hn)
    have hMax : max 0 (referenceSurplus N m v r n) ≤ |E n| + |F n| := by
      apply max_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith only [hRef, neg_le_abs (E n), le_abs_self (F n)]
    calc
      _ ≤ (|E n| + |F n|) ^ 2 := pow_le_pow_left₀ (le_max_left ..) hMax 2
      _ ≤ _ := by nlinarith only [sq_nonneg (|E n| - |F n|), sq_abs (E n), sq_abs (F n)]
  calc
    _ ≤ ∑ n ∈ S, 2 * (E n ^ 2 + F n ^ 2) := sum_le_sum hPoint
    _ = 2 * ((∑ n ∈ S, E n ^ 2) + (∑ n ∈ S, F n ^ 2)) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      ((sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg (E _)).trans hEnergyE)
      ((sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg (F _)).trans hEnergyF)) (by norm_num)

private theorem block_energy_le (N : ℕ) (e : ℝ) (f : ℕ → ℝ)
    (h : ∀ p ∈ Ioc N (2 * N), 0 ≤ f p ∧ f p ≤ (N : ℝ) ^ e) :
    (∑ p ∈ Ioc N (2 * N), f p ^ 2) ≤ (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by
  calc
    _ ≤ ∑ p ∈ Ioc N (2 * N), ((N : ℝ) ^ e) ^ 2 :=
      sum_le_sum (fun p hp => pow_le_pow_left₀ (h p hp).1 (h p hp).2 2)
    _ = _ := by rw [sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul]

def lowReferenceTargets (X : ℕ) (ρ : ℝ) (m v r : ℕ → ℝ) : Finset ℕ :=
  (window X).filter (fun n => referenceSurplus (scale X) m v r n < level (scale X) ρ)

/-- Outside the low-reference targets the number of failures has an explicit power saving. -/
theorem failures_le_low_reference_add_power {X : ℕ} (hX : 20 ≤ X)
    {κ ρ : ℝ} (hρκ : ρ ≤ κ) (hκ : κ ≤ 1 / 4)
    {ν m u v r g : ℕ → ℝ} (hb : SieveBlock (scale X) κ (ρ / 8) ν m u v)
    (hr : ∀ q, 0 ≤ r q) (hrPoint : ∀ q ∈ Ioc (scale X) (2 * scale X), r q ≤ (scale X : ℝ) ^ (ρ / 8))
    (hrOut : ∀ q, q ∉ Ioc (scale X) (2 * scale X) → r q = 0)
    (hg : ∀ q, g q ≠ 0 → q ∈ endpoints (scale X))
    (hFourier : FourierBound (Ioc (scale X) (2 * scale X)) (fun q => r q - g q)
      ((scale X : ℝ) ^ (1 - ρ))) :
    ((failures X).card : ℝ) ≤ ((lowReferenceTargets X ρ m v r).card : ℝ) +
      4 * (X : ℝ) ^ (1 - 3 * ρ / 4) := by
  let N := scale X
  let L := (N : ℝ) ^ (1 - ρ)
  let S := (failures X).filter (fun n => level N ρ ≤ referenceSurplus N m v r n)
  have hN₁ : 1 ≤ N := by dsimp [N, scale]; omega
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNreal : 1 ≤ (N : ℝ) := by exact_mod_cast hN₁
  have hNX : (N : ℝ) ≤ X := by exact_mod_cast (show N ≤ X by dsimp [N, scale]; omega)
  have hRange : S ⊆ range (4 * N + 1) := by
    intro n hn
    have hi := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
    apply mem_range.mpr
    dsimp [N, scale]
    omega
  have hFail (n : ℕ) (hn : n ∈ S) : ¬Shared n := (mem_filter.mp (mem_filter.mp hn).1).2.2
  have hLevel : 0 < level N ρ := Real.rpow_pos_of_pos hN _
  have hLo : (S.card : ℝ) * (level N ρ) ^ 2 ≤ ∑ n ∈ S, (max 0 (referenceSurplus N m v r n)) ^ 2 := by
    calc
      _ = ∑ n ∈ S, (level N ρ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun n hn => pow_le_pow_left₀ hLevel.le
        ((mem_filter.mp hn).2.trans (le_max_right ..)) 2)
  have hνEnergy := block_energy_le N (ρ / 8) ν (fun p hp =>
    ⟨(hb.1 p).1, by
      have hh := (hb.2.2.2.2.1 p hp).2
      rw [abs_of_nonneg (add_nonneg (hb.1 p).1 (hb.1 p).2)] at hh
      linarith only [hh, (hb.1 p).2]⟩)
  have hrEnergy := block_energy_le N (ρ / 8) r (fun q hq => ⟨hr q, hrPoint q hq⟩)
  have hKP : ((N : ℝ) ^ (1 - κ)) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hNreal (sub_le_sub_left hρκ 1)) 2
  have hUpper : (S.card : ℝ) * (level N ρ) ^ 2 ≤ 4 * (L ^ 2 * ((N : ℝ) * ((N : ℝ) ^ (ρ / 8)) ^ 2)) := by
    have hOne := mul_le_mul hKP hrEnergy (sum_nonneg fun q _ => sq_nonneg (r q)) (sq_nonneg L)
    have hTwo := mul_le_mul_of_nonneg_left hνEnergy (sq_nonneg L)
    have hh := hLo.trans (square_reference_surplus_on_failures hb hr hrOut hg hFourier S hRange hFail)
    dsimp only [L] at hOne hTwo ⊢
    linarith only [hh, hOne, hTwo]
  have hSq (t : ℝ) : ((N : ℝ) ^ t) ^ 2 = (N : ℝ) ^ (t + t) := by rw [Real.rpow_add hN, sq]
  have hPower : L ^ 2 * ((N : ℝ) * ((N : ℝ) ^ (ρ / 8)) ^ 2) =
      (N : ℝ) ^ (1 - 3 * ρ / 4) * (level N ρ) ^ 2 := by
    unfold L level
    calc
      _ = (N : ℝ) ^ (((1 - ρ) + (1 - ρ)) + (1 + (ρ / 8 + ρ / 8))) := by
        rw [hSq (1 - ρ), hSq (ρ / 8), Real.rpow_add hN ((1 - ρ) + (1 - ρ)) (1 + (ρ / 8 + ρ / 8)),
          Real.rpow_add hN (1 : ℝ) (ρ / 8 + ρ / 8), Real.rpow_one]
      _ = (N : ℝ) ^ ((1 - 3 * ρ / 4) + ((1 - ρ / 2) + (1 - ρ / 2))) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hN, hSq]
  rw [hPower, ← mul_assoc] at hUpper
  have hHigh : (S.card : ℝ) ≤ 4 * (X : ℝ) ^ (1 - 3 * ρ / 4) :=
    (le_of_mul_le_mul_right hUpper (pow_pos hLevel 2)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le hNX (by linarith only [hρκ,hκ])) (by norm_num))
  have hSubset : failures X ⊆ lowReferenceTargets X ρ m v r ∪ S := by
    intro n hn
    obtain ⟨hI, hMod, _⟩ := mem_filter.mp hn
    by_cases hLow : referenceSurplus N m v r n < level N ρ
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hI, hMod⟩, hLow⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, le_of_not_gt hLow⟩)
  have hCard : ((failures X).card : ℝ) ≤ (lowReferenceTargets X ρ m v r).card + S.card := by
    exact_mod_cast (card_le_card hSubset).trans (card_union_le _ _)
  linarith only [hHigh, hCard]

def ReferenceEstimate : Prop :=
  ∃ κ ρ η C : ℝ, 0 < ρ ∧ ρ ≤ κ ∧ κ ≤ 1 / 4 ∧ 0 < η ∧ 0 < C ∧
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ ν m u v r g : ℕ → ℝ,
      SieveBlock (scale X) κ (ρ / 8) ν m u v ∧
      (∀ q, 0 ≤ r q) ∧ (∀ q ∈ Ioc (scale X) (2 * scale X), r q ≤ (scale X : ℝ) ^ (ρ / 8)) ∧
      (∀ q, q ∉ Ioc (scale X) (2 * scale X) → r q = 0) ∧
      (∀ q, g q ≠ 0 → q ∈ endpoints (scale X)) ∧
      FourierBound (Ioc (scale X) (2 * scale X)) (fun q => r q - g q) ((scale X : ℝ) ^ (1 - ρ)) ∧
      ((lowReferenceTargets X ρ m v r).card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

/-- The reference low-value bound and the right Fourier estimate imply the frozen task. -/
theorem frozen_statement_of_reference_estimate (h : ReferenceEstimate) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
        ¬∃ p ∈ range (n + 1), (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
          (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2)).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, ρ, η, C, hρ, hρκ, hκ, hη, hC, X₀, hModel⟩ := h
  let δ := min (3 * ρ / 4) η
  have hδρ : δ ≤ 3 * ρ / 4 := min_le_left _ _
  have hδη : δ ≤ η := min_le_right _ _
  refine ⟨δ, C + 4, lt_min (by positivity) hη, by linarith only [hδρ, hρκ, hκ], by positivity,
    max X₀ 20, ?_⟩
  intro X hX
  have h20 := (le_max_right X₀ 20).trans hX
  obtain ⟨ν, m, u, v, r, g, hb, hr, hrPoint, hrOut, hg, hFourier, hLow⟩ :=
    hModel X ((le_max_left _ _).trans hX)
  have hOne : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hPowη := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left hδη 1)) hC.le
  have hPowρ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left hδρ 1)) (by norm_num : (0 : ℝ) ≤ 4)
  change ((failures X).card : ℝ) ≤ _
  linarith only [failures_le_low_reference_add_power h20 hρκ hκ hb hr hrPoint hrOut hg hFourier,
    hLow, hPowη, hPowρ]

end
end ChenRightReferenceTransfer
