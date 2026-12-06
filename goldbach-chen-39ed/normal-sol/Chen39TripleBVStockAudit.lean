import Chen39TripleSwitchBV

namespace Chen39TripleBVStockAudit

open Finset Chen39TripleSwitchBV
open scoped Classical Topology

open Filter in
/-- The PNT relative remainder is uniform at every real endpoint above a
fixed power of the ambient scale. -/
theorem primeCounting_relative_uniform {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, (X : ℝ) ^ η ≤ t →
      |(Nat.primeCounting ⌊t⌋₊ : ℝ) - t / Real.log t| ≤ ε * (t / Real.log t) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Nat.isEquivalent_primeCounting.isLittleO.bound hε)
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hscale := ((tendsto_rpow_atTop hη).comp hcast).eventually_ge_atTop (max T 2)
  filter_upwards [hscale] with X hX
  intro t ht
  have htT := (le_max_left T 2).trans (hX.trans ht)
  have ht2 := (le_max_right T 2).trans (hX.trans ht)
  have ht1 : 1 < t := by linarith
  have hNonneg : 0 ≤ t / Real.log t :=
    div_nonneg (zero_lt_one.trans ht1).le (Real.log_pos ht1).le
  simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hNonneg] using hT t htT

private theorem prime_Ioc_card (a b : ℕ) :
    ((Ioc a b).filter Nat.Prime).card = b.primeCounting - a.primeCounting := by
  rcases le_total b a with hab | hab
  · rw [Ioc_eq_empty_of_le hab, filter_empty, card_empty,
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting hab)]
  have hSub : a.primesLE ⊆ b.primesLE := by
    intro p hp
    obtain ⟨hpA, hpP⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpA.trans hab, hpP⟩
  have hSet : b.primesLE \ a.primesLE = (Ioc a b).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hpB, hpP⟩, hn⟩
      exact ⟨⟨lt_of_not_ge (fun hpA => hn ⟨hpA, hpP⟩), hpB⟩, hpP⟩
    · rintro ⟨⟨hpA, hpB⟩, hpP⟩
      exact ⟨⟨hpB, hpP⟩, fun hn => hpA.not_ge hn.1⟩
  rw [← hSet, card_sdiff_of_subset hSub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

/-- The raw ordered carrier counts genuine primes with the exact two product
endpoints. Natural subtraction automatically gives zero on an empty profile. -/
theorem windowMass_eq_primeCounting (Z Y X L U : ℕ) (hUX : U ≤ X) :
    windowMass (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X) L U (fun _ => True) =
      ∑ r ∈ lowPrimes Z Y, ∑ s ∈ highPrimes Y X,
        (((U / (r * s)).primeCounting -
          (max (Y - 1) (L / (r * s))).primeCounting : ℕ) : ℝ) := by
  unfold windowMass
  rw [sum_product, sum_product]
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  have hPos : 0 < r * s := Nat.mul_pos (mem_filter.mp hr).2.pos (mem_filter.mp hs).2.pos
  let F := (highPrimes Y X).filter (fun v => L < r * s * v ∧ r * s * v ≤ U)
  let a := max (Y - 1) (L / (r * s))
  let b := U / (r * s)
  have hEq : F = (Ioc a b).filter Nat.Prime := by
    ext v
    simp only [F, highPrimes, mem_filter, mem_Icc, mem_Ioc, a, b, max_lt_iff]
    constructor
    · rintro ⟨⟨⟨hvY, _⟩, hvP⟩, hvL, hvU⟩
      have hv0 := hvP.pos
      have hL : L / (r * s) < v :=
        (Nat.div_lt_iff_lt_mul hPos).mpr (by simpa only [mul_comm v] using hvL)
      have hU : v ≤ U / (r * s) :=
        (Nat.le_div_iff_mul_le hPos).mpr (by simpa only [mul_comm v] using hvU)
      exact ⟨⟨⟨by omega, hL⟩, hU⟩, hvP⟩
    · rintro ⟨⟨⟨hvY, hvL⟩, hvU⟩, hvP⟩
      have hL := (Nat.div_lt_iff_lt_mul hPos).mp hvL
      have hU := (Nat.le_div_iff_mul_le hPos).mp hvU
      exact ⟨⟨⟨by omega, (hvU.trans (Nat.div_le_self _ _)).trans hUX⟩, hvP⟩,
        by simpa only [mul_comm v] using hL, by simpa only [mul_comm v] using hU⟩
  have hCount : (F.card : ℝ) = ((b.primeCounting - a.primeCounting : ℕ) : ℝ) := by
    rw [hEq, prime_Ioc_card]
  simp only [value, and_true]
  rw [← sum_filter]
  simpa only [F, a, b, sum_const, nsmul_eq_mul, mul_one] using hCount

/-- The only overcount when dividing the ordered two-high stock by two. -/
noncomputable def diagonalWindowMass (Z Y X L U : ℕ) : ℝ :=
  ∑ x ∈ (lowPrimes Z Y ×ˢ highPrimes Y X) ×ˢ highPrimes Y X,
    if x.1.2 = x.2 ∧ L < value x ∧ value x ≤ U then 1 else 0

theorem diagonal_window_mass_le {Z Y X L U : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    diagonalWindowMass Z Y X L U ≤ (U : ℝ) / (Y - 1 : ℕ) := by
  have hRows :
      diagonalWindowMass Z Y X L U =
        ∑ s ∈ highPrimes Y X, ∑ r ∈ lowPrimes Z Y,
          (if L < r * s * s ∧ r * s * s ≤ U then (1 : ℝ) else 0) := by
    unfold diagonalWindowMass
    rw [sum_product, sum_product, sum_comm]
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro r _
    rw [sum_eq_single s]
    · simp [value]
    · intro v _ hv
      simp [Ne.symm hv]
    · exact fun hn => (hn hs).elim
  have hBound (s : ℕ) (hs : s ∈ highPrimes Y X) :
      (∑ r ∈ lowPrimes Z Y, if L < r * s * s ∧ r * s * s ≤ U then (1 : ℝ) else 0) ≤
        (U : ℝ) / (s : ℝ) ^ 2 := by
    have hs₂ := hY.trans (mem_Icc.mp (mem_filter.mp hs).1).1
    have hs0 : 0 < s * s := Nat.mul_pos (by omega) (by omega)
    let T := (lowPrimes Z Y).filter (fun r => L < r * s * s ∧ r * s * s ≤ U)
    have hSub : T ⊆ Icc 1 (U / (s * s)) := by
      intro r hr
      obtain ⟨hrR, _, hrU⟩ := mem_filter.mp hr
      exact mem_Icc.mpr ⟨(mem_filter.mp hrR).2.pos,
        (Nat.le_div_iff_mul_le hs0).mpr (by simpa only [mul_assoc] using hrU)⟩
    have hC : (T.card : ℝ) ≤ (U / (s * s) : ℕ) := by
      have hc := card_le_card hSub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
      exact_mod_cast hc
    rw [← sum_filter]
    calc
      _ = (T.card : ℝ) := by simp only [T, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((U / (s * s) : ℕ) : ℝ) := hC
      _ ≤ (U : ℝ) / (s : ℝ) ^ 2 := by
        apply (le_div_iff₀ (by positivity : 0 < (s : ℝ) ^ 2)).mpr
        rw [sq, ← Nat.cast_mul]
        exact_mod_cast Nat.div_mul_le_self U (s * s)
  let f (s : ℕ) := (((s - 1 : ℕ) : ℝ))⁻¹
  have hStep (s : ℕ) (hs : s ∈ Icc Y X) :
      (U : ℝ) / (s : ℝ) ^ 2 ≤ (U : ℝ) * (f s - f (s + 1)) := by
    have hs₂ := hY.trans (mem_Icc.mp hs).1
    have hs₁ : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
    have hs₀ := zero_lt_one.trans hs₁
    have he : f s - f (s + 1) = (1 : ℝ) / ((s : ℝ) * ((s : ℝ) - 1)) := by
      dsimp [f]
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      field_simp [hs₀.ne', (sub_pos.mpr hs₁).ne']
      ring
    rw [he, mul_one_div]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg U) (mul_pos hs₀ (sub_pos.mpr hs₁))
    rw [sq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hs₀.le
  rw [hRows]
  calc
    _ ≤ ∑ s ∈ highPrimes Y X, (U : ℝ) / (s : ℝ) ^ 2 := sum_le_sum hBound
    _ ≤ ∑ s ∈ Icc Y X, (U : ℝ) / (s : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ ∑ s ∈ Icc Y X, (U : ℝ) * (f s - f (s + 1)) := sum_le_sum hStep
    _ = (U : ℝ) * (f Y - f (X + 1)) := by
      have hI : Icc Y X = Ico Y (X + 1) := by
        ext n
        simp only [mem_Icc, mem_Ico]
        omega
      rw [hI, ← mul_sum,
        GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.sum_Ico_weight_differences f
          (hYX.trans (Nat.le_succ X))]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (sub_le_self (f Y) (by dsimp [f]; positivity))
        (Nat.cast_nonneg U)

#check Nat.isEquivalent_primeCounting
#check GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens.mertensSecond
#print axioms primeCounting_relative_uniform
#print axioms windowMass_eq_primeCounting
#print axioms diagonal_window_mass_le

end Chen39TripleBVStockAudit
