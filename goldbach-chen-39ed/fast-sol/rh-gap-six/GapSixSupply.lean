import Mathlib

namespace Chen39GRHAudit

open Finset Filter

/-- The unrestricted initial-segment count of prime pairs of difference six. -/
def gapSixCount (X : ℕ) : ℕ :=
  ((range (X + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (q + 6))).card

/-- The normalized right-endpoint supply in the ordinary-prime cut `7b96dda…`. -/
noncomputable def normalizedSupply (n : ℕ) : ℝ :=
  (((range (n + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (q + 6) ∧
    Nat.Coprime (n - q) 6)).card : ℝ) * Real.log (n + 2 : ℝ) ^ 3 / (n + 1 : ℝ)

/-- The literal `supply` hypothesis of `Cut7b96dda1d95004bda32283b1`. -/
def OrdinaryCutSupply : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ,
    ∀ X H : ℕ, T ≤ X → H ≤ X → (X : ℝ) ^ (7 / 120 + ε) ≤ (H : ℝ) →
      (X : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) →
      (((Icc (X - H) X).filter (fun n => Even n ∧ normalizedSupply n < 1)).card : ℝ) ≤
        C * (H : ℝ) / (1 + Real.log (X : ℝ)) ^ A

/-- The cut's separate supply premise alone forces a large count of fixed-gap prime pairs.
Only the full window specialization `H = X` with `ε = 1/4` and `A = 1` is used. -/
theorem ordinary_cut_supply_forces_prime_pairs (h : OrdinaryCutSupply) :
    ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      2 * (Y : ℝ) + 1 ≤ (gapSixCount (4 * Y) : ℝ) * Real.log (4 * (Y : ℝ) + 2) ^ 3 := by
  classical
  obtain ⟨C, hC, T, h⟩ := h (1 / 4) (by norm_num) 1
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨U, hU⟩ := eventually_atTop.1 (hLog.eventually_ge_atTop (4 * C))
  refine ⟨max 1 (max T U), ?_⟩
  intro Y hY
  let X := 4 * Y
  have hY₁ : 1 ≤ Y := (le_max_left _ _).trans hY
  have hT : T ≤ X := by dsimp [X]; omega
  have hU' : U ≤ X := by dsimp [X]; omega
  have hX₁ : (1 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (show 1 ≤ X by dsimp [X]; omega)
  have hx (s : ℝ) (hs : s ≤ 1) : (X : ℝ) ^ s ≤ (X : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hX₁ hs
  let bad := (Icc 0 X).filter (fun n => Even n ∧ normalizedSupply n < 1)
  have hbad := h X X hT le_rfl (hx _ (by norm_num)) (hx _ (by norm_num))
  have hLogX : 4 * C ≤ Real.log (X : ℝ) := hU X hU'
  have hDen : 0 < 1 + Real.log (X : ℝ) := by linarith
  have hbad' : (bad.card : ℝ) ≤ Y := by
    have hquot : C * (X : ℝ) / (1 + Real.log (X : ℝ)) ≤ (Y : ℝ) := by
      apply (div_le_iff₀ hDen).mpr
      have hmul := mul_le_mul_of_nonneg_right (show 4 * C ≤ 1 + Real.log (X : ℝ) by linarith)
        (Nat.cast_nonneg Y)
      calc
        C * (X : ℝ) = (4 * C) * (Y : ℝ) := by
          dsimp [X]
          push_cast
          ring
        _ ≤ (Y : ℝ) * (1 + Real.log (X : ℝ)) := by simpa [mul_comm] using hmul
    exact (by simpa [bad] using hbad : (bad.card : ℝ) ≤ _).trans hquot
  have hgood : ∃ n : ℕ, 2 * Y ≤ n ∧ n ≤ X ∧ 1 ≤ normalizedSupply n := by
    by_contra! hnone
    let evens := (range (Y + 1)).image (fun j => 2 * (Y + j))
    have hevCard : evens.card = Y + 1 := by
      dsimp [evens]
      rw [card_image_of_injective, card_range]
      intro a b hab
      change 2 * (Y + a) = 2 * (Y + b) at hab
      omega
    have hsub : evens ⊆ bad := by
      intro n hn
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
      have hj' := mem_range.mp hj
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨Nat.zero_le _, by dsimp [X]; omega⟩, ?_, ?_⟩
      · exact ⟨Y + j, by omega⟩
      · exact hnone _ (by omega) (by dsimp [X]; omega)
    have hle : Y + 1 ≤ bad.card := hevCard ▸ card_le_card hsub
    exact (by omega : ¬ bad.card ≤ Y) (by exact_mod_cast hbad')
  obtain ⟨n, hn₀, hn₁, hs⟩ := hgood
  have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hs
  have hN : ((range (n + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (q + 6) ∧
      Nat.Coprime (n - q) 6)).card ≤ gapSixCount X := by
    apply card_le_card
    intro q hq
    obtain ⟨hq, hq₁, hq₂, _⟩ := mem_filter.mp hq
    have hq' := mem_range.mp hq
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hq₁, hq₂⟩
  have hnR : 2 * (Y : ℝ) ≤ n := by exact_mod_cast hn₀
  have hXR : (n : ℝ) + 2 ≤ 4 * (Y : ℝ) + 2 := by exact_mod_cast (Nat.add_le_add_right hn₁ 2)
  have hLog0 : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hLogLe := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) + 2) hXR
  calc
    2 * (Y : ℝ) + 1 ≤ (n : ℝ) + 1 := by linarith only [hnR]
    _ ≤ (((range (n + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (q + 6) ∧
        Nat.Coprime (n - q) 6)).card : ℝ) * Real.log (n + 2 : ℝ) ^ 3 := by
      simpa [normalizedSupply] using hm
    _ ≤ (gapSixCount (4 * Y) : ℝ) * Real.log (4 * (Y : ℝ) + 2) ^ 3 := by
      exact mul_le_mul (by exact_mod_cast hN) (pow_le_pow_left₀ hLog0 hLogLe 3)
        (by positivity) (by positivity)

end Chen39GRHAudit

#print axioms Chen39GRHAudit.ordinary_cut_supply_forces_prime_pairs
