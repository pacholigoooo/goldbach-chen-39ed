import ChenPowerRows
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Chen39HardCentralCount

open Finset Filter
open scoped Classical Topology

def hardWindow (X : ℕ) : Finset ℕ :=
  (ChenPowerRows.window X).filter (fun n => n % 5 = 1 ∨ n % 5 = 4)

/-- Use the single progression `4 mod 30` in the original half window. -/
theorem mod_thirty_four_card_lower {X : ℕ} (hX : 240 ≤ X) :
    (X : ℝ) / 120 ≤ (((ChenPowerRows.window X).filter (fun n => n % 30 = 4)).card : ℝ) := by
  let A := X + X / 2
  let K := X / 60 - 1
  let f (k : ℕ) := 30 * (A / 30 + k + 1) + 4
  have hInj : Function.Injective f := by
    intro a b h
    dsimp only [f] at h
    omega
  have hMap : (range K).image f ⊆ (ChenPowerRows.window X).filter (fun n => n % 30 = 4) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    have hk' := mem_range.mp hk
    have hlo : X + X / 2 + 1 ≤ f k := by dsimp only [f, A]; omega
    have hhi : f k ≤ 2 * X := by
      dsimp only [f, A]
      dsimp only [K] at hk'
      omega
    have hSix : f k % 6 = 4 := by dsimp only [f]; omega
    have hThirty : f k % 30 = 4 := by dsimp only [f]; omega
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo, hhi⟩, hSix⟩, hThirty⟩
  have hCard := card_le_card hMap
  rw [card_image_of_injective _ hInj, card_range] at hCard
  have hK : X ≤ 120 * K := by dsimp only [K]; omega
  have hKR : (X : ℝ) ≤ 120 * (K : ℝ) := by exact_mod_cast hK
  exact ((div_le_iff₀ (by norm_num : (0 : ℝ) < 120)).mpr
    (by linarith only [hKR] : (X : ℝ) ≤ (K : ℝ) * 120)).trans (Nat.cast_le.mpr hCard)

theorem hard_window_card_lower {X : ℕ} (hX : 240 ≤ X) :
    (X : ℝ) / 120 ≤ ((hardWindow X).card : ℝ) := by
  have hSub : (ChenPowerRows.window X).filter (fun n => n % 30 = 4) ⊆ hardWindow X := by
    intro n hn
    obtain ⟨hWin, hThirty⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hWin, Or.inr (by omega)⟩
  exact (mod_thirty_four_card_lower hX).trans (Nat.cast_le.mpr (card_le_card hSub))

theorem hard_window_sdiff_card_lower {X : ℕ} (hX : 240 ≤ X) (B : Finset ℕ)
    (hB : (B.card : ℝ) ≤ (X : ℝ) / 240) :
    (X : ℝ) / 240 ≤ (((hardWindow X) \ B).card : ℝ) := by
  have hInter : (B ∩ hardWindow X).card ≤ B.card := card_le_card inter_subset_left
  have hNat : (hardWindow X).card ≤ ((hardWindow X) \ B).card + B.card := by
    rw [card_sdiff]
    omega
  have hCard : ((hardWindow X).card : ℝ) ≤ (((hardWindow X) \ B).card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast hNat
  linarith only [hard_window_card_lower hX, hB, hCard]

theorem eventually_power_bound_lt_linear {C δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, C * (X : ℝ) ^ (1 - δ) < c * (X : ℝ) := by
  have hPow := (tendsto_rpow_neg_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hScaled : Tendsto (fun X : ℕ => C * (X : ℝ) ^ (-δ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, mul_zero] using hPow.const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℕ), hScaled.eventually_lt_const hc] with X hX hSmall
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    C * (X : ℝ) ^ (1 - δ) = C * ((X : ℝ) ^ (-δ) * (X : ℝ) ^ (1 : ℝ)) := by
      rw [← Real.rpow_add hx, show -δ + 1 = 1 - δ by ring]
    _ = (C * (X : ℝ) ^ (-δ)) * (X : ℝ) := by rw [Real.rpow_one, mul_assoc]
    _ < _ := mul_lt_mul_of_pos_right hSmall hx

/-- Any eventually linear subset rules out a uniform power-saving bound for
a family that eventually contains it. -/
theorem not_power_saving_cover_of_linear {A E : ℕ → Finset ℕ} {c : ℝ} (hc : 0 < c)
    (hLinear : ∀ᶠ X : ℕ in atTop, c * (X : ℝ) ≤ ((A X).card : ℝ))
    (hCover : ∀ᶠ X : ℕ in atTop, A X ⊆ E X) :
    ¬ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ᶠ X : ℕ in atTop, ((E X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
  rintro ⟨C, δ, _, hδ, hUpper⟩
  have hFalse : ∀ᶠ X : ℕ in atTop, False := by
    filter_upwards [hLinear, hCover, hUpper, eventually_power_bound_lt_linear hδ hc]
      with X hA hAE hE hSmall
    exact hSmall.not_ge (hA.trans ((Nat.cast_le.mpr (card_le_card hAE)).trans hE))
  exact hFalse.exists.elim (fun _ h => h)

theorem not_power_saving_cover_of_hard_window {B E : ℕ → Finset ℕ}
    (hBad : ∀ᶠ X : ℕ in atTop, ((B X).card : ℝ) ≤ (X : ℝ) / 240)
    (hCover : ∀ᶠ X : ℕ in atTop, hardWindow X \ B X ⊆ E X) :
    ¬ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ᶠ X : ℕ in atTop, ((E X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
  refine not_power_saving_cover_of_linear (A := fun X => hardWindow X \ B X)
    (c := 1 / 240) (by norm_num) ?_ hCover
  filter_upwards [eventually_ge_atTop (240 : ℕ), hBad] with X hX hBX
  rw [show (1 / 240 : ℝ) * (X : ℝ) = (X : ℝ) / 240 by ring]
  exact hard_window_sdiff_card_lower hX (B X) hBX

/-- Apply the counting bridge to the failures of any fixed notion of central
success in the original target window. -/
theorem not_power_saving_center_failures_of_hard_window {P : ℕ → ℕ → Prop} {B : ℕ → Finset ℕ}
    (hBad : ∀ᶠ X : ℕ in atTop, ((B X).card : ℝ) ≤ (X : ℝ) / 240)
    (hFail : ∀ᶠ X : ℕ in atTop, ∀ n ∈ hardWindow X \ B X, ¬ P X n) :
    ¬ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
      (((ChenPowerRows.window X).filter (fun n => ¬ P X n)).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
  refine not_power_saving_cover_of_hard_window (B := B) hBad ?_
  filter_upwards [hFail] with X hX n hn
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hn).1).1, hX n hn⟩

#print axioms mod_thirty_four_card_lower
#print axioms hard_window_card_lower
#print axioms hard_window_sdiff_card_lower
#print axioms eventually_power_bound_lt_linear
#print axioms not_power_saving_cover_of_linear
#print axioms not_power_saving_cover_of_hard_window
#print axioms not_power_saving_center_failures_of_hard_window

end Chen39HardCentralCount
