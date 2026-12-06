import Chen39HardCentralCount
import Chen39HardCentralScale

namespace Chen39CentralLowerTailRefuted

open Filter Finset Chen39HardCentralCount Chen39HardCentralScale Chen39MiddleCofactor
open scoped Classical

theorem eventually_hardWindow_subset_lowCentral {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (z : ℕ → ℕ) :
    ∀ᶠ X : ℕ in atTop, hardWindow X ⊆ lowCentral X (z X) β ε := by
  filter_upwards [eventually_hard_central_small hβ hε] with X hSmall
  intro n hn
  obtain ⟨hnWindow, hnFive⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnWindow, hSmall n hnWindow hnFive (z X)⟩

theorem eventually_lowCentral_card_linear {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (z : ℕ → ℕ) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / 120 ≤ ((lowCentral X (z X) β ε).card : ℝ) := by
  filter_upwards [eventually_hardWindow_subset_lowCentral hβ hε z, eventually_ge_atTop (240 : ℕ)]
    with X hSub hX
  exact (hard_window_card_lower hX).trans (Nat.cast_le.mpr (card_le_card hSub))

/-- The original fixed-threshold power-saving premise fails on a linear
fraction of the original target window, for every choice of the row cutoff. -/
theorem not_centralLowerTail {β ε : ℝ} {z : ℕ → ℕ}
    (hβ : 0 < β) (hε : 0 < ε) : ¬ CentralLowerTail z β ε := by
  rintro ⟨δ, C, hδ, _, _, T, hT⟩
  have hSmall := eventually_power_bound_lt_linear (C := C) (δ := δ) (c := 1 / 120) hδ
    (by norm_num : (0 : ℝ) < 1 / 120)
  obtain ⟨X, hX, hLin, hPow⟩ :=
    ((eventually_ge_atTop T).and ((eventually_lowCentral_card_linear hβ hε z).and hSmall)).exists
  rw [show (1 / 120 : ℝ) * (X : ℝ) = (X : ℝ) / 120 by ring] at hPow
  exact (not_lt_of_ge (hLin.trans (hT X hX))) hPow

#print axioms eventually_lowCentral_card_linear
#print axioms not_centralLowerTail

end Chen39CentralLowerTailRefuted
