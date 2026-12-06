import ChenSeventeenProgressions
import ChenAdmissibleResidueLift

namespace ChenSeventeenAllAdmissible

open Chen39NextPositive ChenSeventeenProgressions Filter
open scoped Classical Topology

open private ChenSeventeenProgressions.scaleLog_le_five_log from ChenSeventeenProgressions

/-- Every fixed twin-admissible class for the shared prime gives the logarithmic
lower bound on right-half-window hits in the corresponding class for `n`. -/
theorem admissible_hits_log_two {d a : ℕ} (hd : 0 < d) (ha : a < d)
    (hadm : (a * (a + 2)).Coprime d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((seventeenHits N d ((a + 17) % d)).card : ℝ) := by
  obtain ⟨A, hA, hAd, hA6, hAcop⟩ :=
    ChenAdmissibleResidueLift.exists_lift_mod_six hd ha hadm
  obtain ⟨c, hc, N₀, hCount⟩ := seventeen_hits_log_two
    (Nat.lcm_pos hd (by decide)) (Nat.dvd_lcm_right d 6) hA hA6 hAcop
  refine ⟨c, hc, N₀, fun N hN => (hCount N hN).trans ?_⟩
  have hsubset : seventeenHits N (d.lcm 6) ((A + 17) % d.lcm 6) ⊆
      seventeenHits N d ((a + 17) % d) := by
    intro n hn
    unfold seventeenHits at hn ⊢
    obtain ⟨hWindow, hnD, hn6, hwitness⟩ := Finset.mem_filter.mp hn
    have hnA : n ≡ A + 17 [MOD d.lcm 6] := hnD
    have hAa : A ≡ a [MOD d] := by
      change A % d = a % d
      rw [hAd, Nat.mod_eq_of_lt ha]
    have hnMod : n ≡ a + 17 [MOD d] :=
      (hnA.of_dvd (Nat.dvd_lcm_left d 6)).trans (hAa.add_right 17)
    exact Finset.mem_filter.mpr ⟨hWindow, hnMod, hn6, hwitness⟩
  exact_mod_cast Finset.card_le_card hsubset

theorem admissible_hits_log_sq {d a : ℕ} (hd : 0 < d) (ha : a < d)
    (hadm : (a * (a + 2)).Coprime d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / Real.log (N : ℝ) ^ 2 ≤ ((seventeenHits N d ((a + 17) % d)).card : ℝ) := by
  obtain ⟨c, hc, N₀, hCount⟩ := admissible_hits_log_two hd ha hadm
  refine ⟨c / 25, by positivity, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop N₀, hLog.eventually_ge_atTop 1] with N hN hLogN
  have hLp : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hLogN
  have h25 : scaleLog N ^ 2 ≤ 25 * Real.log (N : ℝ) ^ 2 := by
    calc
      _ ≤ (5 * Real.log (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (scale_log_pos N).le
          (ChenSeventeenProgressions.scaleLog_le_five_log hLogN) 2
      _ = _ := by ring
  calc
    _ = c * (N : ℝ) / (25 * Real.log (N : ℝ) ^ 2) := by field_simp [hLp.ne']
    _ ≤ c * (N : ℝ) / scaleLog N ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (scale_log_pos N)) h25
    _ ≤ _ := hCount N hN

end ChenSeventeenAllAdmissible
