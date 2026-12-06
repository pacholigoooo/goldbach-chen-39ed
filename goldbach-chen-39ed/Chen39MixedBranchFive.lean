import Chen39FastBPrimeOverlap

/-! The local factor at five for repetitions across the two hard branches. -/
namespace Chen39MixedBranchFive

open Finset Chen39FastBPrimeOverlap Chen39UniformShiftOverlap
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel ChenSquareSample.BrunCut
open scoped Classical
noncomputable section

theorem mixed_gap {q r : ℕ} (hq : q%30=17) (hr : r%30=23) :
    let δ := max q r - min q r
    2≤δ ∧ 6∣δ ∧ (δ%5=1 ∨ δ%5=4) := by
  rcases le_total q r with h|h
  · simp only [max_eq_right h,min_eq_left h]; omega
  · simp only [max_eq_left h,min_eq_right h]; omega

theorem four_mod_five {δ : ℕ} (hδ : 2≤δ) (h : δ%5=1 ∨ δ%5=4) :
    (fourRoots δ 5).card=4 := by
  apply four_roots_card_of_good hδ
  simp only [collisionProduct,(show Nat.Prime 5 by decide).dvd_mul,not_or]
  omega

/-- Once five enters the sieve, omitting it on a mixed A/B intersection
multiplies the four-root density by five. -/
theorem density_cross {q r : ℕ} (hq : q%30=17) (hr : r%30=23) (z : ℕ) :
    let δ := max q r - min q r
    density (skipFiveRoots δ) z = (if 5≤z then (5:ℝ) else 1)*density (fourRoots δ) z := by
  intro δ
  obtain ⟨hd,_,hm⟩ := mixed_gap hq hr
  have hCard : (fourRoots δ 5).card=4 := four_mod_five hd hm
  have hLocal (p : ℕ) : 1-localMass (skipFiveRoots δ) p =
      (if p=5 then (5:ℝ) else 1)*(1-localMass (fourRoots δ) p) := by
    by_cases h : p=5
    · subst p
      norm_num [localMass,skipFiveRoots,hCard]
    · simp only [localMass,skipFiveRoots,ite_eq_right h,one_mul]
  have hmem : 5∈z.primesLE ↔ 5≤z := by simp [Nat.mem_primesLE,show Nat.Prime 5 by decide]
  unfold density
  rw [Finset.prod_congr rfl (fun p _ => hLocal p),Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' z.primesLE 5 (fun _ => (5:ℝ))]
  simp only [hmem]

#print axioms four_mod_five
#print axioms density_cross

end
end Chen39MixedBranchFive
