import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Squarefree

namespace ChenForcedFiveLambdaTwo

open Finset ArithmeticFunction
open scoped Classical

noncomputable def lambdaTwo (t : ℕ) : ℝ :=
  vonMangoldt t * Real.log (t : ℝ) +
    ∑ ab ∈ t.divisorsAntidiagonal, vonMangoldt ab.1 * vonMangoldt ab.2

private theorem prime_of_squarefree_mangoldt {t : ℕ} (hs : Squarefree t)
    (h : vonMangoldt t ≠ 0) : t.Prime :=
  Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, vonMangoldt_ne_zero_iff.mp h⟩

/-- On the forced-five row the right weight is an exact cofactor Mangoldt
weight. The only nonzero ordered divisor pairs are `(5,u)` and `(u,5)`. -/
theorem lambdaTwo_five_mul {u : ℕ} (hu : 1 < u) (hs : Squarefree (5 * u)) :
    lambdaTwo (5 * u) = 2 * Real.log 5 * vonMangoldt u := by
  have hU5 : u ≠ 5 := by
    intro h
    subst u
    exact (Nat.squarefree_iff_prime_squarefree.mp hs 5 (by decide)) (dvd_refl _)
  have hFive : Nat.Prime 5 := by decide
  have ht0 : 5 * u ≠ 0 := by omega
  have htNot : ¬ (5 * u).Prime := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd 5 (dvd_mul_right 5 u) with h | h <;> omega
  have hMangoldt : vonMangoldt (5 * u) = 0 := by
    by_contra h
    exact htNot (prime_of_squarefree_mangoldt hs h)
  let pairs : Finset (ℕ × ℕ) := {(5, u), (u, 5)}
  let f (ab : ℕ × ℕ) := vonMangoldt ab.1 * vonMangoldt ab.2
  have hPairs : pairs ⊆ (5 * u).divisorsAntidiagonal := by
    intro ab hab
    simp only [pairs, mem_insert, mem_singleton] at hab
    rcases hab with rfl | rfl
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, ht0⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨mul_comm u 5, ht0⟩
  have hOther (ab : ℕ × ℕ) (hab : ab ∈ (5 * u).divisorsAntidiagonal) (h : ab ∉ pairs) : f ab = 0 := by
    obtain ⟨a, b⟩ := ab
    obtain ⟨he, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    change a * b = 5 * u at he
    change vonMangoldt a * vonMangoldt b = 0
    by_contra hne
    have hfa := hs.squarefree_of_dvd (he ▸ dvd_mul_right a b)
    have hfb := hs.squarefree_of_dvd (he ▸ dvd_mul_left b a)
    have ha := prime_of_squarefree_mangoldt hfa (left_ne_zero_of_mul hne)
    have hb := prime_of_squarefree_mangoldt hfb (right_ne_zero_of_mul hne)
    have hD : 5 ∣ a * b := he.symm ▸ dvd_mul_right 5 u
    rcases hFive.dvd_mul.mp hD with hD | hD
    · have ha5 : a = 5 := (ha.eq_one_or_self_of_dvd 5 hD).resolve_left (by decide) |>.symm
      have hbu : b = u := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by simpa only [ha5] using he)
      exact h (by simp [pairs, ha5, hbu])
    · have hb5 : b = 5 := (hb.eq_one_or_self_of_dvd 5 hD).resolve_left (by decide) |>.symm
      have hau : a = u := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by simpa only [hb5, mul_comm a 5] using he)
      exact h (by simp [pairs, hau, hb5])
  have hDistinct : ((5, u) : ℕ × ℕ) ∉ ({(u, 5)} : Finset (ℕ × ℕ)) := by
    intro h
    exact hU5 (congrArg Prod.snd (mem_singleton.mp h))
  unfold lambdaTwo
  rw [hMangoldt, zero_mul, zero_add]
  change ∑ ab ∈ (5 * u).divisorsAntidiagonal, f ab = _
  rw [← sum_subset hPairs hOther, show pairs = insert (5, u) {(u, 5)} from rfl,
    sum_insert hDistinct, sum_singleton]
  simp only [f, vonMangoldt_apply_prime hFive, Nat.cast_ofNat]
  ring

theorem lambdaTwo_right_of_forced_five {q : ℕ} (hq : 2 < q) (h5 : 5 ∣ q + 8)
    (hs : Squarefree (q + 8)) :
    lambdaTwo (q + 8) = 2 * Real.log 5 * vonMangoldt ((q + 8) / 5) := by
  have he := Nat.mul_div_cancel' h5
  have hu : 1 < (q + 8) / 5 := by omega
  calc
    _ = lambdaTwo (5 * ((q + 8) / 5)) := congrArg lambdaTwo he.symm
    _ = _ := lambdaTwo_five_mul hu (he.symm ▸ hs)

/-- In both hard target residues the right row is forced by the anchors and
the `q+6` condition, independently of the chosen CRT representatives. -/
theorem forced_five_of_clean_neighbours {n p q : ℕ} (hsum : p + q = n)
    (hn : n % 5 = 1 ∨ n % 5 = 4) (hp : ¬ 5 ∣ p) (hp₂ : ¬ 5 ∣ p + 2)
    (hq : ¬ 5 ∣ q) (hq₂ : ¬ 5 ∣ q + 2) (hq₆ : ¬ 5 ∣ q + 6) : 5 ∣ q + 8 := by
  have ha : p % 5 ≠ 0 := fun h => hp (Nat.dvd_of_mod_eq_zero h)
  have hb : (p + 2) % 5 ≠ 0 := fun h => hp₂ (Nat.dvd_of_mod_eq_zero h)
  have hc : q % 5 ≠ 0 := fun h => hq (Nat.dvd_of_mod_eq_zero h)
  have hd : (q + 2) % 5 ≠ 0 := fun h => hq₂ (Nat.dvd_of_mod_eq_zero h)
  have he : (q + 6) % 5 ≠ 0 := fun h => hq₆ (Nat.dvd_of_mod_eq_zero h)
  have hf : n % 5 = (p % 5 + q % 5) % 5 := by rw [← hsum, Nat.add_mod]
  rcases hn with hn | hn <;> omega

theorem forced_five_prime_cofactor {q : ℕ} (hq : 2 < q) (h5 : 5 ∣ q + 8)
    (hs : Squarefree (q + 8)) (hw : lambdaTwo (q + 8) ≠ 0) : ((q + 8) / 5).Prime := by
  rw [lambdaTwo_right_of_forced_five hq h5 hs] at hw
  exact prime_of_squarefree_mangoldt (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd h5)) (right_ne_zero_of_mul hw)

/-- The exact joint sum on a squarefree forced-five family. -/
theorem forced_five_joint_mass (S : Finset ℕ) (anchorWeight : ℕ → ℝ)
    (hS : ∀ q ∈ S, 2 < q ∧ 5 ∣ q + 8 ∧ Squarefree (q + 8)) :
    (∑ q ∈ S, anchorWeight q * lambdaTwo (q + 6) * lambdaTwo (q + 8)) =
      (2 * Real.log 5) * ∑ q ∈ S, anchorWeight q * lambdaTwo (q + 6) * vonMangoldt ((q + 8) / 5) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hLarge, hFive, hSquare⟩ := hS q hq
  rw [lambdaTwo_right_of_forced_five hLarge hFive hSquare]
  ring

end ChenForcedFiveLambdaTwo
