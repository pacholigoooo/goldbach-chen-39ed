import ChenRightWindowLogTwo
import ChenTrillionPair

/-!
A fixed genuine Chen pair gives a family of targets for which its first endpoint
is the least possible right summand. A factorial congruence excludes all of the
smaller right summands at once.
-/

namespace ChenLeastRightEndpoint

open Finset Filter ChenSquareSample ChenRightWindowLogTwo ChenRightWindowLogTwo.Fixed
open scoped Classical Topology
open private ChenRightWindowLogTwo.prime_pair_mod_six from ChenRightWindowLogTwo

def WitnessAt (n q : ℕ) : Prop :=
  ∃ p : ℕ, p + q = n ∧ IsChen p ∧ IsChen q ∧ IsChen (q + 6)

noncomputable def leastHits (X q : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ WitnessAt n q ∧
    ∀ s < q, ¬ WitnessAt n s)

/-- The congruence n = q-1 modulo q! makes any smaller candidate left summand composite. -/
theorem no_smaller_right {n q : ℕ} (hN : 2 * q < n) (hn : n % 6 = 4) (hq : q % 6 = 5)
    (hrow : n ≡ q - 1 [MOD q.factorial]) :
    ∀ s < q, ¬ WitnessAt n s := by
  intro s hs hrep
  obtain ⟨p, hsum, hp, hsChen, hsSix⟩ := hrep
  have hs₂ : s ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 8) hsSix.1
  have hs₃ : s ≠ 3 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 9) hsSix.1
  have hsBig : 3 < s := by have := hsChen.1.two_le; omega
  have hpBig : q < p := by omega
  have hsMod := (ChenRightWindowLogTwo.prime_pair_mod_six hsum hn hp.1 hsChen.1 (by omega) hsBig).2
  let k := q - 1 - s
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkRange : k ≤ q := by dsimp [k]; omega
  have hkDiv : k ∣ q.factorial := Nat.dvd_factorial (by omega) hkRange
  have hkSum : k + s = q - 1 := by dsimp [k]; omega
  have he : p + s ≡ k + s [MOD k] := by rw [hsum, hkSum]; exact hrow.of_dvd hkDiv
  have hpZero := (Nat.ModEq.add_right_cancel' s he).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl k))
  have hd := Nat.modEq_zero_iff_dvd.mp hpZero
  exact Nat.not_prime_of_dvd_of_lt hd hk (by omega) hp.1

private theorem fixed_class_count {q d a : ℕ} (hd : 0 < d) (h6d : 6 ∣ d) (ha : a < d)
    (ha6 : a % 6 = 5) (hcop : (a * (a + 2)).Coprime d)
    (hq6 : q % 6 = 5) (hq : IsChen q) (hq' : IsChen (q + 6)) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  obtain ⟨θ, K, ht, _, hK, X₁, hCount⟩ := ChenRightWindowLogTwo.Uniform.genuine_covered_rows q
  have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨K / (25 * (d : ℝ) ^ 2), by positivity, eventually_atTop.mp ?_⟩
  have hPower := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop X₁, eventually_ge_atTop 1, hPower.eventually_ge_atTop (d : ℝ),
    hLog.eventually_ge_atTop 1] with X hX hOne hdX hLX
  change 1 ≤ Real.log (X : ℝ) at hLX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx₁ : 1 ≤ (X : ℝ) := by exact_mod_cast hOne
  have hLpos := zero_lt_one.trans_le hLX
  have hLogBound : scaleLog X ≤ 5 * Real.log (X : ℝ) := by
    have h := Real.log_le_log (show 0 < 3 * (X : ℝ) + 1 by positivity)
      (show 3 * (X : ℝ) + 1 ≤ 4 * (X : ℝ) by linarith)
    rw [Real.log_mul (by norm_num) hx.ne'] at h
    unfold scaleLog
    push_cast
    linarith only [h, hLX, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hSq := pow_le_pow_left₀ (scale_log_pos X).le hLogBound 2
  calc
    _ = K * (X : ℝ) / ((d : ℝ) ^ 2 * (5 * Real.log (X : ℝ)) ^ 2) := by
      field_simp [hdR.ne', hLpos.ne']
      ring
    _ ≤ K * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (sq_pos_of_pos hdR) (sq_pos_of_pos (scale_log_pos X)))
        (mul_le_mul_of_nonneg_left hSq (sq_nonneg _))
    _ ≤ _ := hCount X hX d a q hd h6d hdX ha ha6 hcop (le_refl _) hq6 hq hq'

/-- For a given true right pair the lower bound holds in every sufficiently large original
window, even when only targets having q as their very least right summand are counted. -/
theorem least_right_log_sq {q : ℕ} (hqMod : q % 6 = 5) (hq : IsChen q) (hqSix : IsChen (q + 6)) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((leastHits X q).card : ℝ) := by
  let D := q.factorial
  let a := D - 1
  have hD : 0 < D := Nat.factorial_pos q
  have hqD : q ≤ D := Nat.self_le_factorial q
  have h6D : 6 ∣ D := Nat.factorial_dvd_factorial (show 3 ≤ q by omega)
  have ha6 : a % 6 = 5 := by dsimp [a]; have := Nat.mod_eq_zero_of_dvd h6D; omega
  have hcop : (a * (a + 2)).Coprime D := by
    have hfirst : a.Coprime (a + 1) := by simp
    have hNext : a + 1 = D := by dsimp [a]; omega
    have hsecond : (D + 1).Coprime D := by simp
    rw [hNext] at hfirst
    rw [Nat.coprime_mul_iff_left, show a + 2 = D + 1 by omega]
    exact ⟨hfirst, hsecond⟩
  have hrow : (a + q) % D = (q - 1) % D := by
    rw [show a + q = q - 1 + D by dsimp [a]; omega]
    simp
  have ha : a < D := by dsimp [a]; omega
  obtain ⟨c, hc, X₀, hcount⟩ := fixed_class_count hD h6D ha ha6 hcop hqMod hq hqSix
  rw [hrow] at hcount
  refine ⟨c, hc, max X₀ (2 * q), ?_⟩
  intro X hX
  have hLarge := (le_max_right X₀ (2 * q)).trans hX
  have hsub : fixedRightHits X D ((q - 1) % D) q ⊆ leastHits X q := by
    intro n hn
    obtain ⟨hwin, hnD, h6, hwitness⟩ := mem_filter.mp hn
    have hl := (mem_Icc.mp hwin).1
    have hCong : n ≡ q - 1 [MOD q.factorial] := hnD
    exact mem_filter.mpr ⟨hwin, h6, hwitness, no_smaller_right (by omega) h6 hqMod hCong⟩
  exact (hcount X ((le_max_left _ _).trans hX)).trans (Nat.cast_le.mpr (card_le_card hsub))

/-- Different least right endpoints give disjoint families of targets. -/
theorem least_hits_disjoint {X q s : ℕ} (hs : q ≠ s) : Disjoint (leastHits X q) (leastHits X s) := by
  apply Finset.disjoint_left.mpr
  intro n hq hsr
  obtain ⟨_, _, hqw, hqMin⟩ := mem_filter.mp hq
  obtain ⟨_, _, hsw, hsMin⟩ := mem_filter.mp hsr
  rcases lt_or_gt_of_ne hs with h | h
  · exact hsMin q h hqw
  · exact hqMin s h hsw

/-- In every sufficiently large original window, many targets have this particular
trillion-scale right endpoint as the least right endpoint of any genuine representation. -/
theorem trillion_minimum :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((leastHits X 1000000123691).card : ℝ) := by
  obtain ⟨h₀, h₂, h₆, h₈⟩ := ChenTrillionPair.four_primes
  have of_primes {p : ℕ} (hp : p.Prime) (hp₂ : (p + 2).Prime) : IsChen p := by
    refine ⟨hp, ?_⟩
    rw [Nat.primeFactorsList_prime hp₂]
    simp
  exact least_right_log_sq (by decide) (of_primes h₀ h₂) (of_primes h₆ h₈)

theorem hits_require_more_than_a_trillion :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤
        (((Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
          WitnessAt n 1000000123691 ∧ ∀ s ≤ 1000000000000, ¬ WitnessAt n s)).card : ℝ) := by
  obtain ⟨c, hc, X₀, h⟩ := trillion_minimum
  refine ⟨c, hc, X₀, fun X hX => (h X hX).trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro n hn
  obtain ⟨hWin, h6, hPair, hFirst⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hWin, h6, hPair, fun s hs => hFirst s (by omega)⟩

end ChenLeastRightEndpoint
