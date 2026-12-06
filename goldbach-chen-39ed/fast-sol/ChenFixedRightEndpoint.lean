import ChenSeventeenProgressions

namespace ChenFixedRightEndpoint

open Finset Filter ChenSquareSample Chen39NextPositive ChenSeventeenProgressions
open scoped Classical Topology

open private Chen39NextPositive.eventually_scale_ratio_ge from Chen39NextPositive
open private ChenSeventeenProgressions.scaleLog_le_five_log from ChenSeventeenProgressions

/-- The distinct targets in the frozen right-hand window with the fixed endpoints `q` and `q+6`. -/
noncomputable def fixedRightHits (X d r q : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n =>
    n % d = r ∧ n % 6 = 4 ∧
      ∃ p : ℕ, p + q = n ∧ IsChen p ∧ IsChen q ∧ IsChen (q + 6)

/-- A hit gives a witness of the exact form in the frozen task, with `n - p = q`. -/
theorem hit_gives_frozen_witness {X d r q n : ℕ} (h : n ∈ fixedRightHits X d r q) :
    ∃ p ∈ range (n + 1), n - p = q ∧
      (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
      ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
      (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2 := by
  obtain ⟨_, _, _, p, hp, hpChen, hq, hqAddSix⟩ := mem_filter.mp h
  refine ⟨p, mem_range.mpr (by omega), ?_⟩
  rw [show n - p = q by omega]
  exact ⟨rfl, hpChen, hq, hqAddSix⟩

/-- Shifting by `q` can lose at most `q` primes at the upper edge of the window. -/
private theorem card_le_hits_add_q {X d r q D A : ℕ} (hdD : d ∣ D) (h6D : 6 ∣ D)
    (hA : A < D) (hA6 : A % 6 = 5) (hAr : (A + q) % d = r)
    (hq6 : q % 6 = 5) (hq : IsChen q) (hqAddSix : IsChen (q + 6)) :
    (rightClassChens X D A).card ≤ (fixedRightHits X d r q).card + q := by
  let R := rightClassChens X D A
  let kept := R.filter fun p => p + q ≤ 2 * X
  let tail := R.filter fun p => ¬p + q ≤ 2 * X
  have hPart : kept.card + tail.card = R.card :=
    card_filter_add_card_filter_not (s := R) (fun p => p + q ≤ 2 * X)
  have hKept : kept.card ≤ (fixedRightHits X d r q).card := by
    apply card_le_card_of_injOn (fun p : ℕ => p + q)
    · intro p hp
      change p + q ∈ fixedRightHits X d r q
      obtain ⟨hpR, hUpper⟩ := mem_filter.mp hp
      obtain ⟨hWindow, hpChen, hpD⟩ := mem_filter.mp hpR
      have hpA : p ≡ A [MOD D] := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hA] using hpD
      have hp6 : p % 6 = 5 := calc
        _ = A % 6 := hpA.of_dvd h6D
        _ = _ := hA6
      have hResidue : (p + q) % d = r := calc
        _ = (A + q) % d := (hpA.of_dvd hdD).add_right q
        _ = _ := hAr
      have hSix : (p + q) % 6 = 4 := by rw [Nat.add_mod, hp6, hq6]
      have hLower := (mem_Icc.mp hWindow).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hUpper⟩,
        hResidue, hSix, p, rfl, hpChen, hq, hqAddSix⟩
    · intro p _ p' _ hEq
      exact Nat.add_right_cancel hEq
  have hTail : tail.card ≤ q := by
    calc
      _ ≤ (Ioc (2 * X - q) (2 * X)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hpR, hBeyond⟩ := mem_filter.mp hp
        obtain ⟨hLower, hUpper⟩ := mem_Icc.mp (mem_filter.mp hpR).1
        exact mem_Ioc.mpr ⟨by omega, hUpper⟩
      _ ≤ q := by rw [Nat.card_Ioc]; omega
  change R.card ≤ _
  omega

/-- An admissible representative for the shared prime and a fixed Chen pair give a
logarithm-square lower bound for hits in the selected target residue class. -/
theorem fixed_right_log_sq_of_admissible {d r q a : ℕ} (hd : 0 < d)
    (hResidue : (a + q) % d = r) (ha6 : a % 6 = 5) (hcop : (a * (a + 2)).Coprime d)
    (hq6 : q % 6 = 5) (hq : IsChen q) (hqAddSix : IsChen (q + 6)) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((fixedRightHits X d r q).card : ℝ) := by
  let D := d.lcm 6
  let A := a % D
  have hD : 0 < D := Nat.lcm_pos hd (by decide)
  have hdD : d ∣ D := Nat.dvd_lcm_left d 6
  have h6D : 6 ∣ D := Nat.dvd_lcm_right d 6
  have hA : A < D := Nat.mod_lt a hD
  have hAa : A ≡ a [MOD D] := Nat.mod_modEq a D
  have hA6 : A % 6 = 5 := calc
    _ = a % 6 := hAa.of_dvd h6D
    _ = _ := ha6
  have hAr : (A + q) % d = r := calc
    _ = (a + q) % d := (hAa.of_dvd hdD).add_right q
    _ = _ := hResidue
  have haSix : a ≡ 5 [MOD 6] := ha6
  have hcopSix : (a * (a + 2)).Coprime 6 := by
    unfold Nat.Coprime
    rw [(haSix.mul (haSix.add_right 2)).gcd_eq]
    decide
  have hAcop : (A * (A + 2)).Coprime D := by
    unfold Nat.Coprime
    rw [(hAa.mul (hAa.add_right 2)).gcd_eq]
    exact (hcop.mul_right hcopSix).coprime_dvd_right (Nat.lcm_dvd_mul d 6)
  obtain ⟨c, hc, X₀, hCount⟩ := right_chens_log_two hD h6D hA hA6 hAcop
  refine ⟨c / 50, by positivity, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop X₀, hLog.eventually_ge_atTop 1,
    Chen39NextPositive.eventually_scale_ratio_ge 2 hc (2 * (q : ℝ)) (by positivity)]
    with X hX hLogX hMargin
  have hTail : ((rightClassChens X D A).card : ℝ) ≤ ((fixedRightHits X d r q).card : ℝ) + q := by
    exact_mod_cast card_le_hits_add_q (X := X) hdD h6D hA hA6 hAr hq6 hq hqAddSix
  have hHalf : (c * (X : ℝ) / scaleLog X ^ 2) / 2 ≤ ((fixedRightHits X d r q).card : ℝ) := by
    linarith only [hCount X hX, hTail, hMargin]
  have hLogPos : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLogX
  have hDen : scaleLog X ^ 2 ≤ 25 * Real.log (X : ℝ) ^ 2 := by
    calc
      _ ≤ (5 * Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (scale_log_pos X).le (ChenSeventeenProgressions.scaleLog_le_five_log hLogX) 2
      _ = _ := by ring
  calc
    _ = (c / 2) * (X : ℝ) / (25 * Real.log (X : ℝ) ^ 2) := by
      field_simp [hLogPos.ne']
      ring
    _ ≤ (c / 2) * (X : ℝ) / scaleLog X ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (scale_log_pos X)) hDen
    _ = (c * (X : ℝ) / scaleLog X ^ 2) / 2 := by ring
    _ ≤ _ := hHalf

/-- One numerical witness with an admissible shared prime supplies the class for
the lower bound. The same right endpoint `q` is used for every counted target. -/
theorem fixed_right_log_sq_of_witness {d r q : ℕ} (hd : 0 < d) (hr : r < d)
    (hq6 : q % 6 = 5) (hq : IsChen q) (hqAddSix : IsChen (q + 6))
    (hseed : ∃ p₀ n₀ : ℕ, n₀ ≡ r [MOD d] ∧ p₀ + q = n₀ ∧ IsChen p₀ ∧
      p₀ % 6 = 5 ∧ (p₀ * (p₀ + 2)).Coprime d) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((fixedRightHits X d r q).card : ℝ) := by
  obtain ⟨p₀, n₀, hn₀, hsum, _, hp₀6, hcop⟩ := hseed
  have hResidue : (p₀ + q) % d = r := by
    change n₀ % d = r % d at hn₀
    rw [hsum, hn₀, Nat.mod_eq_of_lt hr]
  exact fixed_right_log_sq_of_admissible hd hResidue hp₀6 hcop hq6 hq hqAddSix

/-- The witness `544 = 521 + 23` activates the bound with right endpoint `23`. -/
example : ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    c * (X : ℝ) / Real.log (X : ℝ) ^ 2 ≤ ((fixedRightHits X 630 544 23).card : ℝ) := by
  have chen_of_twin {p : ℕ} (hp : p.Prime) (hp₂ : (p + 2).Prime) : IsChen p := by
    refine ⟨hp, ?_⟩
    rw [Nat.primeFactorsList_prime hp₂]
    simp
  refine fixed_right_log_sq_of_witness (by decide) (by decide) (by decide)
    seventeen_right_pair.2 (chen_of_twin (by norm_num) (by norm_num)) ?_
  exact ⟨521, 544, by decide, by decide, chen_of_twin (by norm_num) (by norm_num),
    by decide, by decide⟩

end ChenFixedRightEndpoint
