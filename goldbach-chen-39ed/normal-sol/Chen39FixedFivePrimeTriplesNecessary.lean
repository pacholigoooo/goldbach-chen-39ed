import Mathlib

/-! A finite collection of fixed-five prime triples cannot give the
power-exception bound, even with an unrestricted choice of right window. -/

set_option autoImplicit false

namespace Chen39FixedFivePrimeTriplesNecessary

open Finset Filter
open scoped Classical Topology

def RightTriple (q : ℕ) : Prop :=
  q.Prime ∧ (q + 6).Prime ∧ ∃ u : ℕ, u.Prime ∧ q + 8 = 5 * u

def GoodTarget (n : ℕ) : Prop :=
  ∃ q ≤ n, RightTriple q ∧ (n - q).Prime

noncomputable def failures (X b : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 30 = b ∧ ¬ GoodTarget n)

theorem coprime_thirty {q : ℕ} (hq : RightTriple q) : q.Coprime 30 := by
  obtain ⟨hP, hP₆, u, _, hu⟩ := hq
  have h₂ : q ≠ 2 := by
    intro he
    subst q
    exact (by decide : ¬ Nat.Prime 8) hP₆
  have h₃ : q ≠ 3 := by omega
  have h₅ : q ≠ 5 := by omega
  have hnd₂ : ¬ q ∣ 2 := fun hd => h₂ ((Nat.prime_dvd_prime_iff_eq hP (by decide)).mp hd)
  have hnd₃ : ¬ q ∣ 3 := fun hd => h₃ ((Nat.prime_dvd_prime_iff_eq hP (by decide)).mp hd)
  have hnd₅ : ¬ q ∣ 5 := fun hd => h₅ ((Nat.prime_dvd_prime_iff_eq hP (by decide)).mp hd)
  apply hP.coprime_iff_not_dvd.mpr
  rw [show 30 = 2 * 3 * 5 by decide, hP.dvd_mul, hP.dvd_mul]
  exact fun hd => hd.elim (fun h => h.elim hnd₂ hnd₃) hnd₅

/-- Block every right prime up through B on a single full progression
of any prescribed nonzero target class modulo thirty. -/
theorem bounded_right_blocked (B b : ℕ) (hb₀ : 0 < b) (hb : b < 30) :
    ∃ M r : ℕ, 0 < M ∧ 0 < r ∧ r < M ∧ 30 ∣ M ∧
      ∀ n : ℕ, 2 * B < n → n ≡ r [MOD M] →
        n % 30 = b ∧ ¬ ∃ q ≤ B, RightTriple q ∧ (n - q).Prime := by
  let A := (range (B + 1)).filter RightTriple
  let D := A.prod id
  have hD : 0 < D := prod_pos fun q hq => (mem_filter.mp hq).2.1.pos
  have hD30 : D.Coprime 30 := Nat.coprime_prod_left_iff.mpr fun _ hq =>
    coprime_thirty (mem_filter.mp hq).2
  let r := Nat.chineseRemainder hD30.symm b 0
  have hr30 : (r : ℕ) % 30 = b := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb] using r.property.1
  have hr₀ : 0 < (r : ℕ) := by omega
  have hrD : D ∣ (r : ℕ) := Nat.modEq_zero_iff_dvd.mp r.property.2
  refine ⟨30 * D, r, by positivity, hr₀,
    Nat.chineseRemainder_lt_mul hD30.symm b 0 (by decide) hD.ne',
    dvd_mul_right _ _, ?_⟩
  intro n hn hnr
  have hn₃₀ : n % 30 = b := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb] using
      (hnr.of_dvd (dvd_mul_right 30 D)).trans r.property.1
  have hnD : D ∣ n := Nat.modEq_zero_iff_dvd.mp
    ((hnr.of_dvd (dvd_mul_left D 30)).trans r.property.2)
  refine ⟨hn₃₀, ?_⟩
  rintro ⟨q, hqB, hq, hp⟩
  have hqA : q ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩
  have hqD : q ∣ D := dvd_prod_of_mem id hqA
  have hqp : q ∣ n - q := Nat.dvd_sub (hqD.trans hnD) dvd_rfl
  have hs := (Nat.prime_dvd_prime_iff_eq hq.1 hp).mp hqp
  omega

theorem failures_from_bounded_right (B b : ℕ) (hb₀ : 0 < b) (hb : b < 30)
    (hBound : ∀ q, RightTriple q → q ≤ B) :
    ∃ M : ℕ, 0 < M ∧ ∀ k > B, k ≤ (failures (2 * (M * k)) b).card := by
  obtain ⟨M, r, hM, hr₀, hr, _, hBlock⟩ := bounded_right_blocked B b hb₀ hb
  refine ⟨M, hM, fun k hk => ?_⟩
  let f (i : ℕ) := M * (3 * k + i) + r
  have hMk : k ≤ M * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ M by omega)
  nth_rw 1 [← card_range k]
  apply card_le_card_of_injOn f
  · intro i hi
    have hi' := mem_range.mp hi
    have hStep : M * i + M ≤ M * k := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left M (by omega)
    have hf : f i = 3 * (M * k) + M * i + r := by dsimp [f]; ring
    have hLocal := hBlock (f i) (by rw [hf]; omega) Nat.ModEq.modulus_mul_add
    have hWin : f i ∈ Icc (2 * (M * k) + 2 * (M * k) / 2 + 1) (2 * (2 * (M * k))) := by
      rw [mem_Icc, hf]
      omega
    have hNot : ¬ GoodTarget (f i) := by
      rintro ⟨q, _, hq, hp⟩
      exact hLocal.2 ⟨q, hBound q hq, hq, hp⟩
    exact mem_filter.mpr ⟨hWin, hLocal.1, hNot⟩
  · intro i _ j _ heq
    change M * (3 * k + i) + r = M * (3 * k + j) + r at heq
    have hh := Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel heq)
    omega

/-- Power-exception coverage of one difficult class by the fixed \(q+8=5u\)
branch alone forces unbounded prime triples. The premise allows arbitrary
right sizes and wheels within this branch. -/
theorem unbounded_right_triples_of_power_cover {b : ℕ} (hb₀ : 0 < b) (hb : b < 30)
    (hCover : ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((failures X b).card : ℝ) ≤ C * (X : ℝ) ^ (1 - ρ)) :
    ∀ B : ℕ, ∃ q > B, RightTriple q := by
  intro B
  by_contra! hNone
  obtain ⟨M, hM, hFail⟩ := failures_from_bounded_right B b hb₀ hb
    (fun q hq => le_of_not_gt fun h => hNone q h hq)
  obtain ⟨ρ, C, hρ, _, X₀, hCover⟩ := hCover
  let C' := C * (2 * (M : ℝ))^(1 - ρ)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_gt_atTop C'))
  let k := max K (max (B + 1) X₀)
  have hkK : K ≤ k := le_max_left _ _
  have hkB : B < k := (Nat.lt_succ_self B).trans_le ((le_max_left ..).trans (le_max_right ..))
  have hk₀ : X₀ ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  have hMk : k ≤ M * k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ M by omega)
  have hCount : (k : ℝ) ≤ C * ((2 * (M * k) : ℕ) : ℝ) ^ (1 - ρ) :=
    (Nat.cast_le.mpr (hFail k hkB)).trans (hCover _ (by omega))
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hx : ((2 * (M * k) : ℕ) : ℝ) = (2 * (M : ℝ)) * k := by push_cast; ring
  rw [hx, Real.mul_rpow (by positivity) hkR.le, ← mul_assoc] at hCount
  change (k : ℝ) ≤ C' * (k : ℝ) ^ (1 - ρ) at hCount
  have hSmall : C' < (k : ℝ) ^ ρ := hK k hkK
  have hh := mul_lt_mul_of_pos_right hSmall (Real.rpow_pos_of_pos hkR (1 - ρ))
  rw [← Real.rpow_add hkR, show ρ + (1 - ρ) = 1 by ring, Real.rpow_one] at hh
  exact (not_lt_of_ge hCount) hh

#print axioms bounded_right_blocked
#print axioms failures_from_bounded_right
#print axioms unbounded_right_triples_of_power_cover

end Chen39FixedFivePrimeTriplesNecessary
