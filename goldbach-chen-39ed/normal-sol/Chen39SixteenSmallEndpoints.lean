import Chen39HardPairGeometry
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! The small, square and five-divisible endpoints of the frozen 16 mod 30 row. -/

set_option autoImplicit false

namespace Chen39SixteenSmallEndpoints

open Chen39HardPairGeometry

private theorem prime_eq_of_dvd {l m : ℕ} (hl : l.Prime) (hm : m.Prime) (hd : l ∣ m) :
    m = l := ((Nat.prime_dvd_prime_iff_eq hl hm).mp hd).symm

/-- Every literal right witness is in one of these four classes. The last class
includes both ordered pairs of large prime residues. -/
theorem all_right_residues {n q : ℕ} (hn : n % 30 = 16) (hw : Witness n q) :
    q = 5 ∨ (n = 16 ∧ q = 13) ∨ (n - q = 5 ∧ q % 30 = 11) ∨
      (5 < n - q ∧ 5 < q ∧
        ((q % 30 = 17 ∧ (n - q) % 30 = 29) ∨ (q % 30 = 23 ∧ (n - q) % 30 = 23))) := by
  have hn₆ : n % 6 = 4 := by omega
  have hSum := Nat.sub_add_cancel hw.1
  rcases small_or_regular hn₆ hw with hq | hp | hp | ⟨hp, hq⟩
  · exact Or.inl hq
  · obtain ⟨_, _, _, _, h⟩ := left_three_complete hn₆ hw hp
    refine Or.inr (Or.inl ?_)
    rcases h with ⟨hN, _, _⟩ | ⟨hN, hQ, _⟩ | ⟨hN, _, _⟩ <;> omega
  · exact Or.inr (Or.inr (Or.inl ⟨hp, by omega⟩))
  · obtain ⟨hp₆, hq₆, hq₅, hnq₅, _, _, _⟩ := regular_five_geometry hn₆ hw hp hq
    refine Or.inr (Or.inr (Or.inr ⟨hp, hq, ?_⟩))
    rcases hq₅ with h | h | h <;> omega

private theorem witness_sixteen_five : Witness 16 5 := by
  apply (right_five_iff 16).mpr
  refine ⟨by decide, ?_⟩
  change Chen 11
  exact ⟨by norm_num, by norm_num [Nat.primeFactorsList_prime (show Nat.Prime 13 by norm_num)]⟩

/-- When testing only existence in the frozen row, all small endpoints may be
represented using the single right endpoint five. -/
theorem exists_small_iff_right_five {n : ℕ} (hn : n % 30 = 16) :
    (∃ q, Witness n q ∧ (q ≤ 5 ∨ n - q ≤ 5)) ↔ Witness n 5 := by
  constructor
  · rintro ⟨q, hw, hSmall⟩
    rcases all_right_residues hn hw with rfl | ⟨rfl, _⟩ | ⟨hLeft, _⟩ | ⟨hp, hq, _⟩
    · exact hw
    · exact witness_sixteen_five
    · apply (right_five_iff n).mpr
      have hSum := Nat.sub_add_cancel hw.1
      have hEq : n - 5 = q := by omega
      exact ⟨by omega, hEq.symm ▸ hw.2.2.1⟩
    · omega
  · intro h
    exact ⟨5, h, Or.inl le_rfl⟩

theorem right_witnesses_at_sixteen (q : ℕ) : Witness 16 q ↔ q = 5 ∨ q = 11 ∨ q = 13 := by
  constructor
  · intro hw
    have hMin := hw.1
    rcases all_right_residues (by decide : 16 % 30 = 16) hw with h | ⟨_, h⟩ |
      ⟨h, _⟩ | ⟨_, _, h | h⟩ <;> omega
  · rintro (rfl | rfl | rfl)
    · exact witness_sixteen_five
    · have hChen {p : ℕ} (hp : p.Prime) (ht : (p + 2).Prime) : Chen p :=
        ⟨hp, by simp [Nat.primeFactorsList_prime ht]⟩
      exact ⟨by decide, hChen (by decide) (by decide), hChen (by decide) (by decide),
        hChen (by decide) (by decide)⟩
    · exact legal_small_three_examples.2.1

theorem no_small_on_seven_slice {n q : ℕ} (hn : n % 30 = 16) (h7 : n % 7 = 5)
    (hw : Witness n q) : 5 < n - q ∧ 5 < q := by
  by_contra h
  have hFive := (exists_small_iff_right_five hn).mp ⟨q, hw, by omega⟩
  have hp : (n - 5).Prime := hFive.2.1.1
  have hp7 : 7 ∣ n - 5 := Nat.dvd_of_mod_eq_zero (by have := hFive.1; omega)
  have hP := prime_eq_of_dvd (by decide : Nat.Prime 7) hp hp7
  have hN := hFive.1
  omega

/-- This narrower arithmetic progression also removes the right core u=5
and the left forced-five cofactor five. -/
theorem clean_crt_slice {n q : ℕ} (hn : n % 30030 = 22006) (hw : Witness n q) :
    5 < n - q ∧ 5 < q ∧ q ≠ 17 ∧ q ≠ 23 ∧ n - q ≠ 23 := by
  have h30 : n % 30 = 16 := by omega
  have h7 : n % 7 = 5 := by omega
  have h11 : n % 11 = 6 := by omega
  have h13 : n % 13 = 10 := by omega
  have hL := hw.1
  obtain ⟨hp, hq⟩ := no_small_on_seven_slice h30 h7 hw
  refine ⟨hp, hq, ?_, ?_, ?_⟩
  · intro hq17
    have hp11 : 11 ∣ n - q := Nat.dvd_of_mod_eq_zero (by omega)
    have hEq := prime_eq_of_dvd (by decide : Nat.Prime 11) hw.2.1.1 hp11
    omega
  · intro hq23
    have hp13 : 13 ∣ n - q := Nat.dvd_of_mod_eq_zero (by omega)
    have hEq := prime_eq_of_dvd (by decide : Nat.Prime 13) hw.2.1.1 hp13
    omega
  · intro hp23
    have hq13 : 13 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    have hEq := prime_eq_of_dvd (by decide : Nat.Prime 13) hw.2.2.1.1 hq13
    omega

theorem square_p2_iff_prime_root {a : ℕ} (ha : 1 < a) :
    (P2 a ∧ IsSquare a) ↔ ∃ r : ℕ, r.Prime ∧ a = r * r := by
  constructor
  · rintro ⟨hP, r, rfl⟩
    have hr : 1 < r := by
      by_contra! h
      have hMul := Nat.mul_le_mul h h
      omega
    have hLen := (Nat.perm_primeFactorsList_mul (show r ≠ 0 by omega)
      (show r ≠ 0 by omega)).length_eq
    rw [List.length_append] at hLen
    have hPos : 0 < r.primeFactorsList.length := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hr
    have hOne : r.primeFactorsList.length = 1 := by
      change (r * r).primeFactorsList.length ≤ 2 at hP
      omega
    exact ⟨r, ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hOne, rfl⟩
  · rintro ⟨r, hP, rfl⟩
    exact ⟨prime_square_p2 hP, r, rfl⟩

private theorem square_mod_four {a : ℕ} (ha : IsSquare a) : a % 4 = 0 ∨ a % 4 = 1 := by
  obtain ⟨r, rfl⟩ := ha
  rw [Nat.mul_mod]
  rcases (show r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 by omega) with
    h | h | h | h <;> norm_num [h]

theorem shift_six_never_two_squares (a : ℕ) : ¬(IsSquare a ∧ IsSquare (a + 6)) := by
  rintro ⟨ha, hb⟩
  rcases square_mod_four ha with h₁ | h₁ <;> rcases square_mod_four hb with h₂ | h₂ <;> omega

theorem companion_square_shapes {n q : ℕ} (hw : Witness n q) :
    (IsSquare (q + 2) ↔ ∃ r : ℕ, r.Prime ∧ q + 2 = r * r) ∧
    (IsSquare (q + 8) ↔ ∃ r : ℕ, r.Prime ∧ q + 8 = r * r) ∧
    ¬(IsSquare (q + 2) ∧ IsSquare (q + 8)) := by
  have h₂ := (square_p2_iff_prime_root (a := q + 2) (by omega))
  have h₈ := (square_p2_iff_prime_root (a := q + 8) (by omega))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hw.2.2.1.2, true_and] using h₂
  · simpa only [hw.2.2.2.2, true_and] using h₈
  · exact shift_six_never_two_squares (q + 2)

theorem square_five_prime_iff {u : ℕ} (hu : u.Prime) : IsSquare (5 * u) ↔ u = 5 := by
  constructor
  · rintro ⟨r, hr⟩
    have hFive : Nat.Prime 5 := by decide
    have hd : 5 ∣ r * r := hr ▸ dvd_mul_right 5 u
    have hrD : 5 ∣ r := (hFive.dvd_mul.mp hd).elim id id
    obtain ⟨s, hs⟩ := hrD
    have h25 : 25 ∣ 5 * u := by
      refine ⟨s * s, ?_⟩
      rw [hr, hs]
      ring
    obtain ⟨z, hz⟩ := h25
    exact prime_eq_of_dvd hFive hu ⟨z, by omega⟩
  · rintro rfl
    exact ⟨5, rfl⟩

/-- All actual right cores in the q+8 branch are at least five.
The first possible core is allowed even though its companion is a square. -/
theorem far_five_core {n q u : ℕ} (hn : n % 30 = 16) (hw : Witness n q)
    (he : q + 8 = 5 * u) :
    5 ≤ u ∧ u.Prime ∧ u % 6 = 5 ∧ q % 30 = 17 ∧
      (IsSquare (q + 8) ↔ u = 5) ∧ (u = 5 ↔ q = 17) := by
  have hRow : q % 30 = 17 := by
    rcases all_right_residues hn hw with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h | h⟩ <;> omega
  obtain ⟨s, hs, he', _⟩ := forced_five_square (a := q + 8) (by omega) ⟨u, he⟩ hw.2.2.2.2
  have hu : u.Prime := (show s = u by omega) ▸ hs
  exact ⟨by omega, hu, by omega, hRow, by rw [he]; exact square_five_prime_iff hu, by omega⟩

/-- The only right core below five in the q+2 branch is three on the actual
(n,q) = (16,13) witness. -/
theorem near_five_core {n q u : ℕ} (hn : n % 30 = 16) (hw : Witness n q)
    (he : q + 2 = 5 * u) :
    u.Prime ∧ ((u = 3 ∧ n = 16 ∧ q = 13) ∨ (5 ≤ u ∧ u % 6 = 5 ∧ q % 30 = 23)) ∧
      (IsSquare (q + 2) ↔ u = 5) ∧ (u = 5 ↔ q = 23) := by
  have hMin := right_ge_five hw
  obtain ⟨s, hs, he', _⟩ := forced_five_square (a := q + 2) (by omega) ⟨u, he⟩ hw.2.2.1.2
  have hu : u.Prime := (show s = u by omega) ▸ hs
  refine ⟨hu, ?_, by rw [he]; exact square_five_prime_iff hu, by omega⟩
  rcases all_right_residues hn hw with h | ⟨hN, h⟩ | ⟨_, h⟩ | ⟨_, _, h | h⟩ <;> omega

private theorem core_mod_thirty {u : ℕ} (hu : u.Prime) (h6 : u % 6 = 5) :
    u = 5 ∨ u % 30 = 11 ∨ u % 30 = 17 ∨ u % 30 = 23 ∨ u % 30 = 29 := by
  by_cases h : u % 5 = 0
  · exact Or.inl (prime_eq_of_dvd (by decide) hu (Nat.dvd_of_mod_eq_zero h))
  · omega

theorem far_right_classes_mod_150 {n q u : ℕ} (hn : n % 30 = 16) (hw : Witness n q)
    (he : q + 8 = 5 * u) :
    q = 17 ∨ q % 150 = 47 ∨ q % 150 = 77 ∨ q % 150 = 107 ∨ q % 150 = 137 := by
  obtain ⟨_, hu, h6, _, _, _⟩ := far_five_core hn hw he
  rcases core_mod_thirty hu h6 with h | h | h | h | h <;> omega

theorem near_right_classes_mod_150 {n q u : ℕ} (hn : n % 30 = 16) (hw : Witness n q)
    (he : q + 2 = 5 * u) :
    (n = 16 ∧ q = 13) ∨ q = 23 ∨ q % 150 = 53 ∨ q % 150 = 83 ∨
      q % 150 = 113 ∨ q % 150 = 143 := by
  obtain ⟨hu, hSmall | ⟨_, h6, _⟩, _, _⟩ := near_five_core hn hw he
  · exact Or.inl ⟨hSmall.2.1, hSmall.2.2⟩
  · rcases core_mod_thirty hu h6 with h | h | h | h | h <;> omega

theorem clean_crt_cores {n q : ℕ} (hn : n % 30030 = 22006) (hw : Witness n q) :
    (∀ u : ℕ, q + 8 = 5 * u → 5 < u) ∧
    (∀ u : ℕ, q + 2 = 5 * u → 5 < u) ∧
    (∀ v : ℕ, n - q + 2 = 5 * v → 5 < v) := by
  have h30 : n % 30 = 16 := by omega
  have hqN := hw.1
  obtain ⟨hp, hq, h17, h23, hp23⟩ := clean_crt_slice hn hw
  refine ⟨?_, ?_, ?_⟩
  · intro u he
    have h := far_five_core h30 hw he
    have h5 : u ≠ 5 := h17 ∘ h.2.2.2.2.2.mp
    omega
  · intro u he
    have h := near_five_core h30 hw he
    have h5 : u ≠ 5 := h23 ∘ h.2.2.2.mp
    rcases h.2.1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · intro v he
    rcases all_right_residues h30 hw with h | ⟨_, h⟩ | ⟨h, _⟩ |
      ⟨_, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> omega

theorem small_left_five_excludes_square_q_add_two {n q : ℕ} (hn : n % 30 = 16)
    (hw : Witness n q) (hLeft : n - q = 5) : ¬IsSquare (q + 2) := by
  rintro ⟨r, hEq⟩
  have hLe := hw.1
  have hv : (q + 2) % 5 = 3 := by omega
  have h := congrArg (· % 5) hEq
  rw [hv, Nat.mul_mod] at h
  rcases (show r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 by omega)
    with hR | hR | hR | hR | hR <;> norm_num [hR] at h

theorem near_left_square_iff {n q : ℕ} (hn : n % 30 = 16) (hw : Witness n q)
    (hq : q % 30 = 23) : IsSquare (n - q + 2) ↔ n - q = 23 := by
  have hLe := hw.1
  have hP : (n - q) % 30 = 23 := by omega
  have hD : 5 ∣ n - q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨u, hu, hEq, _⟩ := forced_five_square (by omega) hD hw.2.1.2
  rw [hEq, square_five_prime_iff hu]
  omega

theorem both_forced_five_companions_squared_iff {n q : ℕ} (hn : n % 30 = 16)
    (hw : Witness n q) (hq : q % 30 = 23) :
    IsSquare (q + 2) ∧ IsSquare (n - q + 2) ↔ n = 46 ∧ q = 23 := by
  have hLe := hw.1
  have hD : 5 ∣ q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨u, hu, he, _⟩ := forced_five_square (by omega) hD hw.2.2.1.2
  rw [near_left_square_iff hn hw hq, he, square_five_prime_iff hu]
  omega

theorem unforced_companion_squares_are_legal :
    Witness 76 (farRight 11) ∧ IsSquare (farRight 11 + 2) ∧
    Witness 616 (nearRight 71) ∧ IsSquare (nearRight 71 + 8) := by
  have hFar : Witness 76 (farRight 11) := by
    apply (far_right_witness_iff (n := 76) (u := 11) (by decide)).mpr
    refine ⟨by decide, ?_, by norm_num, by norm_num [farRight], by norm_num [nearRight], ?_⟩
    · change Chen 29
      exact ⟨by norm_num, by norm_num [Nat.primeFactorsList_prime (show Nat.Prime 31 by norm_num)]⟩
    · exact prime_square_p2 (show Nat.Prime 7 by norm_num)
  have hNear := common_narrow_window_with_square.2.2.1
  exact ⟨hFar, ⟨7, rfl⟩, hNear, ⟨19, rfl⟩⟩

#print axioms all_right_residues
#print axioms exists_small_iff_right_five
#print axioms right_witnesses_at_sixteen
#print axioms clean_crt_slice
#print axioms square_p2_iff_prime_root
#print axioms companion_square_shapes
#print axioms far_five_core
#print axioms near_five_core
#print axioms far_right_classes_mod_150
#print axioms near_right_classes_mod_150
#print axioms clean_crt_cores
#print axioms small_left_five_excludes_square_q_add_two
#print axioms both_forced_five_companions_squared_iff
#print axioms unforced_companion_squares_are_legal

end Chen39SixteenSmallEndpoints
