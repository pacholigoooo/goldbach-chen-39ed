import ChenLogBlock

namespace Sol39ChenObstruction

open Finset Filter
open scoped Topology Classical

abbrev P2 (n : ℕ) : Prop := n.primeFactorsList.length ≤ 2

abbrev LeftEndpoint (p : ℕ) : Prop := p.Prime ∧ P2 (p + 2)

abbrev RightEndpoint (q : ℕ) : Prop :=
  (q.Prime ∧ P2 (q + 2)) ∧ (q + 6).Prime ∧ P2 (q + 6 + 2)

abbrev HasRepresentation (n : ℕ) : Prop :=
  ∃ p ∈ range (n + 1), LeftEndpoint p ∧ RightEndpoint (n - p)

def FrozenClaim : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (((Icc (X + X / 2 + 1) (2 * X)).filter
      (fun n => n % 6 = 4 ∧ ¬ HasRepresentation n)).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

theorem frozen_statement_iff :
    (∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
        ¬∃ p ∈ range (n + 1), (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
          (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2)).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ)) ↔ FrozenClaim := Iff.rfl

def FirstTriple (a : ℕ) : Prop :=
  (30 * a + 17).Prime ∧ (30 * a + 23).Prime ∧ (6 * a + 5).Prime ∧ P2 (30 * a + 19)

def SecondTriple (a : ℕ) : Prop :=
  (30 * a + 23).Prime ∧ (30 * a + 29).Prime ∧ (6 * a + 5).Prime ∧ P2 (30 * a + 31)

def LiftedTriple (q : ℕ) : Prop :=
  (∃ a : ℕ, q = 30 * a + 17 ∧ FirstTriple a) ∨
  (∃ a : ℕ, q = 30 * a + 23 ∧ SecondTriple a)

private theorem prime_mod_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hdp : d < p) :
    p % d ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega

private theorem prime_of_five_mul_P2 {r : ℕ} (hr : 1 < r) (h : P2 (5 * r)) : r.Prime := by
  have h5 : Nat.Prime 5 := by decide
  have hLength := (Nat.perm_primeFactorsList_mul (by decide : (5 : ℕ) ≠ 0)
    (by omega : r ≠ 0)).length_eq
  rw [Nat.primeFactorsList_prime h5, List.length_append] at hLength
  have hLength' : r.primeFactorsList.length ≤ 1 := by simp at hLength; omega
  have hNonempty := (Nat.primeFactorsList_ne_nil r).mpr hr
  cases hFactors : r.primeFactorsList with
  | nil => contradiction
  | cons p ps =>
    have hTail : ps = [] := by
      apply List.length_eq_zero_iff.mp
      rw [hFactors, List.length_cons] at hLength'
      omega
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := r) (by simp [hFactors])
    have hprod := Nat.prod_primeFactorsList (by omega : r ≠ 0)
    have hpEq : p = r := by simpa [hFactors, hTail] using hprod
    exact hpEq ▸ hp

/-- On targets congruent to sixteen modulo thirty, a large right endpoint forces one of the two prime triples. -/
theorem lifted_of_representation {n p q : ℕ} (hn : n % 30 = 16) (hp : p.Prime)
    (hpLarge : 5 < p) (hqLarge : 5 < q) (hq : RightEndpoint q) (hsum : p + q = n) :
    LiftedTriple q := by
  obtain ⟨⟨hqPrime, hqTwo⟩, hqSix, hqEight⟩ := hq
  have hpMod2 := prime_mod_ne_zero hp (d := 2) (by decide) (by omega)
  have hpMod3 := prime_mod_ne_zero hp (d := 3) (by decide) (by omega)
  have hpMod5 := prime_mod_ne_zero hp (d := 5) (by decide) hpLarge
  have hqMod2 := prime_mod_ne_zero hqPrime (d := 2) (by decide) (by omega)
  have hqMod3 := prime_mod_ne_zero hqPrime (d := 3) (by decide) (by omega)
  have hqMod5 := prime_mod_ne_zero hqPrime (d := 5) (by decide) hqLarge
  have hqSixMod5 := prime_mod_ne_zero hqSix (d := 5) (by decide) (by omega)
  have hnMod3 : n % 3 = 1 := by omega
  have hnMod5 : n % 5 = 1 := by omega
  have hqResidue3 : q % 3 = 2 := by omega
  have hqResidue5 : q % 5 = 2 ∨ q % 5 = 3 := by omega
  let a := q / 30
  rcases hqResidue5 with hq2 | hq3
  · have hqEq : q = 30 * a + 17 := by dsimp [a]; omega
    have hShift : 5 * (6 * a + 5) = q + 6 + 2 := by omega
    have hquot : (6 * a + 5).Prime := by
      apply prime_of_five_mul_P2 (by omega)
      rwa [hShift]
    exact Or.inl ⟨a, hqEq, by simpa [FirstTriple, hqEq] using
      (show q.Prime ∧ (q + 6).Prime ∧ (6 * a + 5).Prime ∧ P2 (q + 2) from
        ⟨hqPrime, hqSix, hquot, hqTwo⟩)⟩
  · have hqEq : q = 30 * a + 23 := by dsimp [a]; omega
    have hShift : 5 * (6 * a + 5) = q + 2 := by omega
    have hquot : (6 * a + 5).Prime := by
      apply prime_of_five_mul_P2 (by omega)
      rwa [hShift]
    exact Or.inr ⟨a, hqEq, by simpa [SecondTriple, hqEq] using
      (show q.Prime ∧ (q + 6).Prime ∧ (6 * a + 5).Prime ∧ P2 (q + 6 + 2) from
        ⟨hqPrime, hqSix, hquot, hqEight⟩)⟩

/-- A Chen prime congruent to five modulo six gives a true target with right endpoint five. -/
theorem success_at_five {p : ℕ} (hp : LeftEndpoint p) (hMod : p % 6 = 5) :
    (p + 5) % 6 = 4 ∧ HasRepresentation (p + 5) := by
  refine ⟨by omega, p, mem_range.mpr (by omega), hp, ?_⟩
  rw [show p + 5 - p = 5 by omega]
  change (Nat.Prime 5 ∧ P2 7) ∧ Nat.Prime 11 ∧ P2 13
  refine ⟨⟨by decide, ?_⟩, by decide, ?_⟩
  · change (7 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 7)]
    decide
  · change (13 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 13)]
    decide

/-- The three prime endpoints can avoid `2`, `3`, and `5` locally. Each of the three
shifted endpoints also avoids `2`, `3`, and `25`. -/
theorem compatible_mod_one_fifty {n : ℕ} (hn : n % 6 = 4) :
    ∃ a < 150, ∀ q : ℕ, q % 150 = a → q ≤ n →
      (n - q) % 6 = 5 ∧ q % 6 = 5 ∧ (n - q) % 5 ≠ 0 ∧ q % 5 ≠ 0 ∧ (q + 6) % 5 ≠ 0 ∧
      (n - q + 2) % 25 ≠ 0 ∧ (q + 2) % 25 ≠ 0 ∧ (q + 8) % 25 ≠ 0 := by
  by_cases hOne : n % 5 = 1
  · refine ⟨77, by decide, ?_⟩
    intro q hq hqBound
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hLast : n % 25 = 24
    · refine ⟨131, by decide, ?_⟩
      intro q hq hqBound
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · refine ⟨101, by decide, ?_⟩
      intro q hq hqBound
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private def firstProduct (a : ℕ) : ℕ :=
  (30 * a + 17) * (30 * a + 23) * (6 * a + 5) * (30 * a + 19)

private def secondProduct (a : ℕ) : ℕ :=
  (30 * a + 23) * (30 * a + 29) * (6 * a + 5) * (30 * a + 31)

private theorem avoids_prime_of_coprime_values (f : ℕ → ℕ)
    (hCoprime : Nat.gcd (f 0) (f 1) = 1) {l : ℕ} (hl : l.Prime) : ∃ a, ¬ l ∣ f a := by
  by_cases h : l ∣ f 0
  · refine ⟨1, fun h' => ?_⟩
    have hOne : l ∣ 1 := hCoprime ▸ Nat.dvd_gcd h h'
    exact hl.not_dvd_one hOne
  · exact ⟨0, h⟩

theorem first_tuple_no_fixed_prime_divisor {l : ℕ} (hl : l.Prime) :
    ∃ a : ℕ, ¬ l ∣ (30 * a + 17) * (30 * a + 23) * (6 * a + 5) * (30 * a + 19) :=
  avoids_prime_of_coprime_values firstProduct (by decide) hl

theorem second_tuple_no_fixed_prime_divisor {l : ℕ} (hl : l.Prime) :
    ∃ a : ℕ, ¬ l ∣ (30 * a + 23) * (30 * a + 29) * (6 * a + 5) * (30 * a + 31) :=
  avoids_prime_of_coprime_values secondProduct (by decide) hl

def Candidates (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 30 = 16)

noncomputable def LiftedUpTo (N : ℕ) : Finset ℕ := (range (N + 1)).filter LiftedTriple

noncomputable def Good (X : ℕ) : Finset ℕ := (Candidates X).filter HasRepresentation

noncomputable def Bad (X : ℕ) : Finset ℕ := (Candidates X).filter (fun n => ¬ HasRepresentation n)

private theorem candidates_card_nat (X : ℕ) : X / 60 - 2 ≤ (Candidates X).card := by
  let f := fun j : ℕ => 30 * (X / 20 + 1 + j) + 16
  have h : (range (X / 60 - 2)).card ≤ (Candidates X).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      have hj' := mem_range.mp hj
      apply mem_filter.mpr
      exact ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, by dsimp [f]; omega⟩
    · intro i _ j _ h
      dsimp [f] at h
      omega
  simpa using h

private theorem candidates_card_real {X : ℕ} (hX : 360 ≤ X) :
    (X : ℝ) / 120 ≤ ((Candidates X).card : ℝ) := by
  have h := candidates_card_nat X
  have h' : X ≤ 120 * (Candidates X).card := by omega
  have h'' : (X : ℝ) ≤ 120 * ((Candidates X).card : ℝ) := by exact_mod_cast h'
  linarith only [h'']

private theorem bad_card_le_frozen (X : ℕ) :
    (Bad X).card ≤ ((Icc (X + X / 2 + 1) (2 * X)).filter
      (fun n => n % 6 = 4 ∧ ¬ HasRepresentation n)).card := by
  apply card_le_card
  intro n hn
  obtain ⟨hCandidate, hBad⟩ := mem_filter.mp hn
  obtain ⟨hInterval, hnMod⟩ := mem_filter.mp hCandidate
  exact mem_filter.mpr ⟨hInterval, by omega, hBad⟩

private theorem good_bad_add (X : ℕ) : (Good X).card + (Bad X).card = (Candidates X).card := by
  exact card_filter_add_card_filter_not HasRepresentation

private theorem finite_shift_capacity (X : ℕ) (Q : Finset ℕ) :
    (((Nat.primesLE (2 * X)) ×ˢ Q).image (fun z => z.1 + z.2)).card ≤
      (2 * X).primeCounting * Q.card := by
  exact card_image_le.trans_eq (by rw [card_product, Nat.primesLE_card_eq_primeCounting])

/-- A fixed right endpoint covers at most the number of possible left primes. Endpoints below six cost at most six additional translates. -/
theorem good_card_le_capacity (X : ℕ) :
    (Good X).card ≤ (2 * X).primeCounting * (6 + (LiftedUpTo (2 * X)).card) := by
  let P := Nat.primesLE (2 * X)
  let Q := range 6 ∪ LiftedUpTo (2 * X)
  let f : ℕ × ℕ → ℕ := fun z => z.1 + z.2
  have hSub : Good X ⊆ (P ×ˢ Q).image f := by
    intro n hn
    obtain ⟨hCandidate, hRep⟩ := mem_filter.mp hn
    obtain ⟨hInterval, hnMod⟩ := mem_filter.mp hCandidate
    have hnMax := (mem_Icc.mp hInterval).2
    obtain ⟨p, hpRange, ⟨hp, _⟩, hRight⟩ := hRep
    let q := n - p
    have hq : RightEndpoint q := hRight
    have hpLe : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hpRange)
    have hsum : p + q = n := Nat.add_sub_of_le hpLe
    have hpP : p ∈ P := Nat.mem_primesLE.mpr ⟨hpLe.trans hnMax, hp⟩
    have hqP : q ∈ P := Nat.mem_primesLE.mpr ⟨by omega, hq.1.1⟩
    by_cases hpLarge : 5 < p
    · have hqQ : q ∈ Q := by
        by_cases hqLarge : 5 < q
        · apply mem_union_right
          exact mem_filter.mpr ⟨mem_range.mpr (by omega),
            lifted_of_representation hnMod hp hpLarge hqLarge hq hsum⟩
        · exact mem_union_left _ (mem_range.mpr (by omega))
      exact mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hpP, hqQ⟩, hsum⟩
    · have hpQ : p ∈ Q := mem_union_left _ (mem_range.mpr (by omega))
      exact mem_image.mpr ⟨(q, p), mem_product.mpr ⟨hqP, hpQ⟩, by dsimp [f]; omega⟩
  have hQ : Q.card ≤ 6 + (LiftedUpTo (2 * X)).card := by
    simpa [Q] using (card_union_le (range 6) (LiftedUpTo (2 * X)))
  calc
    (Good X).card ≤ ((P ×ˢ Q).image f).card := card_le_card hSub
    _ ≤ (2 * X).primeCounting * Q.card := finite_shift_capacity X Q
    _ ≤ _ := Nat.mul_le_mul_left _ hQ

private theorem eventually_error_le (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, C * (X : ℝ) ^ (1 - δ) ≤ (X : ℝ) / 240 := by
  have hPower := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hPower.eventually_ge_atTop (240 * C), eventually_ge_atTop (1 : ℕ)] with X hX hX₁
  have hPos : 0 < (X : ℝ) := by exact_mod_cast hX₁
  have hPow : (X : ℝ) ^ (1 - δ) * (X : ℝ) ^ δ = X := by
    rw [← Real.rpow_add hPos, sub_add_cancel, Real.rpow_one]
  calc
    C * (X : ℝ) ^ (1 - δ) = ((X : ℝ) ^ (1 - δ) * (240 * C)) / 240 := by ring
    _ ≤ ((X : ℝ) ^ (1 - δ) * (X : ℝ) ^ δ) / 240 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hPos.le _)
    _ = (X : ℝ) / 240 := by rw [hPow]

private theorem eventually_prime_count_log :
    ∀ᶠ X : ℕ in atTop, ((2 * X).primeCounting : ℝ) * Real.log (X : ℝ) ≤ 4 * (X : ℝ) := by
  have hNonzero : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have hReal := (Asymptotics.isEquivalent_iff_tendsto_one hNonzero).1 Nat.isEquivalent_primeCounting
  have hNat : Tendsto (fun n : ℕ => (n.primeCounting : ℝ) / ((n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Pi.div_apply, Nat.floor_natCast] using
      hReal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hNat.eventually_lt_const (by norm_num : (1 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop (max N 2)] with X hX
  have hX₂ : 2 ≤ X := (le_max_right _ _).trans hX
  have hAt := hN (2 * X) (by have := (le_max_left N 2).trans hX; omega)
  have hY : (1 : ℝ) < ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * X)
  have hLog : 0 < Real.log ((2 * X : ℕ) : ℝ) := Real.log_pos hY
  have hDiv := (div_lt_iff₀ (div_pos (by linarith) hLog)).mp hAt
  rw [← mul_div_assoc] at hDiv
  have hPi := ((lt_div_iff₀ hLog).mp hDiv).le
  push_cast at hPi ⊢
  have hMon : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
    have hPos : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    exact Real.log_le_log hPos (by linarith)
  exact (mul_le_mul_of_nonneg_left hMon (Nat.cast_nonneg (α := ℝ) _)).trans
    (hPi.trans_eq (by ring))

/-- Any fixed finite family of prime translates covers a set of relative density zero. -/
theorem finite_shifts_zero_density (Q : Finset ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ X ≥ T,
      ((((Nat.primesLE (2 * X)) ×ˢ Q).image (fun z => z.1 + z.2)).card : ℝ) ≤ ε * (X : ℝ) := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.mp
  filter_upwards [eventually_prime_count_log, eventually_ge_atTop (2 : ℕ),
    hLog.eventually_ge_atTop (4 * (Q.card : ℝ) / ε)] with X hPi hX hLogX
  change 4 * (Q.card : ℝ) / ε ≤ Real.log (X : ℝ) at hLogX
  have hLogPos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hCap : ((((Nat.primesLE (2 * X)) ×ˢ Q).image (fun z => z.1 + z.2)).card : ℝ) ≤
      ((2 * X).primeCounting : ℝ) * Q.card := by exact_mod_cast finite_shift_capacity X Q
  apply le_of_mul_le_mul_right _ hLogPos
  calc
    _ ≤ (((2 * X).primeCounting : ℝ) * Q.card) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right hCap hLogPos.le
    _ = (((2 * X).primeCounting : ℝ) * Real.log (X : ℝ)) * Q.card := by ring
    _ ≤ (4 * (X : ℝ)) * Q.card := mul_le_mul_of_nonneg_right hPi (by positivity)
    _ = (4 * (Q.card : ℝ)) * X := by ring
    _ ≤ (Real.log (X : ℝ) * ε) * X :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hLogX) (by positivity)
    _ = (ε * (X : ℝ)) * Real.log (X : ℝ) := by ring

/-- The frozen assertion would force logarithmically many lifted prime triples. -/
theorem frozen_lifted_count (hFrozen : FrozenClaim) :
    ∃ X₁ : ℕ, ∀ X ≥ X₁, Real.log (X : ℝ) / 1920 ≤ ((LiftedUpTo (2 * X)).card : ℝ) := by
  obtain ⟨δ, C, hδ, _, _, X₀, hFrozen⟩ := hFrozen
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (max X₀ 360), eventually_error_le C δ hδ,
    eventually_prime_count_log, hLog.eventually_ge_atTop 11520] with X hX hError hPi hBigLog
  have hX₀ := (le_max_left X₀ 360).trans hX
  have hX₁ := (le_max_right X₀ 360).trans hX
  have hBad : ((Bad X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) :=
    (Nat.cast_le.mpr (bad_card_le_frozen X)).trans (hFrozen X hX₀)
  have hAdd : ((Good X).card : ℝ) + ((Bad X).card : ℝ) = ((Candidates X).card : ℝ) := by
    exact_mod_cast good_bad_add X
  have hGood : (X : ℝ) / 240 ≤ ((Good X).card : ℝ) := by
    linarith only [candidates_card_real hX₁, hAdd, hBad.trans hError]
  have hCapacity : ((Good X).card : ℝ) ≤
      ((2 * X).primeCounting : ℝ) * (6 + ((LiftedUpTo (2 * X)).card : ℝ)) := by
    exact_mod_cast good_card_le_capacity X
  have hPos : 0 < 4 * (X : ℝ) := by
    have h : 0 < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    positivity
  have hRatio : Real.log (X : ℝ) / 960 ≤ 6 + ((LiftedUpTo (2 * X)).card : ℝ) := by
    apply le_of_mul_le_mul_left _ hPos
    calc
      4 * (X : ℝ) * (Real.log (X : ℝ) / 960) = ((X : ℝ) / 240) * Real.log (X : ℝ) := by ring
      _ ≤ (((2 * X).primeCounting : ℝ) * (6 + ((LiftedUpTo (2 * X)).card : ℝ))) *
          Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (hGood.trans hCapacity) (Real.log_natCast_nonneg X)
      _ = (((2 * X).primeCounting : ℝ) * Real.log (X : ℝ)) *
          (6 + ((LiftedUpTo (2 * X)).card : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hPi (by positivity)
  change 11520 ≤ Real.log (X : ℝ) at hBigLog
  linarith only [hRatio, hBigLog]

theorem frozen_lifted_infinite (hFrozen : FrozenClaim) : Set.Infinite {q : ℕ | LiftedTriple q} := by
  intro hFinite
  obtain ⟨T, hT⟩ := frozen_lifted_count hFrozen
  let M := hFinite.toFinset.card
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hLog.eventually_ge_atTop (1920 * (M : ℝ) + 1))
  let X := max S T
  have hBound := hT X (le_max_right _ _)
  have hCard : ((LiftedUpTo (2 * X)).card : ℝ) ≤ M := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    exact hFinite.mem_toFinset.mpr (mem_filter.mp hq).2
  have hLarge : 1920 * (M : ℝ) + 1 ≤ Real.log (X : ℝ) := hS X (le_max_left _ _)
  linarith only [hBound, hCard, hLarge]

theorem frozen_one_triple_infinite (hFrozen : FrozenClaim) :
    Set.Infinite {a : ℕ | FirstTriple a} ∨ Set.Infinite {a : ℕ | SecondTriple a} := by
  by_cases hFirst : Set.Finite {a : ℕ | FirstTriple a}
  · right
    intro hSecond
    apply frozen_lifted_infinite hFrozen
    apply ((hFirst.image (fun a => 30 * a + 17)).union
      (hSecond.image (fun a => 30 * a + 23))).subset
    intro q hq
    rcases hq with ⟨a, heq, hTrip⟩ | ⟨a, heq, hTrip⟩
    · exact Or.inl ⟨a, hTrip, heq.symm⟩
    · exact Or.inr ⟨a, hTrip, heq.symm⟩
  · exact Or.inl hFirst

open ChenSquareSample

private def squareBand (N : ℕ) : Finset ℕ :=
  Ioc (44 * (Nat.sqrt N / 60)) (45 * (Nat.sqrt N / 60))

private theorem squareBand_geometry {N : ℕ} (hN : 12960000 ≤ N) :
    squareBand N ⊆ Icc 1 N ∧ Real.sqrt (N : ℝ) / 120 ≤ ((squareBand N).card : ℝ) ∧
    ∀ t ∈ squareBand N, 3 * N < 6 * t ^ 2 + 4 ∧ 4 * (6 * t ^ 2 + 4) ≤ 7 * (2 * N) := by
  let r := Nat.sqrt N / 60
  have hs : 3600 ≤ Nat.sqrt N := Nat.le_sqrt'.2 (by norm_num; exact hN)
  have hr : 60 ≤ r := by dsimp [r]; omega
  have hLow : (60 * r) ^ 2 ≤ N :=
    (Nat.pow_le_pow_left (show 60 * r ≤ Nat.sqrt N by dsimp [r]; omega) 2).trans (Nat.sqrt_le' N)
  have hHigh : N < (60 * (r + 1)) ^ 2 :=
    (Nat.lt_succ_sqrt' N).trans_le (Nat.pow_le_pow_left
      (show Nat.sqrt N + 1 ≤ 60 * (r + 1) by dsimp [r]; omega) 2)
  have hCard : (squareBand N).card = r := by
    change (Ioc (44 * r) (45 * r)).card = r
    rw [Nat.card_Ioc]
    omega
  have hSqrtNat : Nat.sqrt N + 1 ≤ 120 * r := by dsimp [r] at *; omega
  have hSqrtReal : (Nat.sqrt N : ℝ) + 1 ≤ 120 * (r : ℝ) := by exact_mod_cast hSqrtNat
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨htLo, htHi⟩ := mem_Ioc.mp (show t ∈ Ioc (44 * r) (45 * r) from ht)
    have hsn := Nat.sqrt_le_self N
    exact mem_Icc.mpr ⟨by omega, by dsimp [r] at *; omega⟩
  · rw [hCard]
    linarith only [Real.real_sqrt_le_nat_sqrt_succ (a := N), hSqrtReal]
  · intro t ht
    obtain ⟨htLo, htHi⟩ := mem_Ioc.mp (show t ∈ Ioc (44 * r) (45 * r) from ht)
    have htLoSq := Nat.pow_le_pow_left htLo.le 2
    have htHiSq := Nat.pow_le_pow_left htHi 2
    have hrSq : 60 * r ≤ r ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right r hr
    constructor <;> nlinarith only [hr, hrSq, htLoSq, htHiSq, hLow, hHigh]

private theorem convolution_as_pairs (n : ℕ) (S : Finset ℕ) (u w : ℕ → ℝ)
    (hu : ∀ a, a ∉ S → u a = 0) (hw : ∀ a, a ∉ S → w a = 0) :
    (∑ a ∈ S, ∑ b ∈ S, if a + b = n then u a * w b else 0) = pairValue n u w := by
  have hRow (a : ℕ) : (∑ b ∈ S, if a + b = n then u a * w b else 0) =
      if a ≤ n then u a * w (n - a) else 0 := by
    by_cases ha : a ≤ n
    · have he (b : ℕ) : a + b = n ↔ b = n - a := by omega
      by_cases hb : n - a ∈ S
      · simp [he, ha, hb]
      · simp [he, ha, hb, hw _ hb]
    · have he (b : ℕ) : a + b ≠ n := by omega
      simp [ha, he]
  simp_rw [hRow]
  rw [← sum_filter]
  unfold pairValue
  refine sum_subset (fun a ha => mem_range.mpr (by have := (mem_filter.mp ha).2; omega)) ?_
  intro a ha hNot
  have hOutside : a ∉ S := by
    intro hIn
    exact hNot (mem_filter.mpr ⟨hIn, Nat.lt_succ_iff.mp (mem_range.mp ha)⟩)
  simp [hu a hOutside]

private theorem block_square_energy (N : ℕ) (e : ℝ) (hN : 0 < N) (f : ℕ → ℝ)
    (hBound : ∀ a ∈ Ioc N (2 * N), |f a| ≤ (N : ℝ) ^ e) :
    (∑ a ∈ Ioc N (2 * N), f a ^ 2) ≤ (N : ℝ) ^ (1 + 2 * e) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hCard : (Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
  calc
    _ ≤ ∑ _a ∈ Ioc N (2 * N), ((N : ℝ) ^ e) ^ 2 := by
      apply sum_le_sum
      intro a ha
      rw [← sq_abs (f a)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound a ha) 2
    _ = (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by rw [sum_const, nsmul_eq_mul, hCard]
    _ = (N : ℝ) ^ (1 + 2 * e) := by
      rw [← Real.rpow_mul_natCast hn.le]
      nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hn]
      congr 1
      norm_num
      ring

/-- A quadratic target near the top of the model's target interval has small signed error. -/
private theorem eventually_quadratic_error (κ e : ℝ) (he : 0 < e) (hGap : 0 < 2 * κ - 11 * e) :
    ∀ᶠ N : ℕ in atTop, 12960000 ≤ N ∧ ∀ u w : ℕ → ℝ,
      (∀ a, a ∉ Ioc N (2 * N) → u a = 0 ∧ w a = 0) →
      (∀ a ∈ Ioc N (2 * N), |u a| ≤ (N : ℝ) ^ e ∧ |w a| ≤ (N : ℝ) ^ e) →
      ChenMinor.FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) →
      ∃ t ∈ squareBand N, |pairValue (6 * t ^ 2 + 4) u w| ≤ (N : ℝ) ^ (1 - e) / 2 := by
  obtain ⟨C, hC, hQuadratic⟩ := large_quadratic_convolutions he
  have hPow := (tendsto_rpow_atTop hGap).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (12960000 : ℕ), hPow.eventually_gt_atTop (230400 * C)]
    with N hN hLarge
  refine ⟨hN, ?_⟩
  intro u w hOutside hInside hFourier
  have hNPos : 0 < N := by omega
  have hPos : 0 < (N : ℝ) := Nat.cast_pos.mpr hNPos
  have hH : 0 < (N : ℝ) ^ (1 - e) / 2 := by positivity
  obtain ⟨hSub, hCard, _⟩ := squareBand_geometry hN
  let S := Ioc N (2 * N)
  by_contra! hNone
  have hApply := hQuadratic N (by omega) (squareBand N) hSub S S u w
    ((N : ℝ) ^ (1 - κ)) ((N : ℝ) ^ (1 - e) / 2) hH (fun x _ => hFourier x) (by
      intro t ht
      rw [convolution_as_pairs _ S u w (fun a ha => (hOutside a ha).1) (fun a ha => (hOutside a ha).2)]
      exact (hNone t ht).le)
  have hU := block_square_energy N e hNPos u (fun a ha => (hInside a ha).1)
  have hW := block_square_energy N e hNPos w (fun a ha => (hInside a ha).2)
  have hLo : (((N : ℝ) ^ (1 - e)) / 2) ^ 4 * (Real.sqrt (N : ℝ) / 120) ^ 2 =
      (N : ℝ) ^ (5 - 4 * e) / 230400 := by
    rw [div_pow, div_pow, Real.sq_sqrt hPos.le, ← Real.rpow_mul_natCast hPos.le]
    norm_num
    calc
      _ = ((N : ℝ) ^ ((1 - e) * 4) * (N : ℝ) ^ (1 : ℝ)) / 230400 := by rw [Real.rpow_one]; ring
      _ = _ := by rw [← Real.rpow_add hPos, show (1 - e) * 4 + 1 = 5 - 4 * e by ring]
  have hHi : C * (N : ℝ) ^ e * ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) ^ (1 + 2 * e)) *
      ((N : ℝ) ^ (1 + 2 * e)) ^ 2 = C * (N : ℝ) ^ (5 - 2 * κ + 7 * e) := by
    simp only [← Real.rpow_mul_natCast hPos.le, Nat.cast_ofNat]
    calc
      _ = C * ((N : ℝ) ^ e * (N : ℝ) ^ ((1 - κ) * 2) * (N : ℝ) ^ (1 + 2 * e) *
          (N : ℝ) ^ ((1 + 2 * e) * 2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hPos, ← Real.rpow_add hPos, ← Real.rpow_add hPos,
          show e + (1 - κ) * 2 + (1 + 2 * e) + (1 + 2 * e) * 2 = 5 - 2 * κ + 7 * e by ring]
  have hIneq : (N : ℝ) ^ (5 - 4 * e) / 230400 ≤ C * (N : ℝ) ^ (5 - 2 * κ + 7 * e) := calc
    _ = ((N : ℝ) ^ (1 - e) / 2) ^ 4 * (Real.sqrt (N : ℝ) / 120) ^ 2 := hLo.symm
    _ ≤ ((N : ℝ) ^ (1 - e) / 2) ^ 4 * ((squareBand N).card : ℝ) ^ 2 := by
      gcongr
    _ ≤ C * (N : ℝ) ^ e * ((N : ℝ) ^ (1 - κ)) ^ 2 * (∑ a ∈ S, u a ^ 2) *
        (∑ a ∈ S, w a ^ 2) ^ 2 := hApply
    _ ≤ C * (N : ℝ) ^ e * ((N : ℝ) ^ (1 - κ)) ^ 2 * ((N : ℝ) ^ (1 + 2 * e)) *
        ((N : ℝ) ^ (1 + 2 * e)) ^ 2 := by gcongr
    _ = _ := hHi
  have hScaled : (N : ℝ) ^ (5 - 4 * e) ≤ (230400 * C) * (N : ℝ) ^ (5 - 2 * κ + 7 * e) := calc
    _ ≤ (C * (N : ℝ) ^ (5 - 2 * κ + 7 * e)) * 230400 :=
      (div_le_iff₀ (by norm_num)).mp hIneq
    _ = _ := by ring
  rw [show 5 - 4 * e = (2 * κ - 11 * e) + (5 - 2 * κ + 7 * e) by ring, Real.rpow_add hPos] at hScaled
  exact hLarge.not_ge (le_of_mul_le_mul_right hScaled (Real.rpow_pos_of_pos hPos _))

noncomputable def RightChens (N : ℕ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter (fun p => LeftEndpoint p ∧ p % 6 = 5)

noncomputable def RightWindowFiveHits (N : ℕ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter (fun n => n % 6 = 4 ∧ 5 ≤ n ∧ LeftEndpoint (n - 5))

noncomputable def RightWindowHits (N : ℕ) : Finset ℕ :=
  (Icc (N + N / 2 + 1) (2 * N)).filter (fun n => n % 6 = 4 ∧ HasRepresentation n)

theorem right_window_five_subset (N : ℕ) : RightWindowFiveHits N ⊆ RightWindowHits N := by
  intro n hn
  obtain ⟨hnI, hnMod, hnFive, hnLeft⟩ := mem_filter.mp hn
  have hpMod : (n - 5) % 6 = 5 := by omega
  have hnRep := (success_at_five hnLeft hpMod).2
  rw [Nat.sub_add_cancel hnFive] at hnRep
  exact mem_filter.mpr ⟨hnI, hnMod, hnRep⟩

private theorem prime_pair_mod_six {p q T : ℕ} (hSum : p + q = T) (hMod : T % 6 = 4)
    (hp : p.Prime) (hq : q.Prime) (hpLarge : 3 < p) (hqLarge : 3 < q) :
    p % 6 = 5 ∧ q % 6 = 5 := by
  have hp2 := prime_mod_ne_zero hp (d := 2) (by decide) (by omega)
  have hq2 := prime_mod_ne_zero hq (d := 2) (by decide) (by omega)
  have hp3 := prime_mod_ne_zero hp (d := 3) (by decide) hpLarge
  have hq3 := prime_mod_ne_zero hq (d := 3) (by decide) hqLarge
  have hResidueThree : p % 3 = 2 ∧ q % 3 = 2 := by constructor <;> omega
  exact ⟨by omega, by omega⟩

private theorem convolution_le_right_count (N T : ℕ) (W : ℝ) (hW : 0 ≤ W)
    (hT : 3 * N < T) (hMod : T % 6 = 4)
    (ν : ℕ → ℝ) (hNonneg : ∀ a, 0 ≤ ν a)
    (hSupport : ∀ a, ν a ≠ 0 → a ∈ Ioc N (2 * N) ∧ 3 < a ∧ LeftEndpoint a)
    (hWeight : ∀ a ∈ Ioc N (2 * N), ν a ≤ W) :
    pairValue T ν ν ≤ (2 * ((RightChens N).card : ℝ)) * W ^ 2 := by
  let R := RightChens N
  let A := (range (T + 1)).filter (fun a => ν a ≠ 0 ∧ ν (T - a) ≠ 0)
  have hSubset : A ⊆ R ∪ R.image (fun b => T - b) := by
    intro a ha
    obtain ⟨haT, haNZ, hbNZ⟩ := mem_filter.mp ha
    let b := T - a
    have haLe : a ≤ T := Nat.lt_succ_iff.mp (mem_range.mp haT)
    have haSum : a + b = T := Nat.add_sub_of_le haLe
    obtain ⟨haB, haLarge, haChen⟩ := hSupport a haNZ
    obtain ⟨hbB, hbLarge, hbChen⟩ := hSupport b hbNZ
    obtain ⟨haMod, hbMod⟩ := prime_pair_mod_six haSum hMod haChen.1 hbChen.1 haLarge hbLarge
    by_cases haRight : N + N / 2 < a
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp haB).2⟩, haChen, haMod⟩)
    · have hbTop := (mem_Ioc.mp hbB).2
      have hbRight : b ∈ R := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, hbTop⟩, hbChen, hbMod⟩
      exact mem_union_right _ (mem_image.mpr ⟨b, hbRight, by omega⟩)
  have hCard : A.card ≤ 2 * R.card := calc
    A.card ≤ (R ∪ R.image (fun b => T - b)).card := card_le_card hSubset
    _ ≤ R.card + (R.image (fun b => T - b)).card := card_union_le _ _
    _ ≤ R.card + R.card := Nat.add_le_add_left card_image_le _
    _ = _ := by omega
  have hCardReal : (A.card : ℝ) ≤ 2 * (R.card : ℝ) := by exact_mod_cast hCard
  unfold pairValue
  calc
    _ = ∑ a ∈ A, ν a * ν (T - a) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro a ha haNot
      by_cases haa : ν a = 0
      · simp [haa]
      · by_cases hab : ν (T - a) = 0
        · simp [hab]
        · exact (haNot (mem_filter.mpr ⟨ha, haa, hab⟩)).elim
    _ ≤ ∑ _a ∈ A, W ^ 2 := by
      apply sum_le_sum
      intro a ha
      obtain ⟨_, hNZ₁, hNZ₂⟩ := mem_filter.mp ha
      rw [pow_two]
      exact mul_le_mul (hWeight a (hSupport a hNZ₁).1) (hWeight _ (hSupport _ hNZ₂).1)
        (hNonneg _) hW
    _ = (A.card : ℝ) * W ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCardReal (sq_nonneg _)

private theorem right_chens_le_hits_add (N : ℕ) :
    (RightChens N).card ≤ (RightWindowFiveHits N).card + 5 := by
  let P := RightChens N
  let A := P.filter (fun p => p + 5 ≤ 2 * N)
  let B := P.filter (fun p => ¬ p + 5 ≤ 2 * N)
  have hA : A.card ≤ (RightWindowFiveHits N).card := by
    apply card_le_card_of_injOn (fun p => p + 5)
    · intro p hp
      obtain ⟨hpR, hpTop⟩ := mem_filter.mp hp
      obtain ⟨hpI, hpChen, hpMod⟩ := mem_filter.mp hpR
      have hpLo := (mem_Icc.mp hpI).1
      change p + 5 ∈ RightWindowFiveHits N
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpTop⟩, (success_at_five hpChen hpMod).1, by omega, ?_⟩
      rwa [show p + 5 - 5 = p by omega]
    · intro p _ q _ h
      change p + 5 = q + 5 at h
      omega
  have hB : B.card ≤ 5 := by
    have hSubset : B ⊆ Icc (2 * N - 4) (2 * N) := by
      intro p hp
      obtain ⟨hpR, hpAbove⟩ := mem_filter.mp hp
      have hpTop := (mem_Icc.mp (mem_filter.mp hpR).1).2
      exact mem_Icc.mpr ⟨by omega, hpTop⟩
    exact (card_le_card hSubset).trans (by rw [Nat.card_Icc]; omega)
  have hAdd : A.card + B.card = P.card := card_filter_add_card_filter_not _
  change P.card ≤ (RightWindowFiveHits N).card + 5
  omega

/-- Every sufficiently large right window contains genuine frozen-task hits with fixed right endpoint five.
The input from the library is the unconditional Fourier estimate for the Chen block weight. -/
theorem right_window_five_hits_subpower (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ) ^ (1 - ε) ≤ ((RightWindowFiveHits N).card : ℝ) := by
  obtain ⟨κ, hκ, _, hBlock⟩ := ChenMinor.block_saving
  let e := min (κ / 16) (ε / 4)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hGap : 0 < 2 * κ - 11 * e := by
    linarith only [hκ, min_le_left (κ / 16) (ε / 4)]
  have hGain : 0 < ε - 3 * e := by
    linarith only [hε, min_le_right (κ / 16) (ε / 4)]
  have hPower := (tendsto_rpow_atTop hGain).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.mp
  filter_upwards [hBlock e he, eventually_quadratic_error κ e he hGap,
    hPower.eventually_ge_atTop 24] with N hBlockN hQuadN hGainN
  obtain ⟨ν, m, u, v, hPositive, hChen, hMinorant, hOutside, hWeight, hFourier, hMain⟩ := hBlockN
  obtain ⟨hN, hQuad⟩ := hQuadN
  let w : ℕ → ℝ := fun a => ν a + m a
  obtain ⟨t, ht, hSmall⟩ := hQuad u w hOutside hWeight hFourier
  let T := 6 * t ^ 2 + 4
  obtain ⟨hT, hTUpper⟩ := (squareBand_geometry hN).2.2 t ht
  have hMod : T % 6 = 4 := by dsimp only [T]; omega
  have hModel := hMain T (by dsimp only [T]; omega) hTUpper hMod
  have hSieve := lower_sieve_pair T ν m u v (fun a => (hPositive a).1)
    (fun a => (hPositive a).2) hMinorant
  have hSmallLo : -(N : ℝ) ^ (1 - e) / 2 ≤ pairValue T u w := by
    have hh := (abs_le.mp hSmall).1
    dsimp only [T]
    linarith only [hh]
  have hPairLo : (N : ℝ) ^ (1 - e) / 2 ≤ pairValue T ν ν := by
    change (N : ℝ) ^ (1 - e) + pairValue T v w ≤ pairValue T m m at hModel
    change pairValue T m m + pairValue T u w - pairValue T v w ≤ pairValue T ν ν at hSieve
    linarith only [hModel, hSieve, hSmallLo]
  have hSupport (a : ℕ) (ha : ν a ≠ 0) : a ∈ Ioc N (2 * N) ∧ 3 < a ∧ LeftEndpoint a := by
    refine ⟨?_, hChen a ha⟩
    by_contra hOut
    exact ha (by linarith only [(hOutside a hOut).2, (hPositive a).1, (hPositive a).2])
  have hν (a : ℕ) (ha : a ∈ Ioc N (2 * N)) : ν a ≤ (N : ℝ) ^ e :=
    (le_add_of_nonneg_right (hPositive a).2).trans ((le_abs_self _).trans (hWeight a ha).2)
  have hPairHi := convolution_le_right_count N T ((N : ℝ) ^ e) (by positivity) hT hMod
    ν (fun a => (hPositive a).1) hSupport hν
  have hPos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hνCount : (N : ℝ) ^ (1 - 3 * e) / 4 ≤ ((RightChens N).card : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * (((N : ℝ) ^ e) ^ 2) by positivity)
    calc
      _ = (N : ℝ) ^ (1 - e) / 2 := by
        rw [← Real.rpow_mul_natCast hPos.le]
        norm_num
        calc
          _ = ((N : ℝ) ^ (1 - 3 * e) * (N : ℝ) ^ (e * 2)) / 2 := by ring
          _ = _ := by rw [← Real.rpow_add hPos, show 1 - 3 * e + e * 2 = 1 - e by ring]
      _ ≤ (2 * ((RightChens N).card : ℝ)) * (((N : ℝ) ^ e) ^ 2) := hPairLo.trans hPairHi
      _ = _ := by ring
  have hGainN' : (24 : ℝ) ≤ (N : ℝ) ^ (ε - 3 * e) := hGainN
  have hMargin : 6 * (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 - 3 * e) / 4 := calc
    _ = (24 * (N : ℝ) ^ (1 - ε)) / 4 := by ring
    _ ≤ ((N : ℝ) ^ (ε - 3 * e) * (N : ℝ) ^ (1 - ε)) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hGainN' (by positivity)) (by norm_num)
    _ = _ := by rw [← Real.rpow_add hPos, show ε - 3 * e + (1 - ε) = 1 - 3 * e by ring]
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hOne := Real.one_le_rpow hN₁ (sub_nonneg.mpr hε₁)
  have hShift : ((RightChens N).card : ℝ) ≤ ((RightWindowFiveHits N).card : ℝ) + 5 := by
    exact_mod_cast right_chens_le_hits_add N
  linarith only [hνCount, hMargin, hOne, hShift]

theorem right_window_hits_subpower (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ) ^ (1 - ε) ≤ ((RightWindowHits N).card : ℝ) := by
  obtain ⟨N₀, h⟩ := right_window_five_hits_subpower ε hε hε₁
  exact ⟨N₀, fun N hN => (h N hN).trans (Nat.cast_le.mpr (card_le_card (right_window_five_subset N)))⟩

private noncomputable def logDenominator (N : ℕ) : ℝ := 1 + Real.log (((3 * N : ℕ) : ℝ) + 1)

private noncomputable def logBlockScale (c K : ℝ) (N : ℕ) : ℝ :=
  c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * ((3 * N : ℕ) : ℝ) /
    (K * logDenominator N) ^ 20

private theorem logDenominator_pos (N : ℕ) : 0 < logDenominator N := by
  have hLog : 0 ≤ Real.log (((3 * N : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  unfold logDenominator
  linarith

private theorem eventually_logDenominator_le (e D : ℝ) (he : 0 < e) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) ∧ logDenominator N ^ 20 ≤ D * (N : ℝ) ^ e := by
  let G : ℝ := 2 + Real.log 4
  have hLog₄ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hG : 0 < G := by dsimp [G]; linarith
  have hSmall := (isLittleO_log_rpow_rpow_atTop (20 : ℝ) he).bound
    (show 0 < D / G ^ 20 by positivity)
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  filter_upwards [hCast.eventually hSmall, hLog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with N hO hNLog hN
  change 1 ≤ Real.log (N : ℝ) at hNLog
  change ‖Real.log (N : ℝ) ^ (20 : ℝ)‖ ≤ D / G ^ 20 * ‖(N : ℝ) ^ e‖ at hO
  rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hNLog) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hO
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hNPos : 0 < (N : ℝ) := by linarith
  have hArg : ((3 * N : ℕ) : ℝ) + 1 ≤ 4 * (N : ℝ) := by
    push_cast
    linarith
  have hLogLe := Real.log_le_log (show 0 < ((3 * N : ℕ) : ℝ) + 1 by positivity) hArg
  rw [Real.log_mul (by norm_num) hNPos.ne'] at hLogLe
  refine ⟨hNLog, ?_⟩
  have hDen : logDenominator N ≤ G * Real.log (N : ℝ) := by
    unfold logDenominator G
    nlinarith only [hLogLe, mul_nonneg (by linarith only [hLog₄] : 0 ≤ 1 + Real.log 4)
      (sub_nonneg.mpr hNLog)]
  calc
    _ ≤ (G * Real.log (N : ℝ)) ^ 20 := pow_le_pow_left₀ (logDenominator_pos N).le hDen _
    _ = G ^ 20 * (Real.log (N : ℝ)) ^ 20 := mul_pow _ _ _
    _ ≤ G ^ 20 * (D / G ^ 20 * (N : ℝ) ^ e) := mul_le_mul_of_nonneg_left hO (by positivity)
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hG.ne')]

/-- The logarithmic block estimate yields many genuine hits with the fixed right endpoint five. -/
theorem right_window_five_hits_log_of_blocks (hBlocks : ChenMinor.LogBlockSaving) :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      a * (N : ℝ) / (1 + Real.log (((3 * N : ℕ) : ℝ) + 1)) ^ 20 ≤
        ((RightWindowFiveHits N).card : ℝ) := by
  obtain ⟨κ, hκ, _, c, K, hc, hK, hBlock⟩ := hBlocks
  let e : ℝ := κ / 16
  have he : 0 < e := by dsimp [e]; positivity
  have hGap : 0 < 2 * κ - 11 * e := by dsimp [e]; linarith
  have hKPos : 0 < K := zero_lt_one.trans_le hK
  let A : ℝ := 3 * c / (4 * K ^ 20)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A / 2, by positivity, eventually_atTop.mp ?_⟩
  have hGrowth := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBlock e he, eventually_quadratic_error κ e he hGap,
    eventually_logDenominator_le e (c / K ^ 20) he (by positivity),
    eventually_logDenominator_le (1 / 2) 1 (by norm_num) zero_lt_one,
    hGrowth.eventually_ge_atTop (10 / A)] with N hBlockN hQuadN hDenSmall hDenHalf hGrowthN
  obtain ⟨ν, m, u, v, hPositive, hChen, hMinorant, hOutside, hWeight, hFourier, hLogWeight, hMain⟩ := hBlockN
  obtain ⟨hN, hQuad⟩ := hQuadN
  let w : ℕ → ℝ := fun n => ν n + m n
  obtain ⟨t, ht, hError⟩ := hQuad u w hOutside hWeight hFourier
  let T := 6 * t ^ 2 + 4
  obtain ⟨hT, hTUpper⟩ := (squareBand_geometry hN).2.2 t ht
  have hMod : T % 6 = 4 := by dsimp [T]; omega
  have hModel := hMain T (by dsimp only [T]; omega) hTUpper hMod
  change logBlockScale c K N + pairValue T v w ≤ pairValue T m m at hModel
  have hSieve := lower_sieve_pair T ν m u v (fun a => (hPositive a).1)
    (fun a => (hPositive a).2) hMinorant
  change pairValue T m m + pairValue T u w - pairValue T v w ≤ pairValue T ν ν at hSieve
  have hErrLo : -(N : ℝ) ^ (1 - e) / 2 ≤ pairValue T u w := by
    have h := (abs_le.mp hError).1
    dsimp only [T]
    linarith only [h]
  have hNPos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTriple : ((3 * N : ℕ) : ℝ) = 3 * (N : ℝ) := by push_cast; rfl
  let W := Real.log ((3 * N : ℕ) : ℝ)
  have hW₁ : 1 ≤ W := hDenSmall.1.trans (Real.log_le_log hNPos (by rw [hTriple]; linarith))
  have hW : 0 < W := zero_lt_one.trans_le hW₁
  have hD : 0 < logDenominator N := logDenominator_pos N
  have hBlockDen : (K * logDenominator N) ^ 20 ≤ c * (N : ℝ) ^ e := by
    rw [mul_pow]
    calc
      _ ≤ K ^ 20 * (c / K ^ 20 * (N : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left hDenSmall.2 (by positivity)
      _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hKPos.ne')]
  have hFloor : (N : ℝ) ^ (1 - e) ≤ logBlockScale c K N := by
    apply (le_div_iff₀ (show 0 < (K * logDenominator N) ^ 20 by positivity)).2
    calc
      _ ≤ (N : ℝ) ^ (1 - e) * (c * (N : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_left hBlockDen (by positivity)
      _ = c * ((N : ℝ) ^ (1 - e) * (N : ℝ) ^ e) := by ring
      _ = c * (N : ℝ) := by rw [← Real.rpow_add hNPos, sub_add_cancel, Real.rpow_one]
      _ ≤ c * W ^ 2 * ((3 * N : ℕ) : ℝ) := by
        rw [hTriple]
        have hW₂ : 1 ≤ W ^ 2 := by
          simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hW₁ 2
        calc
          _ ≤ c * (3 * (N : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hc.le
          _ = c * 1 * (3 * (N : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW₂ hc.le) (by positivity)
  have hPairLo : logBlockScale c K N / 2 ≤ pairValue T ν ν := by
    linarith only [hModel, hSieve, hErrLo, hFloor]
  have hSupport (a : ℕ) (ha : ν a ≠ 0) : a ∈ Ioc N (2 * N) ∧ 3 < a ∧ LeftEndpoint a := by
    refine ⟨?_, hChen a ha⟩
    by_contra hOut
    exact ha (by linarith only [(hOutside a hOut).2, (hPositive a).1, (hPositive a).2])
  have hPairHi := convolution_le_right_count N T W hW.le hT hMod ν
    (fun a => (hPositive a).1) hSupport (fun a _ => hLogWeight a)
  have hCount : A * (N : ℝ) / logDenominator N ^ 20 ≤ ((RightChens N).card : ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * W ^ 2 by positivity)
    calc
      _ = logBlockScale c K N / 2 := by
        change (3 * c / (4 * K ^ 20)) * (N : ℝ) / logDenominator N ^ 20 * (2 * W ^ 2) =
          c * W ^ 2 * ((3 * N : ℕ) : ℝ) / (K * logDenominator N) ^ 20 / 2
        rw [hTriple, mul_pow K]
        field_simp [ne_of_gt hKPos, ne_of_gt hD]
        ring
      _ ≤ (2 * ((RightChens N).card : ℝ)) * W ^ 2 := hPairLo.trans hPairHi
      _ = _ := by ring
  have hGrowthN' : 10 / A ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hGrowthN
  have hMargin : 10 ≤ A * (N : ℝ) / logDenominator N ^ 20 := by
    apply (le_div_iff₀ (pow_pos hD _)).2
    have hDen : logDenominator N ^ 20 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by simpa using hDenHalf.2
    calc
      _ ≤ 10 * (N : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hDen (by norm_num)
      _ ≤ ((N : ℝ) ^ (1 / 2 : ℝ) * A) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hA).mp hGrowthN') (by positivity)
      _ = A * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hNPos]; norm_num
  have hShift : ((RightChens N).card : ℝ) ≤ ((RightWindowFiveHits N).card : ℝ) + 5 := by
    exact_mod_cast right_chens_le_hits_add N
  change (A / 2) * (N : ℝ) / logDenominator N ^ 20 ≤ ((RightWindowFiveHits N).card : ℝ)
  rw [show (A / 2) * (N : ℝ) / logDenominator N ^ 20 =
    (A * (N : ℝ) / logDenominator N ^ 20) / 2 by ring]
  linarith only [hCount, hMargin, hShift]

theorem right_window_hits_log_of_blocks (hBlocks : ChenMinor.LogBlockSaving) :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      a * (N : ℝ) / (1 + Real.log (((3 * N : ℕ) : ℝ) + 1)) ^ 20 ≤
        ((RightWindowHits N).card : ℝ) := by
  obtain ⟨a, ha, N₀, hN₀⟩ := right_window_five_hits_log_of_blocks hBlocks
  exact ⟨a, ha, N₀, fun N hN => (hN₀ N hN).trans
    (Nat.cast_le.mpr (card_le_card (right_window_five_subset N)))⟩

theorem right_window_five_hits_log :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      a * (N : ℝ) / (1 + Real.log (((3 * N : ℕ) : ℝ) + 1)) ^ 20 ≤
        ((RightWindowFiveHits N).card : ℝ) :=
  right_window_five_hits_log_of_blocks ChenMinor.logarithmic_block

theorem right_window_hits_log :
    ∃ a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      a * (N : ℝ) / (1 + Real.log (((3 * N : ℕ) : ℝ) + 1)) ^ 20 ≤
        ((RightWindowHits N).card : ℝ) :=
  right_window_hits_log_of_blocks ChenMinor.logarithmic_block

#print axioms compatible_mod_one_fifty
#print axioms finite_shifts_zero_density
#print axioms frozen_lifted_count
#print axioms frozen_one_triple_infinite
#print axioms right_window_five_hits_subpower
#print axioms right_window_hits_subpower
#print axioms right_window_five_hits_log
#print axioms right_window_hits_log

end Sol39ChenObstruction
