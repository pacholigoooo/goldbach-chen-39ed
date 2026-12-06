import GapSixNecessary

/-! Exact cofactor certificates for an averaged shift input to 39ed. -/

namespace Chen39CofactorShift

open Finset Sol39Chen

def liftValue (d q : ℕ) : ℕ := d * q - 2

private theorem prime_of_factor_length_one {m : ℕ} (hm : 1 < m)
    (h : m.primeFactorsList.length = 1) : m.Prime := by
  obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
  have hPrime := Nat.prime_of_mem_primeFactorsList (n := m) (p := p) (by simp [hp])
  have hProd := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have hpEq : p = m := by simpa [hp] using hProd
  exact hpEq ▸ hPrime

private theorem factor_length_pos {m : ℕ} (hm : 1 < m) : 0 < m.primeFactorsList.length :=
  List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr hm)

theorem prime_cofactors {d q : ℕ} (hd : 1 < d) (hq : 1 < q)
    (h : ChenPrime (liftValue d q)) : d.Prime ∧ q.Prime := by
  have hLarge := Nat.mul_le_mul (show 2 ≤ d by omega) (show 2 ≤ q by omega)
  have hShift : liftValue d q + 2 = d * q := Nat.sub_add_cancel (by omega)
  have hP2 := h.2
  rw [hShift] at hP2
  have hLen := (Nat.perm_primeFactorsList_mul (show d ≠ 0 by omega) (show q ≠ 0 by omega)).length_eq
  rw [List.length_append] at hLen
  have hdPos := factor_length_pos hd
  have hqPos := factor_length_pos hq
  exact ⟨prime_of_factor_length_one hd (by omega), prime_of_factor_length_one hq (by omega)⟩

theorem liftValue_add_six {d q : ℕ} (hd : 1 < d) (hq : 1 < q) :
    liftValue d (q + 6) = liftValue d q + 6 * d := by
  have hLarge := Nat.mul_le_mul (show 2 ≤ d by omega) (show 2 ≤ q by omega)
  rw [liftValue, liftValue, Nat.mul_add, Nat.mul_comm d 6]
  omega

/-- The two lifted endpoints give the exact primes at distance six. -/
theorem prime_pair_of_lifted_pair {d q : ℕ} (hd : 1 < d) (hq : 1 < q)
    (h₀ : ChenPrime (liftValue d q)) (h₆ : ChenPrime (liftValue d q + 6 * d)) :
    q.Prime ∧ (q + 6).Prime := by
  rw [← liftValue_add_six hd hq] at h₆
  exact ⟨(prime_cofactors hd hq h₀).2, (prime_cofactors hd (by omega) h₆).2⟩

/-- A certificate for an auxiliary shift, with at most its fixed factor five removed. -/
def ShiftCertificate (d m : ℕ) : Prop :=
  ∃ u : ℕ, 1 < u ∧ (m = u ∨ m = 5 * u) ∧ ChenPrime (liftValue d u)

private theorem factor_length_of_prime_mul {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    (a * b).primeFactorsList.length = 2 := by
  have hLen := (Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq
  simpa [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb] using hLen

private theorem chen_of_prime_add_two_eq_mul {p a b : ℕ} (hp : p.Prime) (ha : a.Prime)
    (hb : b.Prime) (he : p + 2 = a * b) : ChenPrime p :=
  ⟨hp, by rw [he, factor_length_of_prime_mul ha hb]⟩

theorem at_most_two_of_shiftCertificate {d m : ℕ} (hd : 1 < d) (h : ShiftCertificate d m) :
    m.primeFactorsList.length ≤ 2 := by
  obtain ⟨u, hu, hm, hc⟩ := h
  have hPrime := (prime_cofactors hd hu hc).2
  rcases hm with rfl | rfl
  · simp [Nat.primeFactorsList_prime hPrime]
  · exact (factor_length_of_prime_mul (by decide : Nat.Prime 5) hPrime).le

/-- The same `q` is decoded from a pair at gap `6*d`. Its two auxiliary shifts have
    their own cofactor certificates. -/
def CofactorRepresentation (d n : ℕ) : Prop :=
  ∃ p q : ℕ, p + q = n ∧ ChenPrime p ∧ 1 < q ∧ ChenPrime (liftValue d q) ∧
    ChenPrime (liftValue d q + 6 * d) ∧
    (∃ e > 1, ShiftCertificate e (q + 2)) ∧ (∃ f > 1, ShiftCertificate f (q + 6 + 2))

theorem shared_of_cofactorRepresentation {d n : ℕ} (hd : 1 < d)
    (h : CofactorRepresentation d n) : HasRepresentation n := by
  obtain ⟨p, q, hsum, hp, hq, h₀, h₆, ⟨e, he, h₂⟩, ⟨f, hf, h₈⟩⟩ := h
  have hPrimes := prime_pair_of_lifted_pair hd hq h₀ h₆
  have hDiff : n - p = q := by omega
  refine ⟨p, mem_range.mpr (by omega), hp, ?_, ?_⟩ <;> rw [hDiff]
  · exact ⟨hPrimes.1, at_most_two_of_shiftCertificate he h₂⟩
  · exact ⟨hPrimes.2, at_most_two_of_shiftCertificate hf h₈⟩

private theorem liftValue_product_mod_three_ne {d u : ℕ} (hd : 3 < d) (hu : 1 < u)
    (hp : (liftValue d u).Prime) : (d * u) % 3 ≠ 2 := by
  have hLarge := Nat.mul_le_mul (show 4 ≤ d by omega) (show 2 ≤ u by omega)
  have hValue : 3 < liftValue d u := by unfold liftValue; omega
  have hShift : liftValue d u + 2 = d * u := Nat.sub_add_cancel (by omega)
  intro hMod
  have hZero : liftValue d u % 3 = 0 := by omega
  obtain h | h := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hZero) <;> omega

theorem no_unstripped_auxiliary_with_same_multiplier {d q : ℕ} (hd : 3 < d) (hq : q % 6 = 5)
    (h₀ : ChenPrime (liftValue d q)) :
    ¬ChenPrime (liftValue d (q + 2)) ∧ ¬ChenPrime (liftValue d (q + 6 + 2)) := by
  have hqTwo : 1 < q := by omega
  have hPrime := (prime_cofactors (by omega) hqTwo h₀).1
  have hdZero : d % 3 ≠ 0 := by
    intro hz
    obtain h | h := hPrime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz) <;> omega
  have hdOne : d % 3 ≠ 1 := by
    intro hOne
    apply liftValue_product_mod_three_ne hd hqTwo h₀.1
    rw [Nat.mul_mod, hOne, show q % 3 = 2 by omega]
  have hdTwo : d % 3 = 2 := by omega
  constructor <;> intro hChen
  · apply liftValue_product_mod_three_ne hd (by omega) hChen.1
    rw [Nat.mul_mod, hdTwo, show (q + 2) % 3 = 1 by omega]
  · apply liftValue_product_mod_three_ne hd (by omega) hChen.1
    rw [Nat.mul_mod, hdTwo, show (q + 6 + 2) % 3 = 1 by omega]

/-- Removing a single factor five where present cannot make a common multiplier work
    for both auxiliary shifts. At least one of the two auxiliaries is unstripped. -/
theorem same_multiplier_obstruction {d q : ℕ} (hd : 3 < d) (hq : q % 6 = 5)
    (h₀ : ChenPrime (liftValue d q)) (h₂ : ShiftCertificate d (q + 2))
    (h₈ : ShiftCertificate d (q + 6 + 2)) : False := by
  obtain ⟨hRaw₂, hRaw₈⟩ := no_unstripped_auxiliary_with_same_multiplier hd hq h₀
  obtain ⟨u, _, hu, huChen⟩ := h₂
  obtain ⟨v, _, hv, hvChen⟩ := h₈
  rcases hu with hu | hu
  · exact hRaw₂ (hu ▸ huChen)
  · rcases hv with hv | hv
    · exact hRaw₈ (hv ▸ hvChen)
    · omega

def frozenFailures (X : ℕ) : Finset ℕ :=
  {n ∈ Icc (X + X / 2 + 1) (2 * X) | n % 6 = 4 ∧ ¬HasRepresentation n}

noncomputable def cofactorFailures (d X : ℕ) : Finset ℕ := by
  classical
  exact {n ∈ Icc (X + X / 2 + 1) (2 * X) | n % 6 = 4 ∧ ¬CofactorRepresentation d n}

theorem frozen_failures_subset {d X : ℕ} (hd : 1 < d) :
    frozenFailures X ⊆ cofactorFailures d X := by
  classical
  intro n hn
  simp only [frozenFailures, cofactorFailures, mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.1, fun h => hn.2.2 (shared_of_cofactorRepresentation hd h)⟩

theorem failures_times_multipliers_le_sum (X : ℕ) (D : Finset ℕ) (hD : ∀ d ∈ D, 1 < d) :
    (D.card : ℝ) * ((frozenFailures X).card : ℝ) ≤
      ∑ d ∈ D, ((cofactorFailures d X).card : ℝ) := by
  calc
    (D.card : ℝ) * ((frozenFailures X).card : ℝ) =
        ∑ _d ∈ D, ((frozenFailures X).card : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ d ∈ D, ((cofactorFailures d X).card : ℝ) :=
      sum_le_sum fun d hd => Nat.cast_le.mpr (card_le_card (frozen_failures_subset (hD d hd)))

def CofactorAveragePower : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ∃ D : Finset ℕ, D.Nonempty ∧ (∀ d ∈ D, 1 < d) ∧
      (∑ d ∈ D, ((cofactorFailures d X).card : ℝ)) ≤ (D.card : ℝ) * (C * (X : ℝ) ^ (1 - δ))

theorem frozen_of_cofactorAveragePower (h : CofactorAveragePower) : FrozenRightBound := by
  obtain ⟨δ, C, hδ, hδ', hC, X₀, h⟩ := h
  refine ⟨δ, C, hδ, hδ', hC, X₀, ?_⟩
  intro X hX
  obtain ⟨D, hD, hLarge, hMean⟩ := h X hX
  change ((frozenFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)
  exact le_of_mul_le_mul_left ((failures_times_multipliers_le_sum X D hLarge).trans hMean)
    (Nat.cast_pos.mpr (card_pos.mpr hD))

theorem cofactor_example : CofactorRepresentation 5 28 := by
  have hEleven : ChenPrime 11 := by
    refine ⟨by decide, ?_⟩
    rw [show 11 + 2 = (13 : ℕ) by decide, Nat.primeFactorsList_prime (by decide : Nat.Prime 13)]
    decide
  refine ⟨11, 17, by decide, hEleven, by decide, ?_, ?_,
    ⟨7, by decide, 19, by decide, Or.inl rfl, ?_⟩,
    ⟨5, by decide, 5, by decide, Or.inr rfl, ?_⟩⟩
  · apply chen_of_prime_add_two_eq_mul (p := 83) (a := 5) (b := 17) <;> decide
  · apply chen_of_prime_add_two_eq_mul (p := 113) (a := 5) (b := 23) <;> decide
  · apply chen_of_prime_add_two_eq_mul (p := 131) (a := 7) (b := 19) <;> decide
  · apply chen_of_prime_add_two_eq_mul (p := 23) (a := 5) (b := 5) <;> decide

/-- A true Chen pair at the lifted gap can lose the Chen condition on descent. -/
theorem lifted_pair_can_lose_chen :
    ChenPrime (liftValue 17 167) ∧ ChenPrime (liftValue 17 167 + 6 * 17) ∧ ¬ChenPrime (167 + 6) := by
  refine ⟨?_, ?_, ?_⟩
  · apply chen_of_prime_add_two_eq_mul (p := 2837) (a := 17) (b := 167) <;> norm_num
  · apply chen_of_prime_add_two_eq_mul (p := 2939) (a := 17) (b := 173) <;> norm_num
  · intro hChen
    have hLen := (Nat.perm_primeFactorsList_mul (by decide : (5 : ℕ) ≠ 0) (by decide : (35 : ℕ) ≠ 0)).length_eq
    have hLen35 : (35 : ℕ).primeFactorsList.length = 2 :=
      factor_length_of_prime_mul (by decide : Nat.Prime 5) (by decide : Nat.Prime 7)
    rw [List.length_append, Nat.primeFactorsList_prime (by decide : Nat.Prime 5), hLen35] at hLen
    change (175 : ℕ).primeFactorsList.length = 3 at hLen
    have hSmall : (175 : ℕ).primeFactorsList.length ≤ 2 := hChen.2
    omega

#print axioms prime_pair_of_lifted_pair
#print axioms same_multiplier_obstruction
#print axioms frozen_of_cofactorAveragePower
#print axioms cofactor_example
#print axioms lifted_pair_can_lose_chen

end Chen39CofactorShift
