import RightWindowHits

/-!
# Fixed real right endpoints for moduli with at most two large prime divisors
-/

namespace ChenTwoPrimeCover

open Finset Sol39ChenObstruction

def endpoints : Finset ℕ := {5, 11, 17, 23, 41, 47, 107}

private def baseChoices : Finset ℕ := {5, 11, 17, 23, 41}
private def sevenChoices : Finset ℕ := {5, 17, 107}
private def otherChoices : Finset ℕ := {5, 17, 47}

/-- The left summand and its shift by two both avoid the prime `ell`. -/
def Avoids (n ell q : ℕ) : Prop := q % ell ≠ n % ell ∧ q % ell ≠ (n + 2) % ell

instance (n ell q : ℕ) : Decidable (Avoids n ell q) := inferInstanceAs (Decidable (_ ∧ _))

private theorem prime_has_P2 {p : ℕ} (hp : p.Prime) : P2 p := by
  change p.primeFactorsList.length ≤ 2
  rw [Nat.primeFactorsList_prime hp]
  simp

private theorem two_primes_have_P2 {p r : ℕ} (hp : p.Prime) (hr : r.Prime) : P2 (p * r) := by
  have h := (Nat.perm_primeFactorsList_mul hp.ne_zero hr.ne_zero).length_eq
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hr] at h
  exact h.le

theorem endpoints_bound {q : ℕ} (hq : q ∈ endpoints) : q ≤ 107 := by
  simp only [endpoints, mem_insert, mem_singleton] at hq
  omega

theorem endpoints_verified {q : ℕ} (hq : q ∈ endpoints) : RightEndpoint q ∧ q % 6 = 5 := by
  simp only [endpoints, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨⟨by decide, prime_has_P2 (p := 7) (by decide)⟩,
      by decide, prime_has_P2 (p := 13) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, prime_has_P2 (p := 13) (by decide)⟩,
      by decide, prime_has_P2 (p := 19) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, prime_has_P2 (p := 19) (by decide)⟩,
      by decide, two_primes_have_P2 (p := 5) (r := 5) (by decide) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, two_primes_have_P2 (p := 5) (r := 5) (by decide) (by decide)⟩,
      by decide, prime_has_P2 (p := 31) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, prime_has_P2 (p := 43) (by decide)⟩,
      by decide, two_primes_have_P2 (p := 7) (r := 7) (by decide) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, two_primes_have_P2 (p := 7) (r := 7) (by decide) (by decide)⟩,
      by decide, two_primes_have_P2 (p := 5) (r := 11) (by decide) (by decide)⟩, by decide⟩
  · exact ⟨⟨⟨by decide, prime_has_P2 (p := 109) (by decide)⟩,
      by decide, two_primes_have_P2 (p := 5) (r := 23) (by decide) (by decide)⟩, by decide⟩

private theorem base_differences {a b : ℕ} (ha : a ∈ baseChoices) (hb : b ∈ baseChoices) (hab : a < b) :
    b - a ∣ 360 := by
  simp only [baseChoices, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> first | decide | omega

private theorem other_differences {a b : ℕ} (ha : a ∈ otherChoices) (hb : b ∈ otherChoices) (hab : a < b) :
    b - a ∣ 420 := by
  simp only [otherChoices, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | decide | omega

private theorem injOn_mod_of_differences {S : Finset ℕ} {ell D : ℕ} (h : ¬ ell ∣ D)
    (hDiff : ∀ ⦃a b : ℕ⦄, a ∈ S → b ∈ S → a < b → b - a ∣ D) :
    Set.InjOn (fun q : ℕ => q % ell) (S : Set ℕ) := by
  intro a ha b hb hEq
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact (h ((Nat.modEq_iff_dvd' hlt.le).mp hEq |>.trans (hDiff ha hb hlt))).elim
  · exact heq
  · exact (h ((Nat.modEq_iff_dvd' hgt.le).mp hEq.symm |>.trans (hDiff hb ha hgt))).elim

private theorem prime_ge_seven {ell : ℕ} (hp : ell.Prime) (h₅ : 5 ≤ ell) (hne : ell ≠ 5) : 7 ≤ ell := by
  have h₆ : ell ≠ 6 := fun h => (by decide : ¬ (6 : ℕ).Prime) (h ▸ hp)
  omega

private theorem prime_not_dvd_360 {ell : ℕ} (hp : ell.Prime) (h₇ : 7 ≤ ell) : ¬ ell ∣ 360 := by
  intro h
  change ell ∣ (2 ^ 3 * 3 ^ 2) * 5 at h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) h
    omega

private theorem prime_not_dvd_420 {ell : ℕ} (hp : ell.Prime) (h₇ : 7 ≤ ell) (hne : ell ≠ 7) : ¬ ell ∣ 420 := by
  intro h
  change ell ∣ 60 * 7 at h
  rcases hp.dvd_mul.mp h with h | h
  · exact prime_not_dvd_360 hp h₇ (h.trans (by decide))
  · have := Nat.le_of_dvd (by decide : 0 < 7) h
    omega

private theorem base_injOn {ell : ℕ} (hp : ell.Prime) (h₇ : 7 ≤ ell) :
    Set.InjOn (fun q : ℕ => q % ell) (baseChoices : Set ℕ) :=
  injOn_mod_of_differences (prime_not_dvd_360 hp h₇) (fun _ _ ha hb hab => base_differences ha hb hab)

private theorem seven_injOn : Set.InjOn (fun q : ℕ => q % 7) (sevenChoices : Set ℕ) := by
  intro a ha b hb he
  change a % 7 = b % 7 at he
  simp only [mem_coe, sevenChoices, mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> omega

private def badChoices (S : Finset ℕ) (n ell : ℕ) : Finset ℕ := S.filter (fun q => ¬ Avoids n ell q)

private theorem card_bad_choices_le_two (S : Finset ℕ) (n ell : ℕ)
    (hinj : Set.InjOn (fun q : ℕ => q % ell) (S : Set ℕ)) : (badChoices S n ell).card ≤ 2 := by
  refine (card_le_card_of_injOn (fun q : ℕ => q % ell) (t := {n % ell, (n + 2) % ell}) ?_ ?_).trans card_le_two
  · intro q hq
    have hBad := (mem_filter.mp hq).2
    simp only [Avoids, not_and_or, not_not] at hBad
    change q % ell ∈ ({n % ell, (n + 2) % ell} : Finset ℕ)
    simpa only [mem_insert, mem_singleton] using hBad
  · intro q hq r hr he
    exact hinj (mem_filter.mp hq).1 (mem_filter.mp hr).1 he

private theorem choose_outside_bads (n : ℕ) (S L : Finset ℕ) (hCard : 2 * L.card < S.card)
    (hinj : ∀ ell ∈ L, Set.InjOn (fun q : ℕ => q % ell) (S : Set ℕ)) :
    ∃ q ∈ S, ∀ ell ∈ L, Avoids n ell q := by
  let B := L.biUnion (badChoices S n)
  have hB : B.card ≤ 2 * L.card := calc
    _ ≤ ∑ ell ∈ L, (badChoices S n ell).card := card_biUnion_le
    _ ≤ ∑ _ell ∈ L, (2 : ℕ) := sum_le_sum (fun ell he => card_bad_choices_le_two S n ell (hinj ell he))
    _ = _ := by simp [Nat.mul_comm]
  obtain ⟨q, hq, hNot⟩ := exists_mem_notMem_of_card_lt_card (hB.trans_lt hCard)
  refine ⟨q, hq, fun ell he => ?_⟩
  by_contra h
  exact hNot (mem_biUnion.mpr ⟨ell, he, mem_filter.mpr ⟨hq, h⟩⟩)

private theorem base_safe_five_card {n : ℕ} (hn : n % 5 ≠ 1) :
    2 < (baseChoices.filter (Avoids n 5)).card := by
  have hAdd : (n + 2) % 5 = (n % 5 + 2) % 5 := by omega
  have hCases : n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  have hFilter : baseChoices.filter (Avoids n 5) = baseChoices.filter (Avoids (n % 5) 5) := by
    ext q
    simp only [mem_filter, Avoids, Nat.mod_mod, hAdd]
  rw [hFilter]
  rcases hCases with hr | hr | hr | hr <;> rw [hr] <;> decide

private theorem mixed_safe_five {n q : ℕ} (hn : n % 5 = 1) (hq : q ∈ sevenChoices ∨ q ∈ otherChoices) :
    Avoids n 5 q := by
  have hAdd : (n + 2) % 5 = 3 := by omega
  simp only [Avoids, hn, hAdd]
  simp only [sevenChoices, otherChoices, mem_insert, mem_singleton] at hq
  rcases hq with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> decide

/-- A single true right endpoint avoids every large prime from a set of at most two. -/
theorem choose_avoiding_primes (n : ℕ) (L : Finset ℕ)
    (hPrimes : ∀ ell ∈ L, ell.Prime ∧ 5 ≤ ell) (hCard : L.card ≤ 2) :
    ∃ q ∈ endpoints, RightEndpoint q ∧ q % 6 = 5 ∧ ∀ ell ∈ L, Avoids n ell q := by
  have hBase : baseChoices ⊆ endpoints := by decide
  by_cases hFive : 5 ∈ L
  · let L' := L.erase 5
    have hOne : L'.card ≤ 1 := by
      rw [show L'.card = L.card - 1 from card_erase_of_mem hFive]
      omega
    have hBig (ell : ℕ) (hell : ell ∈ L') : ell.Prime ∧ 7 ≤ ell := by
      obtain ⟨hne, he⟩ := mem_erase.mp hell
      exact ⟨(hPrimes ell he).1, prime_ge_seven (hPrimes ell he).1 (hPrimes ell he).2 hne⟩
    have hChoose : ∃ q ∈ endpoints, Avoids n 5 q ∧ ∀ ell ∈ L', Avoids n ell q := by
      by_cases hRes : n % 5 = 1
      · by_cases hSeven : 7 ∈ L'
        · have hInj (ell : ℕ) (hell : ell ∈ L') : Set.InjOn (fun q : ℕ => q % ell) (sevenChoices : Set ℕ) := by
            rw [card_le_one] at hOne
            rw [hOne ell hell 7 hSeven]
            exact seven_injOn
          obtain ⟨q, hq, hAvoid⟩ := choose_outside_bads n sevenChoices L'
            (by
              have h : sevenChoices.card = 3 := by decide
              omega) hInj
          have hS : sevenChoices ⊆ endpoints := by decide
          exact ⟨q, hS hq, mixed_safe_five hRes (Or.inl hq), hAvoid⟩
        · have hInj (ell : ℕ) (hell : ell ∈ L') : Set.InjOn (fun q : ℕ => q % ell) (otherChoices : Set ℕ) := by
            have hne : ell ≠ 7 := fun h => hSeven (h ▸ hell)
            exact injOn_mod_of_differences (prime_not_dvd_420 (hBig ell hell).1 (hBig ell hell).2 hne)
              (fun _ _ ha hb hab => other_differences ha hb hab)
          obtain ⟨q, hq, hAvoid⟩ := choose_outside_bads n otherChoices L'
            (by
              have h : otherChoices.card = 3 := by decide
              omega) hInj
          have hS : otherChoices ⊆ endpoints := by decide
          exact ⟨q, hS hq, mixed_safe_five hRes (Or.inr hq), hAvoid⟩
      · let S := baseChoices.filter (Avoids n 5)
        have hBound : 2 < S.card := base_safe_five_card hRes
        have hInj (ell : ℕ) (hell : ell ∈ L') : Set.InjOn (fun q : ℕ => q % ell) (S : Set ℕ) :=
          (base_injOn (hBig ell hell).1 (hBig ell hell).2).mono fun _ h => (mem_filter.mp h).1
        obtain ⟨q, hq, hAvoid⟩ := choose_outside_bads n S L' (by omega) hInj
        exact ⟨q, hBase (mem_filter.mp hq).1, (mem_filter.mp hq).2, hAvoid⟩
    obtain ⟨q, hq, h₅, hRest⟩ := hChoose
    refine ⟨q, hq, (endpoints_verified hq).1, (endpoints_verified hq).2, fun ell hell => ?_⟩
    by_cases he : ell = 5
    · simpa [he] using h₅
    · exact hRest ell (mem_erase.mpr ⟨he, hell⟩)
  · have hInj (ell : ℕ) (hell : ell ∈ L) : Set.InjOn (fun q : ℕ => q % ell) (baseChoices : Set ℕ) := by
      have hne : ell ≠ 5 := fun h => hFive (h ▸ hell)
      exact base_injOn (hPrimes ell hell).1 (prime_ge_seven (hPrimes ell hell).1 (hPrimes ell hell).2 hne)
    have hBaseCard : baseChoices.card = 5 := by decide
    obtain ⟨q, hq, hAvoid⟩ := choose_outside_bads n baseChoices L (by omega) hInj
    exact ⟨q, hBase hq, (endpoints_verified (hBase hq)).1, (endpoints_verified (hBase hq)).2, hAvoid⟩

theorem choose_for_two_primes (n : ℕ) {ell₁ ell₂ : ℕ} (h₁ : ell₁.Prime) (h₂ : ell₂.Prime)
    (h₁₅ : 5 ≤ ell₁) (h₂₅ : 5 ≤ ell₂) :
    ∃ q ∈ endpoints, RightEndpoint q ∧ q % 6 = 5 ∧ Avoids n ell₁ q ∧ Avoids n ell₂ q := by
  have hp (ell : ℕ) (he : ell ∈ ({ell₁, ell₂} : Finset ℕ)) : ell.Prime ∧ 5 ≤ ell := by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨h₁, h₁₅⟩
    · exact ⟨h₂, h₂₅⟩
  obtain ⟨q, hq, hRight, hSix, hAvoid⟩ := choose_avoiding_primes n {ell₁, ell₂} hp card_le_two
  exact ⟨q, hq, hRight, hSix, hAvoid ell₁ (by simp), hAvoid ell₂ (by simp)⟩

private theorem not_dvd_left_product {n q ell : ℕ} (hq : q ≤ n) (hp : ell.Prime)
    (hAvoid : Avoids n ell q) : ¬ ell ∣ (n - q) * (n - q + 2) := by
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · apply hAvoid.1
    simpa only [Nat.sub_add_cancel hq, zero_add, Nat.ModEq] using ((Nat.modEq_zero_iff_dvd.mpr h).add_right q).symm
  · apply hAvoid.2
    have hSum : n - q + 2 + q = n + 2 := by omega
    simpa only [hSum, zero_add, Nat.ModEq] using ((Nat.modEq_zero_iff_dvd.mpr h).add_right q).symm

/-- The actual left complement has no prohibited prime divisor, with no squarefreeness needed on `d`. -/
theorem choose_large_target_coprime {n d : ℕ} (hd : 0 < d) (hn : n % 6 = 4) (hBig : 107 ≤ n)
    (hCard : (d.primeFactors.filter (fun ell => 5 ≤ ell)).card ≤ 2) :
    ∃ q ∈ endpoints, RightEndpoint q ∧ q % 6 = 5 ∧ q ≤ n ∧ ((n - q) * (n - q + 2)).Coprime d := by
  let L := d.primeFactors.filter (fun ell => 5 ≤ ell)
  have hPrimes (ell : ℕ) (hell : ell ∈ L) : ell.Prime ∧ 5 ≤ ell :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hell).1, (mem_filter.mp hell).2⟩
  obtain ⟨q, hq, hRight, hSix, hAvoid⟩ := choose_avoiding_primes n L hPrimes hCard
  have hLe := (endpoints_bound hq).trans hBig
  refine ⟨q, hq, hRight, hSix, hLe, ?_⟩
  apply Nat.coprime_of_dvd'
  intro ell hp hDvd hDivD
  by_cases hLarge : 5 ≤ ell
  · have hIn : ell ∈ L := mem_filter.mpr ⟨hp.mem_primeFactors hDivD hd.ne', hLarge⟩
    exact (not_dvd_left_product hLe hp (hAvoid ell hIn) hDvd).elim
  · have hFour : ell ≠ 4 := fun h => (by decide : ¬ (4 : ℕ).Prime) (h ▸ hp)
    have hSmall : ell = 2 ∨ ell = 3 := by have := hp.two_le; omega
    have hLeft : (n - q) % 6 = 5 := by omega
    rcases hp.dvd_mul.mp hDvd with hDvd | hDvd <;> rw [Nat.dvd_iff_mod_eq_zero] at hDvd <;>
      rcases hSmall with rfl | rfl <;> omega

/-- A left representative compatible with both the target residue and the class five modulo six. -/
theorem choose_admissible_left {n d : ℕ} (hd : 0 < d) (hn : n % 6 = 4)
    (hCard : (d.primeFactors.filter (fun ell => 5 ≤ ell)).card ≤ 2) :
    ∃ q ∈ endpoints, RightEndpoint q ∧ q % 6 = 5 ∧
      ∃ a : ℕ, a % 6 = 5 ∧ (a + q) % d = n % d ∧ (a * (a + 2)).Coprime d := by
  let m := n + 642 * d
  have hBig : 107 ≤ m := by dsimp [m]; omega
  have hm₆ : m % 6 = 4 := by dsimp [m]; omega
  have hm : m % d = n % d := by simp [m, Nat.mul_comm]
  obtain ⟨q, hq, hRight, hSix, hLe, hCo⟩ := choose_large_target_coprime hd hm₆ hBig hCard
  refine ⟨q, hq, hRight, hSix, m - q, by omega, ?_, hCo⟩
  rwa [Nat.sub_add_cancel hLe]

/-- Select a fixed genuine right endpoint and a compatible reduced representative. -/
theorem choose_target_residue {n d : ℕ} (hd : 0 < d) (hn : n % 6 = 4)
    (hCard : (d.primeFactors.filter (fun ell => 5 ≤ ell)).card ≤ 2) :
    ∃ q ∈ endpoints, RightEndpoint q ∧ q % 6 = 5 ∧
      ∃ a < d, (a + q) % d = n % d ∧ (a * (a + 2)).Coprime d := by
  obtain ⟨q, hq, hRight, hSix, a₀, _, hTarget, hCo⟩ := choose_admissible_left hd hn hCard
  let a := a₀ % d
  have ha : a ≡ a₀ [MOD d] := Nat.mod_modEq _ _
  have hSum : a + q ≡ n [MOD d] := (ha.add_right q).trans hTarget
  have hCoprime : (a * (a + 2)).Coprime d := by
    unfold Nat.Coprime
    rw [(ha.mul (ha.add_right 2)).gcd_eq]
    exact hCo
  exact ⟨q, hq, hRight, hSix, a, Nat.mod_lt _ hd, hSum, hCoprime⟩

#print axioms endpoints_verified
#print axioms choose_for_two_primes
#print axioms choose_admissible_left
#print axioms choose_target_residue

end ChenTwoPrimeCover
