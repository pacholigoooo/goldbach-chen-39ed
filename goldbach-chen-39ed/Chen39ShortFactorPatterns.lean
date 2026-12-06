import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

namespace Chen39ShortFactorPatterns

/-- Every prime divisor up to the classical trial-division limit is already at most L. -/
def shortDivisors (X L m : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ m → r ≤ X.sqrt → r ≤ L

private theorem omega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).primeFactorsList.length = a.primeFactorsList.length+b.primeFactorsList.length := by
  simpa only [List.length_append] using (Nat.perm_primeFactorsList_mul ha hb).length_eq

private theorem min_le_short {X L m k : ℕ} (hk : 1 < k) (hkm : k ∣ m)
    (hkX : k ≤ X) (hComp : ¬ k.Prime) (hShort : shortDivisors X L m) :
    k.minFac ≤ L := by
  exact hShort _ (Nat.minFac_prime (by omega)) ((Nat.minFac_dvd k).trans hkm)
    (Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hComp).trans hkX))

theorem prime_iff_one_mark {X L m : ℕ} (hm : 1 < m) (hX : m ≤ X)
    (hL : L < m) (hShort : shortDivisors X L m) :
    m.Prime ↔ ∀ r : ℕ, r.Prime → r ≤ L → ¬ r ∣ m := by
  constructor
  · intro hp r hr hrL hrD
    rcases (Nat.dvd_prime hp).mp hrD with h | h
    · exact hr.ne_one h
    · omega
  · intro h
    by_contra hc
    exact h _ (Nat.minFac_prime (by omega)) (min_le_short hm (dvd_refl _) hX hc hShort) (Nat.minFac_dvd _)

/-- The pair may repeat. This tests the multiplicity-counted almost-prime condition. -/
theorem p2_iff_two_marks {X L m : ℕ} (hm : 1 < m) (hX : m ≤ X)
    (hL : L^2 < m) (hShort : shortDivisors X L m) :
    m.primeFactorsList.length ≤ 2 ↔
      ∀ r s : ℕ, r.Prime → s.Prime → r ≤ L → s ≤ L → ¬ r*s ∣ m := by
  constructor
  · intro hP r s hr hs hrL hsL hD
    obtain ⟨b,hb⟩ := hD
    have hrs : r*s < m := (Nat.mul_le_mul hrL hsL).trans_lt (by simpa only [pow_two] using hL)
    have hb₁ : 1 < b := by
      by_contra! h
      interval_cases b <;> simp_all
    have hLen : (r*s*b).primeFactorsList.length = 2+b.primeFactorsList.length := by
      rw [omega_mul (Nat.mul_ne_zero hr.ne_zero hs.ne_zero) (by omega),omega_mul hr.ne_zero hs.ne_zero,
        Nat.primeFactorsList_prime hr,Nat.primeFactorsList_prime hs]
      rfl
    have hn : b.primeFactorsList ≠ [] := fun h => by
      have he := (Nat.primeFactorsList_eq_nil b).mp h
      omega
    have hPos := List.length_pos_iff.mpr hn
    rw [hb,hLen] at hP
    omega
  · intro h
    by_contra! hThree
    have hc : ¬ m.Prime := fun hp => by simp [Nat.primeFactorsList_prime hp] at hThree
    let r := m.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrD : r ∣ m := Nat.minFac_dvd _
    have hrL := min_le_short hm (dvd_refl _) hX hc hShort
    obtain ⟨b,hmul⟩ := hrD
    have hb₀ : b ≠ 0 := by rintro rfl; simp_all
    have hLen : m.primeFactorsList.length = 1+b.primeFactorsList.length := by
      calc
        _ = (r*b).primeFactorsList.length := congrArg (fun z : ℕ => z.primeFactorsList.length) hmul
        _ = _ := by rw [omega_mul hr.ne_zero hb₀,Nat.primeFactorsList_prime hr]; rfl
    have hb₁ : 1 < b := by
      by_contra! h'
      have he : b=1 := by omega
      simp [he] at hLen
      omega
    have hbC : ¬ b.Prime := fun hp => by
      have one : b.primeFactorsList.length=1 := by simp [Nat.primeFactorsList_prime hp]
      omega
    have hbD : b ∣ m := hmul ▸ dvd_mul_left _ _
    have hsL := min_le_short hb₁ hbD ((Nat.le_of_dvd (by omega) hbD).trans hX) hbC hShort
    exact h r b.minFac hr (Nat.minFac_prime (by omega)) hrL hsL (hmul ▸ Nat.mul_dvd_mul_left r (Nat.minFac_dvd b))

#print axioms prime_iff_one_mark
#print axioms p2_iff_two_marks

end Chen39ShortFactorPatterns
