import Chen39RoughWitnessCount

/-! Finite local obstructions for a genuine Chen left endpoint, including
repeated factors when the modulus is not squarefree. -/

namespace Chen39HardLocalCapacity

open Finset Chen39RoughWitnessCount
open private Chen39RoughWitnessCount.prime_of_length_le_one from Chen39RoughWitnessCount

def exceptionalLefts (D : ℕ) : Finset ℕ :=
  D.primeFactors ∪ ((D.primeFactors ×ˢ D.primeFactors).image
    (fun pair => pair.1 * pair.2 - 2))

theorem exceptional_card (D : ℕ) :
    (exceptionalLefts D).card ≤ D.primeFactors.card + D.primeFactors.card ^ 2 := by
  unfold exceptionalLefts
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  simpa only [card_product, pow_two] using
    (card_image_le (s := D.primeFactors ×ˢ D.primeFactors)
      (f := fun pair => pair.1 * pair.2 - 2))

/-- A divisor carrying two prime factors exhausts a nonzero P₂ integer. -/
theorem exhaust {g m : ℕ} (hm : m ≠ 0) (hdiv : g ∣ m)
    (hg : 2 ≤ g.primeFactorsList.length) (hΩ : m.primeFactorsList.length ≤ 2) :
    m = g := by
  obtain ⟨k, he⟩ := hdiv
  have hg₀ : g ≠ 0 := by rintro rfl; simp_all
  have hk₀ : k ≠ 0 := by rintro rfl; simp_all
  have lengths := (Nat.perm_primeFactorsList_mul hg₀ hk₀).length_eq
  rw [← he, List.length_append] at lengths
  have hnil := List.eq_nil_of_length_eq_zero (show k.primeFactorsList.length = 0 by omega)
  have hk := ((Nat.primeFactorsList_eq_nil k).mp hnil).resolve_left hk₀
  simpa only [hk, mul_one] using he

theorem exceptional_of_hit {p c D : ℕ} (hD : D ≠ 0) (hp : chen p)
    (hc : p ≡ c [MOD D])
    (hit : c.gcd D ≠ 1 ∨ 2 ≤ ((c+2).gcd D).primeFactorsList.length) :
    p ∈ exceptionalLefts D := by
  rcases hp with ⟨hp, hΩ⟩
  rcases hit with h | h
  · rw [← hc.gcd_eq] at h
    have he := ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p D)).resolve_left h
    have hd : p ∣ D := he ▸ Nat.gcd_dvd_right p D
    exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hD⟩)
  · rw [← (hc.add_right 2).gcd_eq] at h
    have he := exhaust (by omega : p + 2 ≠ 0) (Nat.gcd_dvd_left (p+2) D) h hΩ
    have hd : p+2 ∣ D := he ▸ Nat.gcd_dvd_right (p+2) D
    rw [← he] at h
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (Nat.le_antisymm hΩ h)
    have ha : a ∈ (p+2).primeFactorsList := by simp [hab]
    have hb : b ∈ (p+2).primeFactorsList := by simp [hab]
    have memD {t : ℕ} (ht : t ∈ (p+2).primeFactorsList) : t ∈ D.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList ht,
        (Nat.dvd_of_mem_primeFactorsList ht).trans hd, hD⟩
    have hprod := Nat.prod_primeFactorsList (by omega : p+2 ≠ 0)
    rw [hab] at hprod
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    exact mem_union_right _ (mem_image.mpr
      ⟨(a,b), mem_product.mpr ⟨memD ha, memD hb⟩, by dsimp; omega⟩)

theorem marked_cofactor {p c D ell : ℕ} (hp : chen p) (hc : p ≡ c [MOD D])
    (hell : ell.Prime) (hmark : (c+2).gcd D = ell) (hlarge : ell < p+2) :
    ∃ t, t.Prime ∧ p+2 = ell*t := by
  have he := (hc.add_right 2).gcd_eq.trans hmark
  have hd : ell ∣ p+2 := he ▸ Nat.gcd_dvd_left (p+2) D
  obtain ⟨t, ht⟩ := hd
  have ht₂ : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have hlen := (Nat.perm_primeFactorsList_mul hell.ne_zero (by omega : t ≠ 0)).length_eq
  rw [← ht, Nat.primeFactorsList_prime hell, List.length_append] at hlen
  simp only [List.length_cons, List.length_nil] at hlen
  exact ⟨t, Chen39RoughWitnessCount.prime_of_length_le_one ht₂
    (by have := hp.2; omega), ht⟩

theorem square_marker :
    chen 23 ∧ chen (23+6) ∧ (23+23)%30=16 ∧
    (Nat.gcd (23+2) 150).primeFactorsList.length=2 ∧ 23 ∈ exceptionalLefts 150 := by
  have hlen : (25:ℕ).primeFactorsList.length=2 := by
    rw [show (25:ℕ) = 5^2 by decide, (by norm_num : Nat.Prime 5).primeFactorsList_pow]
    simp
  have hp : chen 23 := ⟨by norm_num, hlen.le⟩
  have hmark : (Nat.gcd (23+2) 150).primeFactorsList.length=2 := by
    simpa only [show Nat.gcd (23+2) 150 = 25 by decide] using hlen
  refine ⟨hp, ⟨by norm_num, ?_⟩, by decide, hmark,
    exceptional_of_hit (by decide) hp (show 23 ≡ 23 [MOD 150] from rfl) (Or.inr hmark.ge)⟩
  change (31:ℕ).primeFactorsList.length ≤ 2
  rw [Nat.primeFactorsList_prime (by norm_num : Nat.Prime 31)]
  decide

/-- Every exceptional target is charged to its unique residue class. -/
theorem rows_with_exceptions (E R : Finset ℕ) (D m : ℕ)
    (many : ∀ r ∈ R, m ≤ (E.filter fun n => n % D = r).card) :
    R.card * m ≤ E.card := by
  calc
    R.card * m = ∑ _r ∈ R, m := by simp
    _ ≤ ∑ r ∈ R, (E.filter fun n => n % D = r).card := sum_le_sum many
    _ = (R.sigma fun r => E.filter fun n => n % D = r).card := by rw [card_sigma]
    _ ≤ E.card := by
      apply card_le_card_of_injOn (fun pair : (r : ℕ) × ℕ => pair.2)
      · rintro ⟨r,n⟩ h
        exact (mem_filter.mp (mem_sigma.mp h).2).1
      · rintro ⟨r,n⟩ hn ⟨s,t⟩ ht he
        change n = t at he
        subst t
        have hr := (mem_filter.mp (mem_sigma.mp hn).2).2
        have hs := (mem_filter.mp (mem_sigma.mp ht).2).2
        have hrs : r = s := hr.symm.trans hs
        subst s
        rfl

end Chen39HardLocalCapacity
