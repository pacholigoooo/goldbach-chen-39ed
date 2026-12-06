import ChenResidueNecessary
import Chen39WeightedLift

/-! The unrestricted frozen assertion forces affine triple supply even after
accounting for the local conditions from both left forms. The left shift is
allowed one prime divisor from a fixed modulus, with multiplicity one. -/

namespace Chen39RestrictedAffineSupply

open Finset Filter ArithmeticFunction Sol39ChenObstruction Chen39Third Chen39WeightedLift
open scoped Classical Topology
noncomputable section

open private ChenResidueNecessary.good_lower from ChenResidueNecessary

/-- The left prime is a unit at every prime of the chosen fixed modulus.
The left Chen shift has at most one distinct prime divisor there, and its
square is forbidden if the modulus detects it. -/
def leftConditions (m a q : ℕ) : Prop :=
  (∀ l ∈ m.primeFactors, ¬ q ≡ a [MOD l]) ∧
  (∀ l ∈ m.primeFactors, ∀ r ∈ m.primeFactors,
    q ≡ a + 2 [MOD l] → q ≡ a + 2 [MOD r] → l = r) ∧
  (∀ l ∈ m.primeFactors, l^2 ∣ m → ¬ q ≡ a + 2 [MOD l^2])

def restricted17 (Y m a : ℕ) : Finset ℕ :=
  (lifted17 Y).filter (leftConditions m a)

def restricted23 (Y m a : ℕ) : Finset ℕ :=
  (lifted23 Y).filter (leftConditions m a)

def smallAllowance (m : ℕ) : ℕ := max 6 (m^2 + 1)

private theorem left_dvd_of_congruence {d a n p q k : ℕ}
    (h : n ≡ a [MOD d]) (hq : q ≡ a + k [MOD d]) (hs : p + q = n) :
    d ∣ p + k := by
  have hEq : (p + k) + q ≡ 0 + q [MOD d] := by
    rw [Nat.zero_add, show p + k + q = n + k by omega]
    exact (h.add_right k).trans hq.symm
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' q hEq)

private theorem two_primes_exhaust_p2 {t l r : ℕ} (ht : 0 < t) (hP₂ : P2 t)
    (hl : l.Prime) (hr : r.Prime) (hd : l * r ∣ t) : t = l * r := by
  obtain ⟨v, hv⟩ := hd
  have hv₀ : v ≠ 0 := by
    intro he
    simp [he] at hv
    omega
  have hLen : (l * r).primeFactorsList.length = 2 := by
    have h := (Nat.perm_primeFactorsList_mul hl.ne_zero hr.ne_zero).length_eq
    rwa [List.length_append, Nat.primeFactorsList_prime hl, Nat.primeFactorsList_prime hr] at h
  have hT : t.primeFactorsList.length = 2 + v.primeFactorsList.length := by
    rw [hv]
    simpa only [List.length_append, hLen] using
      (Nat.perm_primeFactorsList_mul (mul_ne_zero hl.ne_zero hr.ne_zero) hv₀).length_eq
  have hOne : v = 1 := by
    by_contra hN
    have hvpos : 0 < v.primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr (by omega)
    change t.primeFactorsList.length ≤ 2 at hP₂
    omega
  simpa only [hOne, mul_one] using hv

/-- The residue restriction is a consequence of the original left witness,
without any fixed-power roughness or choice of wide row. -/
theorem leftConditions_of_representation {m a n p q : ℕ}
    (hm : 0 < m) (hN : n ≡ a [MOD m]) (hs : p + q = n)
    (hp : LeftEndpoint p) (hLarge : m^2 < p) : leftConditions m a q := by
  have hBound {l : ℕ} (hl : l ∈ m.primeFactors) : l ≤ m :=
    Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hl)
  have hShift {d : ℕ} (hd : d ∣ m) (h : q ≡ a+2 [MOD d]) : d ∣ p+2 :=
    left_dvd_of_congruence (hN.of_dvd hd) h hs
  refine ⟨?_, ?_, ?_⟩
  · intro l hl hQ
    have hDiv := left_dvd_of_congruence (k := 0)
      (hN.of_dvd (Nat.dvd_of_mem_primeFactors hl))
      (by simpa only [Nat.add_zero] using hQ) hs
    have hd : l ∣ p := by simpa only [Nat.add_zero] using hDiv
    have hP := Nat.prime_of_mem_primeFactors hl
    have he := (Nat.prime_dvd_prime_iff_eq hP hp.1).mp hd
    have hb := hBound hl
    have hmSquare : m ≤ m^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right m hm
    omega
  · intro l hl r hr hql hqr
    by_contra hne
    have hP := Nat.prime_of_mem_primeFactors hl
    have hR := Nat.prime_of_mem_primeFactors hr
    have hCo := (Nat.coprime_primes hP hR).mpr hne
    have hd : l * r ∣ p + 2 :=
      hCo.mul_dvd_of_dvd_of_dvd (hShift (Nat.dvd_of_mem_primeFactors hl) hql)
        (hShift (Nat.dvd_of_mem_primeFactors hr) hqr)
    have he := two_primes_exhaust_p2 (by omega) hp.2 hP hR hd
    have hM : l * r ≤ m ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (hBound hl) (hBound hr)
    omega
  · intro l hl hld hq
    have hP := Nat.prime_of_mem_primeFactors hl
    have hd : l*l ∣ p+2 := by simpa only [pow_two] using hShift hld hq
    have he := two_primes_exhaust_p2 (by omega) hp.2 hP hP hd
    have hM : l*l ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul (hBound hl) (hBound hl)
    omega

/-- The two genuine affine branches keep their separate left capacities
after imposing the full fixed-modulus left restrictions. -/
theorem filtered_capacity {m a : ℕ} (hm : 0 < m) (h30 : 30 ∣ m)
    (ha : a < m) (ha30 : a % 30 = 16) (X : ℕ) :
    ((ChenResidueNecessary.targets X m a).filter HasRepresentation).card ≤
      (ChenPrimesLE (2 * X)).card * (smallAllowance m + (restricted17 (2 * X) m a).card) +
      (fiveCofactorPrimes (2 * X)).card * (restricted23 (2 * X) m a).card := by
  let P := ChenPrimesLE (2 * X)
  let A := range (smallAllowance m) ∪ restricted17 (2 * X) m a
  let P₅ := fiveCofactorPrimes (2 * X)
  let B := restricted23 (2 * X) m a
  let f : ℕ × ℕ → ℕ := fun u => u.1 + u.2
  have hSub : (ChenResidueNecessary.targets X m a).filter HasRepresentation ⊆
      ((P ×ˢ A).image f) ∪ ((P₅ ×ˢ B).image f) := by
    intro n hn
    obtain ⟨hTarget, p, hpRange, hp, hqR⟩ := mem_filter.mp hn
    obtain ⟨hI, hMod⟩ := mem_filter.mp hTarget
    have hN : n ≡ a [MOD m] := hMod.trans (Nat.mod_eq_of_lt ha).symm
    have hN30 : n % 30 = 16 := (show n % 30 = a % 30 from hN.of_dvd h30).trans ha30
    have hHi := (mem_Icc.mp hI).2
    let q := n-p
    have hq : RightEndpoint q := hqR
    have hpLe : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hpRange)
    have hSum : p+q = n := Nat.add_sub_of_le hpLe
    have hpP : p ∈ P := mem_chenPrimesLE.mpr ⟨hpLe.trans hHi, hp⟩
    have hqP : q ∈ P := mem_chenPrimesLE.mpr ⟨by omega, hq.1⟩
    by_cases hBig : smallAllowance m ≤ p
    · have hpBig : 5 < p := lt_of_lt_of_le (by decide : 5 < 6)
        ((le_max_left 6 (m^2+1)).trans hBig)
      have hpBound : m^2 < p := (le_max_right 6 (m^2+1)).trans hBig
      by_cases hqBig : 5 < q
      · have hL := leftConditions_of_representation hm hN hSum hp hpBound
        rcases lifted_of_representation hN30 hp.1 hpBig hqBig hq hSum with
          ⟨j, hq17, h17⟩ | ⟨j, hq23, h23⟩
        · have hqA : q ∈ A := mem_union_right _ <| mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), j, hq17, h17⟩, hL⟩
          exact mem_union_left _ (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hpP,hqA⟩,hSum⟩)
        · have hp₅ : p ∈ P₅ := mem_filter.mpr
            ⟨Nat.mem_primesLE.mpr ⟨hpLe.trans hHi, hp.1⟩,
              left_cofactor_of_lifted23 hN30 hSum hq23 hpBig hp.2⟩
          have hqB : q ∈ B := mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), j, hq23, h23⟩, hL⟩
          exact mem_union_right _ (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp₅,hqB⟩,hSum⟩)
      · have hqA : q ∈ A := mem_union_left _ <| mem_range.mpr
          ((show q < 6 by omega).trans_le (le_max_left 6 (m^2+1)))
        exact mem_union_left _ (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hpP,hqA⟩,hSum⟩)
    · have hpA : p ∈ A := mem_union_left _ (mem_range.mpr (lt_of_not_ge hBig))
      exact mem_union_left _ (mem_image.mpr ⟨(q,p),mem_product.mpr ⟨hqP,hpA⟩,
        by dsimp [f]; omega⟩)
  have hA : A.card ≤ smallAllowance m + (restricted17 (2 * X) m a).card := by
    simpa only [A, card_range] using card_union_le (range (smallAllowance m))
      (restricted17 (2 * X) m a)
  calc
    _ ≤ (((P ×ˢ A).image f) ∪ ((P₅ ×ˢ B).image f)).card := card_le_card hSub
    _ ≤ ((P ×ˢ A).image f).card + ((P₅ ×ˢ B).image f).card := card_union_le _ _
    _ ≤ (P ×ˢ A).card + (P₅ ×ˢ B).card := Nat.add_le_add card_image_le card_image_le
    _ = P.card * A.card + P₅.card * B.card := by rw [card_product, card_product]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hA) _

/-- On any fixed target class reducing to 16 mod 30, the original frozen
statement would force tranche-by-tranche affine triple supply. The
17-branch carries the left log-log cost and the 23-branch does not. -/
theorem frozen_forces_restricted_affine_supply (hFrozen : FrozenClaim)
    {m a : ℕ} (hm : 0 < m) (h30 : 30 ∣ m) (ha : a < m) (ha30 : a % 30 = 16) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      Real.log (X : ℝ)^2 ≤ K *
        ((1 + Real.log (Real.log (X : ℝ))) * ((restricted17 (2*X) m a).card : ℝ) +
          ((restricted23 (2*X) m a).card : ℝ)) := by
  obtain ⟨C₁, hC₁, hChen⟩ := chen_capacity_estimate
  obtain ⟨C₂, _, hFive⟩ := five_cofactor_capacity
  let C := max C₁ C₂
  let D := 8 * (m : ℝ) * C
  let F : ℝ := smallAllowance m
  have hC : 0 < C := hC₁.trans_le (le_max_left _ _)
  have hD : 0 < D := by dsimp [D]; positivity
  have hF : 0 ≤ F := Nat.cast_nonneg _
  refine ⟨2 * D, by positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ChenResidueNecessary.good_lower hFrozen hm h30 ha ha30, hChen, hFive,
    eventually_ge_atTop (3 : ℕ), hLog.eventually_ge_atTop (max 1 (2*D*F))]
    with X hGood hChenX hFiveX hX hLarge
  let U := Real.log (X : ℝ)
  let V := 1 + Real.log U
  let A : ℝ := (restricted17 (2 * X) m a).card
  let B : ℝ := (restricted23 (2 * X) m a).card
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU : 1 ≤ U := (le_max_left _ _).trans hLarge
  have hUPos : 0 < U := zero_lt_one.trans_le hU
  have hV : 0 ≤ V := by dsimp [V]; linarith only [Real.log_nonneg hU]
  have hVU : V ≤ U := by dsimp [V]; linarith only [Real.log_le_sub_one_of_pos hUPos]
  have hCap : (X : ℝ) / (8 * m) ≤ ((ChenPrimesLE (2 * X)).card : ℝ) * (F + A) +
      ((fiveCofactorPrimes (2 * X)).card : ℝ) * B := hGood.trans (by
        dsimp only [F, A, B]
        exact_mod_cast filtered_capacity hm h30 ha ha30 X)
  have h₁ : ((ChenPrimesLE (2 * X)).card : ℝ) * U ^ 2 ≤ C * (X : ℝ) * V :=
    hChenX.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le) hV)
  have h₂ : ((fiveCofactorPrimes (2 * X)).card : ℝ) * U ^ 2 ≤ C * (X : ℝ) :=
    hFiveX.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le)
  have hCombined : (X : ℝ) / (8 * m) * U ^ 2 ≤
      C * (X : ℝ) * V * (F+A) + C * (X : ℝ) * B := by
    have hLo := mul_le_mul_of_nonneg_right hCap (sq_nonneg U)
    have hUp₁ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ F + A)
    have hUp₂ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ B)
    linarith only [hLo, hUp₁, hUp₂]
  have hScaled : U ^ 2 ≤ D * (V * (F + A) + B) := by
    apply le_of_mul_le_mul_left _ hx
    have hmR : (0 : ℝ) < 8 * m := by positivity
    have hAdd := mul_le_mul_of_nonneg_left hCombined hmR.le
    have hCancel : (8 * (m : ℝ)) * ((X : ℝ)/(8*m)*U^2) = X*U^2 := by
      field_simp [hmR.ne']
    rw [hCancel] at hAdd
    exact hAdd.trans_eq (by dsimp [D]; ring)
  have hUF : 2*D*F ≤ U := (le_max_right _ _).trans hLarge
  have hFinite : D*V*F ≤ U^2/2 := by
    have h := mul_le_mul hUF hVU hV hUPos.le
    linarith only [h]
  change U^2 ≤ 2*D*(V*A+B)
  linarith only [hScaled, hFinite]

#print axioms leftConditions_of_representation
#print axioms filtered_capacity
#print axioms frozen_forces_restricted_affine_supply

end
end Chen39RestrictedAffineSupply