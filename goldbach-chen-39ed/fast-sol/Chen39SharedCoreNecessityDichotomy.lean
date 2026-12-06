import Chen39SharedCoreNecessity

namespace Chen39SharedCoreNecessity

open Finset Filter Sol39ChenObstruction Chen39Third Chen39WeightedLift Chen39RestrictedAffineSupply
open scoped Classical Topology
noncomputable section

open private ChenResidueNecessary.good_lower from ChenResidueNecessary

private theorem prime_mod_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hdp : d < p) :
    p % d ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega

/-- The unrestricted left cofactor stock projects into the same prime core.
The only possible exception to residue five is the cofactor 3 at p = 13. -/
theorem five_cofactor_card_le_core_succ (X : ℕ) :
    (fiveCofactorPrimes (2 * X)).card ≤ (coreUpTo X).card + 1 := by
  have hFact {p : ℕ} (hp : p ∈ fiveCofactorPrimes (2 * X)) :
      5 * cofactor23 p = p + 2 :=
    Nat.mul_div_cancel' (mem_filter.mp hp).2.1
  have hMap : Set.MapsTo cofactor23 (↑(fiveCofactorPrimes (2 * X)) : Set ℕ)
      (↑(insert 3 (coreUpTo X)) : Set ℕ) := by
    intro p hp
    have hEq := hFact hp
    obtain ⟨hIn, _, hU⟩ := mem_filter.mp hp
    obtain ⟨hSize, hPrime⟩ := Nat.mem_primesLE.mp hIn
    let u := cofactor23 p
    change u.Prime at hU
    change 5 * u = p + 2 at hEq
    change u ∈ insert 3 (coreUpTo X)
    by_cases h3 : u = 3
    · exact mem_insert.mpr (Or.inl h3)
    · have h2 : u ≠ 2 := by
        intro h
        have hp8 : p = 8 := by omega
        exact (by decide : ¬ Nat.Prime 8) (hp8 ▸ hPrime)
      have hUmin := hU.two_le
      have hU2 := prime_mod_ne_zero hU (d := 2) (by decide) (by omega)
      have hU3 := prime_mod_ne_zero hU (d := 3) (by decide) (by omega)
      have hP3 := prime_mod_ne_zero hPrime (d := 3) (by decide) (by omega)
      have hU31 : u % 3 ≠ 1 := by intro h; exact hP3 (by omega)
      have hCore : Core u := ⟨by omega, hU, by rwa [show 5 * u - 2 = p by omega]⟩
      exact mem_insert.mpr (Or.inr (mem_coreUpTo.mpr ⟨by omega, hCore⟩))
  have hInj : Set.InjOn cofactor23 (↑(fiveCofactorPrimes (2 * X)) : Set ℕ) := by
    intro p hp q hq he
    have hp' := hFact hp
    have hq' := hFact hq
    omega
  exact (card_le_card_of_injOn cofactor23 hMap hInj).trans (card_insert_le ..)

/-- A genuine second-lift representation of a target in class 16
uses two members of the same core. -/
theorem second_branch_uses_two_cores {X n p q k : ℕ}
    (hnX : n ≤ 2 * X) (hn : n % 30 = 16) (hSum : p + q = n)
    (hLarge : 5 < p) (hp : LeftEndpoint p) (hqEq : q = 30 * k + 23)
    (hSecond : SecondTriple k) :
    ∃ u ∈ coreUpTo X, ∃ v ∈ coreUpTo X, n = 5 * (u + v) - 4 := by
  have hq : q ∈ lifted23 (2 * X) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), k, hqEq, hSecond⟩
  obtain ⟨hU, hEqU⟩ := cofactor23_spec hq
  let v := cofactor23 p
  have hLeft := left_cofactor_of_lifted23 hn hSum hqEq hLarge hp.2
  have hV : v.Prime := hLeft.2
  have hEqV : 5 * v = p + 2 := Nat.mul_div_cancel' hLeft.1
  have hVCore : Core v := ⟨by omega, hV, by rw [show 5 * v - 2 = p by omega]; exact hp.1⟩
  exact ⟨cofactor23 q, mem_coreUpTo.mpr ⟨by omega, hU⟩,
    v, mem_coreUpTo.mpr ⟨by omega, hVCore⟩, by omega⟩

theorem filtered_capacity_by_shared_core {m a X : ℕ} (hm : 0 < m) (h30 : 30 ∣ m)
    (ha : a < m) (ha30 : a % 30 = 16) (hX : 3 ≤ X) :
    ((ChenResidueNecessary.targets X m a).filter HasRepresentation).card ≤
      (ChenPrimesLE (2 * X)).card * (smallAllowance m + (projected17 (2 * X) m a).card) +
        ((coreUpTo X).card + 1) * (coreUpTo X).card := by
  have hB : (restricted23 (2 * X) m a).card ≤ (coreUpTo X).card := by
    rw [← projected23_card]
    exact card_le_card
      ((subset_union_right : projected23 (2 * X) m a ⊆ restrictedCore (2 * X) m a).trans
        (restricted_core_subset_scale hX m a))
  rw [projected17_card]
  exact (filtered_capacity hm h30 ha ha30 X).trans
    (Nat.add_le_add_left (Nat.mul_le_mul (five_cofactor_card_le_core_succ X) hB) _)

theorem frozen_forces_first_lift_or_sqrt_core (hf : FrozenClaim) {m a : ℕ}
    (hm : 0 < m) (h30 : 30 ∣ m) (ha : a < m) (ha30 : a % 30 = 16) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      Real.sqrt ((X : ℝ) / (32 * m)) ≤ ((coreUpTo X).card : ℝ) ∨
      c * (Real.log (X : ℝ) ^ 2 / (1 + Real.log (Real.log (X : ℝ)))) ≤
        ((projected17 (2 * X) m a).card : ℝ) := by
  obtain ⟨K, hK, hChen⟩ := chen_capacity_estimate
  let D : ℝ := 16 * m * K
  let F : ℝ := smallAllowance m
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(2 * D)⁻¹, by positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ChenResidueNecessary.good_lower hf hm h30 ha ha30, hChen, eventually_ge_atTop (3 : ℕ),
    hLog.eventually_ge_atTop (max 1 (2 * D * F))] with X hGood hChenX hX hLogX
  let S : ℝ := (coreUpTo X).card
  let A : ℝ := (projected17 (2 * X) m a).card
  let P : ℝ := (ChenPrimesLE (2 * X)).card
  let L := Real.log (X : ℝ)
  let V := 1 + Real.log L
  let J : ℝ := (X : ℝ) / (16 * m)
  have hXR : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hS : 0 ≤ S := Nat.cast_nonneg _
  have hUL : 1 ≤ L := (le_max_left 1 _).trans hLogX
  have hL : 0 < L := zero_lt_one.trans_le hUL
  have hV₁ : 1 ≤ V := by dsimp [V]; linarith only [Real.log_nonneg hUL]
  have hV : 0 < V := zero_lt_one.trans_le hV₁
  have hVL : V ≤ L := by dsimp [V]; linarith only [Real.log_le_sub_one_of_pos hL]
  have hHalf : 2 * J = (X : ℝ) / (8 * m) := by dsimp [J]; ring
  have hPoint : 2 * J ≤ P * (F + A) + (S + 1) * S := by
    rw [hHalf]
    exact hGood.trans (by dsimp only [P, F, A, S]; exact_mod_cast
      (filtered_capacity_by_shared_core hm h30 ha ha30 hX))
  by_cases hSquare : J ≤ (S + 1) * S
  · have hS₁ : 1 ≤ S := by
      by_contra! hsmall
      have hN : (coreUpTo X).card = 0 := by
        have hN' : (coreUpTo X).card < 1 := by dsimp [S] at hsmall; exact_mod_cast hsmall
        omega
      have hZero : S = 0 := by simp [S, hN]
      nlinarith only [hJ, hSquare, hZero]
    have hSq : J / 2 ≤ S ^ 2 := by
      nlinarith only [hSquare, mul_le_mul_of_nonneg_right hS₁ hS]
    have hJ2 : J / 2 = (X : ℝ) / (32 * m) := by dsimp [J]; ring
    rw [hJ2] at hSq
    exact Or.inl (Real.sqrt_le_iff.mpr ⟨hS, hSq⟩)
  · have h17 : J ≤ P * (F + A) := by linarith only [hPoint, lt_of_not_ge hSquare]
    have hFA : 0 ≤ F + A := by dsimp [F, A]; positivity
    have hScale : J * L ^ 2 ≤ K * (X : ℝ) * V * (F + A) := calc
      _ ≤ (P * (F + A)) * L ^ 2 := mul_le_mul_of_nonneg_right h17 (sq_nonneg L)
      _ = (P * L ^ 2) * (F + A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hChenX hFA
    have hJD : J * D = K * (X : ℝ) := by
      dsimp [J, D]
      field_simp [hmR.ne']
    have hScaled : L ^ 2 ≤ D * V * (F + A) := by
      apply le_of_mul_le_mul_left _ hJ
      calc
        _ ≤ _ := hScale
        _ = _ := by rw [← hJD]; ring
    have hFlarge : 2 * D * F ≤ L := (le_max_right 1 _).trans hLogX
    have hFinite : D * V * F ≤ L ^ 2 / 2 := by
      have h₁ := mul_le_mul hFlarge hVL hV.le hL.le
      nlinarith only [h₁]
    have hA : L ^ 2 ≤ 2 * D * V * A := by nlinarith only [hScaled, hFinite]
    right
    change (2 * D)⁻¹ * (L ^ 2 / V) ≤ A
    have h2D : 0 < 2 * D := by positivity
    calc
      _ = L ^ 2 / (2 * D * V) := by field_simp [h2D.ne', hV.ne']
      _ ≤ _ := (div_le_iff₀ (mul_pos h2D hV)).mpr (hA.trans_eq (by ring))

#print axioms five_cofactor_card_le_core_succ
#print axioms second_branch_uses_two_cores
#print axioms filtered_capacity_by_shared_core
#print axioms frozen_forces_first_lift_or_sqrt_core

end
end Chen39SharedCoreNecessity
