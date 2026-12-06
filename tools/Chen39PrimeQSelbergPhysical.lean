import Chen39PrimeQSelbergLogVolume

/-! The narrow-level bound with the actual reduced-residue three-color density. -/

namespace Chen39PrimeQSelbergPhysical

open Finset ArithmeticFunction
open Chen39PrimeQSelbergFinite Chen39PrimeQSelbergHarmonic Chen39PrimeQSelbergLogVolume
open scoped BigOperators Classical
noncomputable section

open private Chen39PrimeQSelbergFinite.prod_lower_of_local_loss from Chen39PrimeQSelbergFinite
open private Chen39PrimeQSelbergHarmonic.prime_square_tail_le from Chen39PrimeQSelbergHarmonic

def highPrimes (Z A : ℕ) : Finset ℕ := A.primesLE.filter (fun p => Z < p)

def threeProfile (C p : ℕ) : ℝ :=
  if p ≤ C then 3/((p:ℝ)-1) else 1/((p:ℝ)-1)

private def baseFactor (p : ℕ) : ℝ := 1-1/(p:ℝ)

private def modelFactor (C p : ℕ) : ℝ := (baseFactor p)^(if p ≤ C then 3 else 1)

private theorem ratio_two {x : ℝ} (hx : x ∈ Set.Icc 0 (1/10)) :
    1-10*x^2 ≤ (1-2*x)/(1-x)^2 ∧ (1-2*x)/(1-x)^2 ∈ Set.Icc 0 1 := by
  have hd₀ : 0 < 1-x := by linarith [hx.2]
  have hd := pow_pos hd₀ 2
  have hd' : (9/10:ℝ)^2 ≤ (1-x)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [hx.2]) 2
  refine ⟨(le_div_iff₀ hd).2 ?_, div_nonneg (by linarith [hx.2]) hd.le,
    (div_le_iff₀ hd).2 ?_⟩
  · have h := mul_nonneg (sq_nonneg x) (show 0 ≤ 10*(1-x)^2-1 by linarith)
    nlinarith only [h]
  · nlinarith only [sq_nonneg x]

private theorem ratio_four {x : ℝ} (hx : x ∈ Set.Icc 0 (1/10)) :
    1-10*x^2 ≤ (1-4*x)/(1-x)^4 ∧ (1-4*x)/(1-x)^4 ∈ Set.Icc 0 1 := by
  have hd₀ : 0 < 1-x := by linarith [hx.2]
  have hd := pow_pos hd₀ 4
  have hd' : (9/10:ℝ)^4 ≤ (1-x)^4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [hx.2]) 4
  refine ⟨(le_div_iff₀ hd).2 ?_, div_nonneg (by linarith [hx.2]) hd.le,
    (div_le_iff₀ hd).2 ?_⟩
  · have h := mul_nonneg (sq_nonneg x) (show 0 ≤ 10*(1-x)^4-6 by linarith)
    have h' := mul_nonneg (pow_nonneg hx.1 3) (show 0 ≤ 4-x by linarith [hx.2])
    nlinarith only [h,h']
  · have h := mul_nonneg (sq_nonneg x) (show 0 ≤ 6-4*x+x^2 by
      nlinarith only [hx.2,sq_nonneg x])
    nlinarith only [h]

private theorem baseFactor_pos {p : ℕ} (hp : 1 < p) : 0 < baseFactor p := by
  unfold baseFactor
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp')).2 hp')

private theorem reduced_ratio (k : ℕ) {p : ℕ} (hp : 1 < p) :
    (1-(k:ℝ)/((p:ℝ)-1))/(baseFactor p)^k =
      (1-((k:ℝ)+1)/(p:ℝ))/(baseFactor p)^(k+1) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp₀ := (zero_lt_one.trans hp').ne'
  have hp₁ := (sub_pos.mpr hp').ne'
  have hb := (baseFactor_pos hp).ne'
  have hEq : (1-(k:ℝ)/((p:ℝ)-1))*baseFactor p = 1-((k:ℝ)+1)/(p:ℝ) := by
    unfold baseFactor
    field_simp [hp₀,hp₁]
    ring
  rw [pow_succ, ← hEq]
  field_simp [hb]

private theorem profile_ratio (C : ℕ) {p : ℕ} (hp : 11 ≤ p) :
    1-10*(1/(p:ℝ))^2 ≤ (1-threeProfile C p)/(modelFactor C p) ∧
      (1-threeProfile C p)/(modelFactor C p) ∈ Set.Icc 0 1 := by
  have hxp : (10 : ℝ) ≤ p := by exact_mod_cast (show 10 ≤ p by omega)
  have hx : (1/(p:ℝ)) ∈ Set.Icc 0 (1/10) :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hxp⟩
  have hp' : 1 < p := by omega
  unfold modelFactor threeProfile
  by_cases h : p ≤ C
  · rw [ite_eq_left h, ite_eq_left h]
    have hh := reduced_ratio 3 hp'
    norm_num [baseFactor] at hh
    simp only [baseFactor, one_div]
    rw [hh]
    simpa only [div_eq_mul_inv, one_mul] using ratio_four hx
  · rw [ite_eq_right h, ite_eq_right h]
    have hh := reduced_ratio 1 hp'
    norm_num [baseFactor] at hh
    simp only [baseFactor, pow_one, one_div]
    rw [hh]
    simpa only [div_eq_mul_inv, one_mul] using ratio_two hx

private theorem highPrimes_eq_sdiff (Z A : ℕ) :
    highPrimes Z A = A.primesLE \ Z.primesLE := by
  ext p
  simp only [highPrimes, mem_filter, mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨h,hZ⟩
    exact ⟨h,fun j => (not_le_of_gt hZ) j.1⟩
  · rintro ⟨h,hZ⟩
    exact ⟨h,not_le.mp (fun j => hZ ⟨j,h.2⟩)⟩

private theorem highPrime_product (Z A : ℕ) (hZA : Z ≤ A) :
    (∏ p ∈ highPrimes Z A, baseFactor p) = lowEuler A/lowEuler Z := by
  rw [highPrimes_eq_sdiff]
  apply (eq_div_iff (lowEuler_pos Z).ne').2
  exact prod_sdiff (f := baseFactor)
    (fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hp).1.trans hZA, (Nat.mem_primesLE.mp hp).2⟩)

private theorem model_product {Z A C : ℕ} (hZC : Z ≤ C) (hCA : C ≤ A) :
    (∏ p ∈ highPrimes Z A, modelFactor C p) =
      lowEuler A * (lowEuler C)^2 / (lowEuler Z)^3 := by
  have hSet : (highPrimes Z A).filter (fun p => p ≤ C) = highPrimes Z C := by
    ext p
    simp only [highPrimes, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨_,hp⟩,hZ⟩,hC⟩
      exact ⟨⟨hC,hp⟩,hZ⟩
    · rintro ⟨⟨hC,hp⟩,hZ⟩
      exact ⟨⟨⟨hC.trans hCA,hp⟩,hZ⟩,hC⟩
  have hEq (p : ℕ) : modelFactor C p =
      baseFactor p * (if p ≤ C then (baseFactor p)^2 else 1) := by
    unfold modelFactor
    split_ifs <;> ring
  simp_rw [hEq]
  rw [prod_mul_distrib, ← prod_filter, hSet, prod_pow,
    highPrime_product Z A (hZC.trans hCA), highPrime_product Z C hZC]
  ring

/-- The actual Euler density, including arbitrary removed high primes, is at
least the independent-prime normalization up to the relative (10/Z) loss. -/
theorem physical_euler_lower {Z A C : ℕ} (hZ : 10 ≤ Z) (hZC : Z ≤ C)
    (hCA : C ≤ A) (L : Finset ℕ) :
    (1-10/(Z:ℝ)) * (lowEuler A*(lowEuler C)^2/(lowEuler Z)^3) ≤
      euler (highPrimes Z A \ L) (threeProfile C) := by
  let P := highPrimes Z A
  let g := threeProfile C
  let f := fun p => (1-g p)/(modelFactor C p)
  have hp11 : ∀ p ∈ P, 11 ≤ p := fun p hp => le_trans (by omega : 11 ≤ Z+1)
    (Nat.succ_le_iff.mpr (mem_filter.mp hp).2)
  have hbase : ∀ p ∈ P, 0 < modelFactor C p := fun p hp =>
    pow_pos (baseFactor_pos (by have := hp11 p hp; omega)) _
  have hF : ∀ p ∈ P, f p ∈ Set.Icc 0 1 := fun p hp => (profile_ratio C (hp11 p hp)).2
  have hTail : (∑ p ∈ P, (1/(p:ℝ))^2) ≤ 1/(Z:ℝ) :=
    Chen39PrimeQSelbergHarmonic.prime_square_tail_le Z A (by omega) (hZC.trans hCA)
  have hLo : 1-10/(Z:ℝ) ≤ ∏ p ∈ P, f p := by
    refine le_trans ?_ (Chen39PrimeQSelbergFinite.prod_lower_of_local_loss P f hF)
    apply sub_le_sub_left
    have hcost : (∑ p ∈ P, (1-f p)) ≤ (∑ p ∈ P, 10*(1/(p:ℝ))^2) := by
      apply sum_le_sum
      intro p hp
      linarith only [(profile_ratio C (hp11 p hp)).1]
    rw [← mul_sum] at hcost
    exact hcost.trans ((mul_le_mul_of_nonneg_left hTail (by norm_num : (0:ℝ) ≤ 10)).trans_eq
      (div_eq_mul_one_div _ _).symm)
  have hEq : euler P g = (∏ p ∈ P, f p) * ∏ p ∈ P, modelFactor C p := by
    rw [euler, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    dsimp [f]
    field_simp [(hbase p hp).ne']
  have hG : ∀ p ∈ P, 1-g p ∈ Set.Icc 0 1 := by
    intro p hp
    have hLocal := hF p hp
    have lhs : (1-g p)/(modelFactor C p) * (modelFactor C p) = 1-g p := by
      field_simp [(hbase p hp).ne']
    refine ⟨?_,?_⟩
    · rw [← lhs]
      exact mul_nonneg hLocal.1 (hbase p hp).le
    · apply sub_le_self
      have hp' : (1:ℝ) < p := by exact_mod_cast (show 1 < p by have := hp11 p hp; omega)
      unfold g threeProfile
      split_ifs <;> exact div_nonneg (by norm_num) (sub_pos.mpr hp').le
  have hS : P \ L ⊆ P := sdiff_subset
  have hdecomp : euler P g = euler (P \ (P \ L)) g * euler (P \ L) g :=
    (prod_sdiff hS).symm
  calc
    _ = (1-10/(Z:ℝ)) * ∏ p ∈ P, modelFactor C p := by rw [model_product hZC hCA]
    _ ≤ euler P g := by
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hLo (prod_nonneg fun p hp => (hbase p hp).le)
    _ ≤ euler (P \ L) g := by
      rw [hdecomp]
      have hOne : euler (P \ (P \ L)) g ≤ 1 :=
        prod_le_one₀ (fun p hp => (hG p (mem_sdiff.mp hp).1).1)
          (fun p hp => (hG p (mem_sdiff.mp hp).1).2)
      have hpos : 0 ≤ euler (P \ L) g := prod_nonneg fun p hp => (hG p (hS hp)).1
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne hpos

/-- Finite lower bound for the genuine three-color Selberg denominator.
All choices of excluded marks above the radius satisfy the same bound. -/
theorem probability_ge_physical_log_cube (s : BoundingSieve) {Z A C : ℕ} {Y : ℝ}
    (hY : 1 ≤ Y) (hZ : 10 ≤ Z) (hZY : Z ≤ ⌊Y⌋₊) (hYC : ⌊Y⌋₊ ≤ C)
    (hCA : C ≤ A) (L : Finset ℕ)
    (hs : s.prodPrimes.primeFactors = highPrimes Z A \ L)
    (hL : Disjoint L (⌊Y⌋₊).primesLE)
    (hg : ∀ p ∈ s.prodPrimes.primeFactors, s.nu p = threeProfile C p) :
    (1-10/(Z:ℝ)) * (Real.log Y ^3/6) * lowEuler A * (lowEuler C)^2 /
        Real.exp (22/(Z:ℝ)) ≤
      probability s.prodPrimes.primeFactors (fun p => s.nu p)
        (fun B => (∏ p ∈ B, p) ≤ ⌊Y⌋₊) := by
  have hlocal : ∀ p : ℕ, p.Prime → Z < p → p ≤ ⌊Y⌋₊ →
      p ∈ s.prodPrimes.primeFactors ∧ (3:ℝ)/p ≤ odds (fun p => s.nu p) p := by
    intro p hp hpZ hpY
    have hpC := hpY.trans hYC
    have hmem : p ∈ s.prodPrimes.primeFactors := by
      rw [hs]
      exact mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨hpC.trans hCA,hp⟩,hpZ⟩,
        fun h => Finset.disjoint_left.mp hL h (Nat.mem_primesLE.mpr ⟨hpY,hp⟩)⟩
    refine ⟨hmem,?_⟩
    have hP : (10:ℝ)<p := by exact_mod_cast hZ.trans_lt hpZ
    have h₁ : 0 < (p:ℝ)-1 := by linarith
    have h₄ : 0 < (p:ℝ)-4 := by linarith
    have hEq : 1-3/((p:ℝ)-1) = ((p:ℝ)-4)/((p:ℝ)-1) := by
      field_simp [h₁.ne']
      ring
    dsimp [odds]
    rw [hg p hmem, threeProfile, ite_eq_left hpC, hEq]
    have hdiv : (3/((p:ℝ)-1))/(((p:ℝ)-4)/((p:ℝ)-1)) = 3/((p:ℝ)-4) := by
      field_simp [h₁.ne',h₄.ne']
    rw [hdiv]
    exact div_le_div_of_nonneg_left (by norm_num) h₄ (by linarith)
  have hV : (1-10/(Z:ℝ)) * (lowEuler A*(lowEuler C)^2/(lowEuler Z)^3) ≤
      euler s.prodPrimes.primeFactors (fun p => s.nu p) := by
    refine (physical_euler_lower hZ (hZY.trans hYC) hCA L).trans_eq ?_
    unfold euler
    apply prod_congr hs.symm
    intro p hp
    change 1-threeProfile C p = 1-s.nu p
    rw [hg p hp]
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hZE := lowEuler_pos Z
  have hP := probability_ge_log_cube s hY (by omega : 1 ≤ Z) hZY hlocal
  refine le_trans ?_ hP
  apply div_le_div_of_nonneg_right _ (Real.exp_nonneg _)
  calc
    _ = (1-10/(Z:ℝ)) * (lowEuler A*(lowEuler C)^2/(lowEuler Z)^3) *
        (Real.log Y ^3/6) * (lowEuler Z)^3 := by
      field_simp [hZE.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hV (by positivity))
      (pow_nonneg hZE.le _)

#print axioms physical_euler_lower
#print axioms probability_ge_physical_log_cube

end
end Chen39PrimeQSelbergPhysical
