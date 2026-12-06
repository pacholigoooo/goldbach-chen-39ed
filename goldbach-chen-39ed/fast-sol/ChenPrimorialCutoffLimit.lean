import Mathlib

/-!
# The range of a CRT roughness certificate for Goldbach 39ed

Chebyshev's elementary lower bound forces a logarithmic cutoff whenever the
primorial divides a polynomially bounded modulus. The divisibility holds for
any full congruence class that excludes all primes up to its cutoff.
-/

namespace ChenPrimorialCutoffLimit

open Finset Filter
open scoped Classical Topology

/-- A linear lower bound for the log of the primorial. -/
theorem eventually_log_primorial_ge : ∀ᶠ z : ℕ in atTop,
    (Real.log 2 / 2) * (z : ℝ) ≤ Real.log (primorial z : ℝ) := by
  have hLog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hError := Chebyshev.isLittleO_psi_sub_theta_id.bound (half_pos hLog)
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (7 : ℕ), hCast.eventually hError] with z hz hErr
  change ‖Chebyshev.psi (z : ℝ) - Chebyshev.theta (z : ℝ)‖ ≤
    (Real.log 2 / 2) * ‖(z : ℝ)‖ at hErr
  have hDiff : Chebyshev.psi (z : ℝ) - Chebyshev.theta (z : ℝ) ≤ (Real.log 2 / 2) * (z : ℝ) := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) z)] using hErr
  have hPsi := Chebyshev.psi_ge_of_seven_le hz
  have hTheta : (Real.log 2 / 2) * (z : ℝ) ≤ Chebyshev.theta (z : ℝ) := by
    linarith only [hPsi, hDiff]
  simpa only [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] using hTheta

/-- A polynomial modulus can contain a primorial only up to a logarithmic cutoff. -/
theorem eventually_cutoff_of_primorial_dvd (θ : ℝ) : ∀ᶠ X : ℕ in atTop,
    ∀ z D : ℕ, 0 < D → primorial z ∣ D → (D : ℝ) ≤ (X : ℝ) ^ θ →
      (z : ℝ) ≤ max 1 (θ / (Real.log 2 / 2)) * Real.log (X : ℝ) := by
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp eventually_log_primorial_ge
  have hLogGrow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLogGrow.eventually_ge_atTop (Z : ℝ)]
    with X hX hLogX z D hD hDvd hDsize
  have hXPos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogNonneg : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  by_cases hz : Z ≤ z
  · have hPrimorial := Real.log_le_log (Nat.cast_pos.mpr (primorial_pos z))
      (Nat.cast_le.mpr (Nat.le_of_dvd hD hDvd))
    have hLogD := Real.log_le_log (Nat.cast_pos.mpr hD) hDsize
    rw [Real.log_rpow hXPos] at hLogD
    have hBound := (hZ z hz).trans (hPrimorial.trans hLogD)
    have hConst : 0 < Real.log (2 : ℝ) / 2 := half_pos (Real.log_pos (by norm_num))
    calc
      (z : ℝ) ≤ θ * Real.log (X : ℝ) / (Real.log 2 / 2) :=
        (le_div_iff₀ hConst).mpr (by simpa only [mul_comm (z : ℝ)] using hBound)
      _ = (θ / (Real.log 2 / 2)) * Real.log (X : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hLogNonneg
  · have hz' : (z : ℝ) ≤ Z := Nat.cast_le.mpr (by omega)
    exact (hz'.trans hLogX).trans (le_mul_of_one_le_left hLogNonneg (le_max_left ..))

/-- Excluding a prime divisor on a full shifted residue class requires it in the modulus. -/
theorem dvd_modulus_of_class_avoids_prime {D a s p : ℕ} (hp : p.Prime)
    (hAvoid : ∀ q : ℕ, q ≡ a [MOD D] → ¬p ∣ q + s) : p ∣ D := by
  by_contra hMissing
  have hCop : D.Coprime p := (hp.coprime_iff_not_dvd.mpr hMissing).symm
  let b := p - s % p
  let q := Nat.chineseRemainder hCop a b
  have hDiv : (b + s) % p = 0 := calc
    _ = (b + s % p) % p := (Nat.mod_modEq s p).symm.add_left b
    _ = 0 := by
      dsimp [b]
      rw [Nat.sub_add_cancel (Nat.mod_lt s hp.pos).le, Nat.mod_self]
  have hMod : (q.val + s) % p = (b + s) % p := q.property.2.add_right s
  exact hAvoid q.val q.property.1 (Nat.dvd_of_mod_eq_zero (hMod.trans hDiv))

/-- The cutoff bound applies to any modulus certifying avoidance on an entire class. -/
theorem eventually_cutoff_of_class_avoids_primes (θ : ℝ) : ∀ᶠ X : ℕ in atTop,
    ∀ z D a s : ℕ, 0 < D → (D : ℝ) ≤ (X : ℝ) ^ θ →
      (∀ q : ℕ, q ≡ a [MOD D] → ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ q + s) →
      (z : ℝ) ≤ max 1 (θ / (Real.log 2 / 2)) * Real.log (X : ℝ) := by
  filter_upwards [eventually_cutoff_of_primorial_dvd θ] with X hBound z D a s hD hDsize hAvoid
  have hSub : z.primesLE ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hpz, hpPrime⟩ := Nat.mem_primesLE.mp hp
    have hDiv : p ∣ D := dvd_modulus_of_class_avoids_prime hpPrime (fun q hq => hAvoid q hq p hpPrime hpz)
    exact hpPrime.mem_primeFactors hDiv hD.ne'
  have hPrimorial : primorial z ∣ D := by
    rw [primorial_eq_prod_primesLE]
    exact (prod_dvd_prod_of_subset _ _ id hSub).trans (Nat.prod_primeFactors_dvd D)
  exact hBound z D hD hPrimorial hDsize

/-- Prime-factor multiplicity is bounded by the size and an actual roughness cutoff. -/
theorem omega_lt_of_rough_lt_pow {z t k : ℕ} (ht : 0 < t) (hSize : t < (z + 1) ^ k)
    (hRough : ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ t) : t.primeFactorsList.length < k := by
  have hProd (xs : List ℕ) (hAll : ∀ p ∈ xs, z + 1 ≤ p) : (z + 1) ^ xs.length ≤ xs.prod := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      rw [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hAll p (by simp)) (ih fun q hq => hAll q (List.mem_cons_of_mem p hq))
  have hFactors (p : ℕ) (hp : p ∈ t.primeFactorsList) : z + 1 ≤ p := by
    obtain ⟨hpPrime, hpDiv⟩ := (Nat.mem_primeFactorsList ht.ne').mp hp
    exact Nat.succ_le_of_lt (lt_of_not_ge fun hpz => hRough p hpPrime hpz hpDiv)
  have hPower := hProd t.primeFactorsList hFactors
  rw [Nat.prod_primeFactorsList ht.ne'] at hPower
  by_contra h
  exact (not_le_of_gt hSize) ((Nat.pow_le_pow_right (Nat.succ_pos z) (Nat.le_of_not_gt h)).trans hPower)

/-- Below the square of the first possible factor, roughness certifies primality. -/
theorem prime_of_rough_lt_square {z t : ℕ} (ht : 2 ≤ t) (hSize : t < (z + 1) ^ 2)
    (hRough : ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ t) : t.Prime := by
  by_contra h
  have hp := Nat.minFac_prime (by omega : t ≠ 1)
  have hMin : z + 1 ≤ t.minFac := Nat.succ_le_of_lt (lt_of_not_ge
    fun hLe => hRough t.minFac hp hLe (Nat.minFac_dvd t))
  exact (not_le_of_gt hSize) ((Nat.pow_le_pow_left hMin 2).trans (Nat.minFac_sq_le_self (by omega) h))

/-- Exact division by five removes one prime factor, counted with multiplicity. -/
theorem omega_eq_div_five_add_one {t : ℕ} (ht : 0 < t) (hFive : 5 ∣ t) :
    t.primeFactorsList.length = (t / 5).primeFactorsList.length + 1 := by
  have hQuot : 0 < t / 5 := Nat.div_pos (Nat.le_of_dvd ht hFive) (by decide)
  have hPerm := Nat.perm_primeFactorsList_mul (by decide : (5 : ℕ) ≠ 0) hQuot.ne'
  have hLength := hPerm.length_eq
  rw [Nat.mul_div_cancel' hFive, Nat.primeFactorsList_prime (by decide : (5 : ℕ).Prime),
    List.length_append, List.length_singleton] at hLength
  omega

/-- With the possible factor five removed, the size threshold depends on whether
that factor used one of the two allowed prime factors. -/
theorem omega_le_two_of_once_stripped_rough {z t : ℕ} (ht : 0 < t)
    (hSize : (if 5 ∣ t then t / 5 else t) < (z + 1) ^ (if 5 ∣ t then 2 else 3))
    (hRough : ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ (if 5 ∣ t then t / 5 else t)) :
    t.primeFactorsList.length ≤ 2 := by
  by_cases hFive : 5 ∣ t
  · simp only [ite_eq_left hFive] at hSize hRough
    have hQuot : 0 < t / 5 := Nat.div_pos (Nat.le_of_dvd ht hFive) (by decide)
    have hBound := omega_lt_of_rough_lt_pow hQuot hSize hRough
    rw [omega_eq_div_five_add_one ht hFive]
    omega
  · simp only [ite_eq_right hFive] at hSize hRough
    exact Nat.le_of_lt_succ (omega_lt_of_rough_lt_pow ht hSize hRough)

#print axioms eventually_cutoff_of_class_avoids_primes
#print axioms omega_lt_of_rough_lt_pow
#print axioms prime_of_rough_lt_square
#print axioms omega_le_two_of_once_stripped_rough

end ChenPrimorialCutoffLimit
