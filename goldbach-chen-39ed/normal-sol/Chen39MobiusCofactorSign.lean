import Chen39MarkedPowerDebit

/-! A signed cofactor reweighting that removes prime-power noise exactly. -/

namespace Chen39MobiusCofactorSign

open ArithmeticFunction Finset Sol39Chen Chen39MarkedDivisorAudit Chen39MarkedPowerDebit
open scoped Classical

noncomputable def primeDetector (r : ℕ) : ℝ :=
  -(ArithmeticFunction.moebius r : ℝ) * vonMangoldt r

theorem primeDetector_eq (r : ℕ) :
    primeDetector r = if r.Prime then Real.log (r : ℝ) else 0 := by
  unfold primeDetector
  by_cases hr : r.Prime
  · simp [hr, moebius_apply_prime hr, vonMangoldt_apply_prime hr]
  · by_cases hPow : IsPrimePow r
    · simp [hr, moebius_apply_isPrimePow_not_prime hPow hr]
    · simp [hr, vonMangoldt_eq_zero_iff.mpr hPow]

private theorem cofactor_coefficient {r d : ℕ} (hr : Squarefree r) (hd : d ∣ r) :
    -(ArithmeticFunction.moebius r : ℝ) * logMobius d =
      (ArithmeticFunction.moebius (r / d) : ℝ) * Real.log d := by
  have hMul : r / d * d = r := Nat.div_mul_cancel hd
  have hCoprime : (r / d).Coprime d := Nat.coprime_of_squarefree_mul (hMul.symm ▸ hr)
  have hMu : (ArithmeticFunction.moebius r : ℝ) =
      (ArithmeticFunction.moebius (r / d) : ℝ) * (ArithmeticFunction.moebius d : ℝ) := by
    exact_mod_cast hMul ▸ isMultiplicative_moebius.map_mul_of_coprime hCoprime
  have hSq : (ArithmeticFunction.moebius d : ℝ) ^ 2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree (hr.squarefree_of_dvd hd)
  rw [logMobius, hMu]
  linear_combination (ArithmeticFunction.moebius (r / d) : ℝ) * Real.log d * hSq

noncomputable def cofactorLong (r D : ℕ) : ℝ :=
  ∑ m ∈ r.divisors.filter (fun m => D < r / m),
    (ArithmeticFunction.moebius m : ℝ) * Real.log (r / m : ℕ)

theorem reweighted_long_eq (r D : ℕ) :
    -(ArithmeticFunction.moebius r : ℝ) *
        (∑ d ∈ r.divisors.filter (fun d => D < d), logMobius d) =
      if Squarefree r then cofactorLong r D else 0 := by
  by_cases hSq : Squarefree r
  · rw [ite_eq_left hSq, mul_sum]
    have hWeight :
        (∑ d ∈ r.divisors.filter (fun d => D < d), -(ArithmeticFunction.moebius r : ℝ) *
          logMobius d) =
        ∑ d ∈ r.divisors.filter (fun d => D < d),
          (ArithmeticFunction.moebius (r / d) : ℝ) * Real.log d :=
      sum_congr rfl fun _ hd => cofactor_coefficient hSq
        (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    rw [hWeight, cofactorLong, sum_filter, sum_filter]
    let f : ℕ → ℕ → ℝ :=
      fun d m => if D < d then (ArithmeticFunction.moebius m : ℝ) * Real.log d else 0
    exact (Nat.sum_divisorsAntidiagonal f (n := r)).symm.trans
      (Nat.sum_divisorsAntidiagonal' f (n := r))
  · simp [hSq, moebius_eq_zero_of_not_squarefree hSq]

theorem cofactorLong_eq_top_add_erase {r D : ℕ} (hD : D < r) :
    cofactorLong r D = Real.log (r : ℝ) +
      ∑ m ∈ (r.divisors.filter (fun m => D < r / m)).erase 1,
        (ArithmeticFunction.moebius m : ℝ) * Real.log (r / m : ℕ) := by
  let A := r.divisors.filter (fun m => D < r / m)
  have hOne : 1 ∈ A := by
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩, by simpa using hD⟩
  have h := sum_erase_add A (fun m => (ArithmeticFunction.moebius m : ℝ) * Real.log (r / m : ℕ)) hOne
  simpa [cofactorLong, A, add_comm] using h.symm

theorem marked_detector_eq (n : ℕ) :
    (∑ q ∈ marked n, primeDetector (q + 6)) = primeMass n := by
  simp only [primeMass, primeDetector_eq, sum_filter]

theorem marked_detector_pos_iff (n : ℕ) :
    0 < (∑ q ∈ marked n, primeDetector (q + 6)) ↔ HasRepresentation n := by
  rw [marked_detector_eq, representation_iff_prime_in_marked]
  constructor
  · intro h
    by_contra! hEmpty
    have hZero : primeMass n = 0 := by
      apply sum_eq_zero
      intro q hq
      exact (hEmpty q (mem_filter.mp hq).1 (mem_filter.mp hq).2).elim
    linarith
  · rintro ⟨q, hq, hPrime⟩
    have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    exact sum_pos' (fun q _ => Real.log_natCast_nonneg (q + 6))
      ⟨q, mem_filter.mpr ⟨hq, hPrime⟩, Real.log_pos (by push_cast; linarith)⟩

#print axioms reweighted_long_eq
#print axioms cofactorLong_eq_top_add_erase
#print axioms marked_detector_pos_iff

end Chen39MobiusCofactorSign
