import Chen39HyperbolaWeights

/-! The true short-composite branch as a convolution in the two quotients by five. -/

namespace Chen39FixedCofactorMass

open Finset ArithmeticFunction Chen39HyperbolaWeights

noncomputable section

private theorem primeLog_nonneg' (t : ℕ) : 0 ≤ primeLog t := by
  unfold primeLog
  split
  · exact vonMangoldt_nonneg
  · exact le_rfl

private theorem not_prime_five_mul {u : ℕ} (hu : 5 ≤ u) : ¬ (5 * u).Prime := by
  intro hp
  have h5 : (5 : ℕ).Prime := by decide
  have heq := (Nat.prime_dvd_prime_iff_eq h5 hp).mp (dvd_mul_right 5 u)
  omega

theorem hyperbola_on_five_multiple {u : ℕ} (hu : 5 ≤ u) :
    hyperbola primeLog (5 * u) = Real.log 5 * primeLog u := by
  have h5 : (5 : ℕ).Prime := by decide
  have hdiv : (5 * u) / 5 = u := Nat.mul_div_cancel_left u (by decide)
  have hmem : 5 ∈ smallFactors (5 * u) := by
    rw [smallFactors, mem_filter, Nat.mem_divisors, hdiv]
    exact ⟨⟨dvd_mul_right 5 u, by omega⟩, h5, hu⟩
  have hzero : primeLog (5 * u) = 0 := by simp [primeLog, not_prime_five_mul hu]
  rw [hyperbola, hzero, zero_mul, zero_add]
  have hsingle : (∑ a ∈ ({5} : Finset ℕ), vonMangoldt a * primeLog (5 * u / a)) =
      ∑ a ∈ smallFactors (5 * u), vonMangoldt a * primeLog (5 * u / a) := by
    refine sum_subset (singleton_subset_iff.mpr hmem) ?_
    intro a ha hnot
    obtain ⟨⟨hdivA, _⟩, haPrime, hle⟩ : (a ∣ 5 * u ∧ 5 * u ≠ 0) ∧
        a.Prime ∧ a ≤ 5 * u / a := by
      simpa only [smallFactors, mem_filter, Nat.mem_divisors] using ha
    let b := 5 * u / a
    have hab : a * b = 5 * u := Nat.mul_div_cancel' hdivA
    change a ≤ b at hle
    have hnot' : a ≠ 5 := by simpa only [mem_singleton] using hnot
    by_cases hb : b.Prime
    · have hfiveDvd : 5 ∣ a * b := by rw [hab]; exact dvd_mul_right 5 u
      rcases h5.dvd_mul.mp hfiveDvd with hA | hB
      · exact (hnot' ((Nat.prime_dvd_prime_iff_eq h5 haPrime).mp hA).symm).elim
      · have hb5 : b = 5 := ((Nat.prime_dvd_prime_iff_eq h5 hb).mp hB).symm
        have hau : a = u := by
          apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
          rw [mul_comm 5 a, ← hb5, hab, hb5]
        exact (hnot' (by omega)).elim
    · change vonMangoldt a * primeLog b = 0
      simp [primeLog, hb]
  rw [← hsingle, sum_singleton, hdiv, vonMangoldt_apply_prime h5]
  simp only [Nat.cast_ofNat]

def shortWeight (D t : ℕ) : ℝ :=
  ∑ a ∈ (smallFactors t).filter (· ≤ D), vonMangoldt a * primeLog (t / a)

def shortMass23 (T D L U : ℕ) : ℝ :=
  let n := 30 * T + 16
  ∑ q ∈ (Icc L U).filter (fun q => q ≤ n ∧ q % 30 = 23),
    chenLog primeLog (n - q) * chenLog primeLog q *
      (primeLog (q + 6) * shortWeight D (q + 8))

def leftFactor (c : ℕ) : ℝ := primeLog c * primeLog (5 * c - 2)

def rightFactor (D d : ℕ) : ℝ :=
  primeLog d * primeLog (5 * d - 2) * primeLog (5 * d + 4) * shortWeight D (5 * d + 6)

def quotientIndices (T L U : ℕ) : Finset ℕ :=
  (range (6 * T + 5)).filter fun d => d % 6 = 5 ∧ L ≤ 5 * d - 2 ∧ 5 * d - 2 ≤ U

theorem short_mass23_quotient (T D L U : ℕ) :
    shortMass23 T D L U = (Real.log 5) ^ 2 *
      ∑ d ∈ quotientIndices T L U, leftFactor (6 * T + 4 - d) * rightFactor D d := by
  rw [shortMass23, mul_sum]
  refine sum_bij' (fun q _ => (q + 2) / 5) (fun d _ => 5 * d - 2) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hI, hle, hmod⟩ := mem_filter.mp hq
    obtain ⟨hL, hU⟩ := mem_Icc.mp hI
    rw [quotientIndices, mem_filter, mem_range]
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro d hd
    obtain ⟨hlt, hmod, hL, hU⟩ : d < 6 * T + 5 ∧ d % 6 = 5 ∧
        L ≤ 5 * d - 2 ∧ 5 * d - 2 ≤ U := by
      simpa only [quotientIndices, mem_filter, mem_range] using hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hL, hU⟩, by omega, by omega⟩
  · intro q hq
    have hm := (mem_filter.mp hq).2.2
    omega
  · intro d hd
    have hm := (mem_filter.mp hd).2.1
    omega
  · intro q hq
    obtain ⟨_, hle, hmod⟩ := mem_filter.mp hq
    let n := 30 * T + 16
    let d := (q + 2) / 5
    let c := 6 * T + 4 - d
    have hd : 5 ≤ d := by dsimp [d]; omega
    have hc : 5 ≤ c := by dsimp [c, d]; omega
    have hQ : q + 2 = 5 * d := by dsimp [d]; omega
    have hP : n - q + 2 = 5 * c := by dsimp [n, c, d]; omega
    change chenLog primeLog (n - q) * chenLog primeLog q *
      (primeLog (q + 6) * shortWeight D (q + 8)) =
        (Real.log 5) ^ 2 * (leftFactor c * rightFactor D d)
    unfold chenLog leftFactor rightFactor
    rw [hP, hQ, hyperbola_on_five_multiple hc, hyperbola_on_five_multiple hd,
      show 5 * c - 2 = n - q by omega, show 5 * d - 2 = q by omega,
      show 5 * d + 4 = q + 6 by omega, show 5 * d + 6 = q + 8 by omega]
    ring

theorem short_mass23_le_triple_mass (T D L U : ℕ) :
    shortMass23 T D L U ≤ tripleMass primeLog (30 * T + 16) := by
  classical
  let n := 30 * T + 16
  let Q := (Icc L U).filter (fun q => q ≤ n ∧ q % 30 = 23)
  have hQ : Q ⊆ Ioo 0 n := by
    intro q hq
    obtain ⟨_, hle, hmod⟩ := mem_filter.mp hq
    have hnmod : n % 30 = 16 := by dsimp [n]; omega
    exact mem_Ioo.mpr ⟨by omega, by omega⟩
  have hz (q : ℕ) : 0 ≤ hyperbola primeLog q := by
    rw [hyperbola]
    exact add_nonneg
      (mul_nonneg (primeLog_nonneg' q) (Real.log_natCast_nonneg q))
      (sum_nonneg fun a _ => mul_nonneg vonMangoldt_nonneg (primeLog_nonneg' _))
  have hc (q : ℕ) : 0 ≤ chenLog primeLog q := mul_nonneg (primeLog_nonneg' _) (hz _)
  have hsum (t : ℕ) : shortWeight D t ≤ hyperbola primeLog t := by
    rw [shortWeight, hyperbola]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans
      (le_add_of_nonneg_left (mul_nonneg (primeLog_nonneg' _) (Real.log_natCast_nonneg _)))
    exact fun a _ _ => mul_nonneg vonMangoldt_nonneg (primeLog_nonneg' _)
  calc
    shortMass23 T D L U ≤ ∑ q ∈ Q,
        chenLog primeLog (n - q) * chenLog primeLog q * chenLog primeLog (q + 6) := by
      apply sum_le_sum
      intro q _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsum (q + 8))
        (primeLog_nonneg' _)) (mul_nonneg (hc _) (hc _))
    _ ≤ tripleMass primeLog n := sum_le_sum_of_subset_of_nonneg hQ
      (fun q _ _ => mul_nonneg (mul_nonneg (hc _) (hc _)) (hc (q + 6)))

#print axioms hyperbola_on_five_multiple
#print axioms short_mass23_quotient
#print axioms short_mass23_le_triple_mass

end

end Chen39FixedCofactorMass
