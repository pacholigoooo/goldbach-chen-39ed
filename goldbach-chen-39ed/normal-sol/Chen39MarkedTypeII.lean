import Chen39MarkedDivisorAudit

namespace Chen39MarkedTypeII

open Finset Chen39MarkedDivisorAudit Sol39Chen
open scoped Classical

/-- The left Chen mark separates exactly from the right marks and the signed divisor weight. -/
theorem marked_long_separates (n D : ℕ) :
    markedLong n D = ∑ q ∈ range (n + 1),
      (if ChenPrime (n - q) then (1 : ℝ) else 0) *
        (if ChenPrime q ∧ (q + 8).primeFactorsList.length ≤ 2 then
          ∑ d ∈ (q + 6).divisors.filter (D < ·), logMobius d else 0) := by
  rw [markedLong, marked, sum_filter]
  apply sum_congr rfl
  intro q _
  by_cases hLeft : ChenPrime (n - q)
  · by_cases hRight : ChenPrime q ∧ (q + 8).primeFactorsList.length ≤ 2
    · have hMark : ChenPrime (n - q) ∧ ChenPrime q ∧ (q + 8).primeFactorsList.length ≤ 2 :=
        ⟨hLeft, hRight⟩
      rw [ite_eq_left hMark, ite_eq_left hLeft, ite_eq_left hRight, one_mul]
    · have hMark : ¬(ChenPrime (n - q) ∧ ChenPrime q ∧ (q + 8).primeFactorsList.length ≤ 2) :=
        fun h => hRight h.2
      rw [ite_eq_right hMark, ite_eq_left hLeft, ite_eq_right hRight, mul_zero]
  · have hMark : ¬(ChenPrime (n - q) ∧ ChenPrime q ∧ (q + 8).primeFactorsList.length ≤ 2) :=
      fun h => hLeft h.1
    rw [ite_eq_right hMark, ite_eq_right hLeft, zero_mul]

private theorem complementary_range {r N D : ℕ} (hr : 0 < r) (hrN : r ≤ N) :
    r.divisors.filter (fun m => D < r / m) =
      (Icc 1 (N / (D + 1))).filter (fun m => m ∣ r ∧ D < r / m) := by
  ext m
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hDiv, _⟩, hD⟩
    have hm : 0 < m := Nat.pos_of_dvd_of_pos hDiv hr
    have hMul : m * (r / m) = r := Nat.mul_div_cancel' hDiv
    have hBound : m * (D + 1) ≤ N :=
      (Nat.mul_le_mul_left m (Nat.succ_le_of_lt hD)).trans (by rw [hMul]; exact hrN)
    exact ⟨⟨hm, (Nat.le_div_iff_mul_le (by omega)).mpr hBound⟩, hDiv, hD⟩
  · rintro ⟨_, hDiv, hD⟩
    exact ⟨⟨hDiv, hr.ne'⟩, hD⟩

/-- Complementing and transposing the finite divisor sum retains the signed coefficients. -/
theorem marked_long_by_complement (n D : ℕ) :
    markedLong n D = ∑ m ∈ Icc 1 ((n + 6) / (D + 1)),
      ∑ q ∈ (marked n).filter (fun q => m ∣ q + 6 ∧ D < (q + 6) / m),
        logMobius ((q + 6) / m) := by
  have hComplement {q : ℕ} (hq : q ∈ marked n) :
      (∑ d ∈ (q + 6).divisors.filter (D < ·), logMobius d) =
        ∑ m ∈ (Icc 1 ((n + 6) / (D + 1))).filter (fun m => m ∣ q + 6 ∧ D < (q + 6) / m),
          logMobius ((q + 6) / m) := by
    have hqBound := mem_range.mp (mem_filter.mp hq).1
    rw [← complementary_range (by omega : 0 < q + 6) (by omega : q + 6 ≤ n + 6)]
    simpa only [sum_filter] using
      (Nat.sum_div_divisors (q + 6) (fun d => if D < d then logMobius d else 0)).symm
  calc
    markedLong n D = ∑ q ∈ marked n,
        ∑ m ∈ (Icc 1 ((n + 6) / (D + 1))).filter
          (fun m => m ∣ q + 6 ∧ D < (q + 6) / m), logMobius ((q + 6) / m) :=
      sum_congr rfl (fun _ => hComplement)
    _ = _ := by simp only [sum_filter]; exact sum_comm

/-- On the Goldbach factor equation, the odd outer cofactor is a unit against both
complementary divisors, and the second factor is in the residue `2/a` modulo `d`. -/
theorem complement_units {a b d m : ℕ} (ha : a.Coprime 2) (h : a * b = d * m + 2) :
    a.Coprime d ∧ a.Coprime m ∧ a * b ≡ 2 [MOD d] := by
  have hDiv : a ∣ d * m + 2 := by rw [← h]; exact dvd_mul_right a b
  have hgA : a.gcd (d * m) ∣ a := Nat.gcd_dvd_left _ _
  have hgM : a.gcd (d * m) ∣ d * m := Nat.gcd_dvd_right _ _
  have hgTwo : a.gcd (d * m) ∣ 2 := by
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub (hgA.trans hDiv) hgM
  have hCoprime : a.Coprime (d * m) := Nat.eq_one_of_dvd_coprimes ha hgA hgTwo
  obtain ⟨hCD, hCM⟩ := Nat.coprime_mul_iff_right.mp hCoprime
  have hCong : d * m ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d m)
  rw [h]
  exact ⟨hCD, hCM, by simpa only [zero_add] using hCong.add_right 2⟩

/-- Keeping `a` and the complementary divisor `m` fixed gives simultaneous progressions
for the Möbius argument `d` and the Mangoldt argument `b`. -/
theorem fixed_complement_progressions {a b b₀ d d₀ m : ℕ} (ha₀ : 0 < a)
    (ha : a.Coprime 2) (h : a * b = d * m + 2) (h₀ : a * b₀ = d₀ * m + 2)
    (hOrder : d₀ ≤ d) : ∃ t : ℕ, d = d₀ + a * t ∧ b = b₀ + m * t := by
  have hCM := (complement_units ha h).2.1
  have hd : d * m + 2 ≡ 0 [MOD a] := Nat.modEq_zero_iff_dvd.mpr (by rw [← h]; exact dvd_mul_right a b)
  have hd₀ : d₀ * m + 2 ≡ 0 [MOD a] :=
    Nat.modEq_zero_iff_dvd.mpr (by rw [← h₀]; exact dvd_mul_right a b₀)
  have hResidue := Nat.ModEq.cancel_right_of_coprime hCM
    (Nat.ModEq.add_right_cancel' 2 (hd₀.trans hd.symm))
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hOrder).mp hResidue
  have htD : d = d₀ + a * t := by omega
  have hProd : a * b = a * (b₀ + m * t) := calc
    _ = d * m + 2 := h
    _ = (d₀ * m + 2) + a * (m * t) := by rw [htD]; ring
    _ = _ := by rw [← h₀]; ring
  exact ⟨t, htD, Nat.eq_of_mul_eq_mul_left ha₀ hProd⟩

#print axioms marked_long_separates
#print axioms marked_long_by_complement
#print axioms fixed_complement_progressions

end Chen39MarkedTypeII
