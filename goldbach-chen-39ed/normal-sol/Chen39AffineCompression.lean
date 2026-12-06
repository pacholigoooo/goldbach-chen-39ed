import ChenSeventeenProgressions
import ChenAdmissibleResidueLift

namespace Chen39AffineCompression

open Finset ChenSquareSample Chen39NextPositive ChenSeventeenProgressions

/-- An ordinary Chen prime can be arbitrarily large in any fixed twin-admissible class. -/
private theorem unbounded_in_admissible_class {d a : ℕ} (hd : 0 < d) (ha : a < d)
    (hAdm : (a * (a + 2)).Coprime d) (B : ℕ) :
    ∃ q : ℕ, B < q ∧ q % 6 = 5 ∧ IsChen q ∧ q % d = a := by
  obtain ⟨A, hA, hAd, hA6, hAcop⟩ := ChenAdmissibleResidueLift.exists_lift_mod_six hd ha hAdm
  let D := d.lcm 6
  obtain ⟨c, hc, X₀, hCount⟩ := right_chens_log_two
    (Nat.lcm_pos hd (by decide)) (Nat.dvd_lcm_right d 6) hA hA6 hAcop
  let X := max X₀ (B + 1)
  have hX : B + 1 ≤ X := le_max_right _ _
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPos := (div_pos (mul_pos hc hXpos) (pow_pos (scale_log_pos X) 2)).trans_le
    (hCount X (le_max_left _ _))
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (rightClassChens X D A).card by exact_mod_cast hPos)
  obtain ⟨hWindow, hChen, hMod⟩ := mem_filter.mp hq
  have hLow := (mem_Icc.mp hWindow).1
  have hA' : A < D := hA
  have hqA : q ≡ A [MOD D] := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hA'] using hMod
  have hSix : q % 6 = 5 := calc
    _ = A % 6 := hqA.of_dvd (Nat.dvd_lcm_right d 6)
    _ = _ := hA6
  have hdEq : q % d = a := calc
    _ = A % d := hqA.of_dvd (Nat.dvd_lcm_left d 6)
    _ = _ := hAd
  exact ⟨q, by omega, hSix, hChen, hdEq⟩

private theorem seed_add (k L r b : ℕ) (hb : b ≤ L) :
    k * (L - b) + r + k * b = k * L + r := by
  calc
    _ = k * ((L - b) + b) + r := by ring
    _ = _ := by rw [Nat.sub_add_cancel hb]

private theorem prime_does_not_divide_seed {k L r b : ℕ} (hb : b ≤ L)
    (hr : r < L) (hkb : k * b < L) (hnr : ¬ k ∣ r) : ¬ L ∣ k * (L - b) + r := by
  intro hDiv
  have hAdded := (Nat.modEq_zero_iff_dvd.mpr hDiv).add_right (k * b)
  rw [seed_add k L r b hb, zero_add] at hAdded
  have hZero : k * L ≡ 0 [MOD L] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left L k)
  have hMod := (hZero.add_right r).symm.trans hAdded
  rw [zero_add] at hMod
  change r % L = (k * b) % L at hMod
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hkb] at hMod
  exact hnr ⟨b, hMod⟩

/-- The integral affine map `k*t+r ↦ t+b` loses primality on arbitrarily
large ordinary Chen primes in every prescribed twin-admissible input class. -/
theorem compression_loses_primality {k r : ℕ} (hk : 2 ≤ k)
    (hAdm : (r * (r + 2)).Coprime k) (b B : ℕ) :
    ∃ t : ℕ, B < k * t + r ∧ (k * t + r) % 6 = 5 ∧ IsChen (k * t + r) ∧
      ¬ (t + b).Prime := by
  have hkpos : 0 < k := by omega
  have hnR : ¬ k ∣ r := by
    intro h
    have hkOne := Nat.eq_one_of_dvd_coprimes hAdm (h.trans (dvd_mul_right r (r + 2))) (dvd_refl k)
    omega
  have hnR₂ : ¬ k ∣ r + 2 := by
    intro h
    have hkOne := Nat.eq_one_of_dvd_coprimes hAdm (h.trans (dvd_mul_left (r + 2) r)) (dvd_refl k)
    omega
  obtain ⟨L, hLsize, hLprime⟩ := Nat.exists_infinite_primes (b + k + r + k * b + 3)
  have hbL : b ≤ L := by omega
  have hkL : k < L := by omega
  have hrL : r + 2 < L := by omega
  have hkbL : k * b < L := by omega
  let a := k * (L - b) + r
  let d := k * L
  have hd : 0 < d := Nat.mul_pos hkpos hLprime.pos
  have hAmodK : a ≡ r [MOD k] := by
    have hZero : k * (L - b) ≡ 0 [MOD k] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right k (L - b))
    simpa only [a, zero_add] using hZero.add_right r
  have hAk : (a * (a + 2)).Coprime k := by
    unfold Nat.Coprime
    rw [(hAmodK.mul (hAmodK.add_right 2)).gcd_eq]
    exact hAdm
  have hAL : (a * (a + 2)).Coprime L := by
    apply (hLprime.coprime_iff_not_dvd.mpr (hLprime.not_dvd_mul ?_ ?_)).symm
    · exact prime_does_not_divide_seed hbL (by omega) hkbL hnR
    · simpa only [a, Nat.add_assoc] using prime_does_not_divide_seed hbL hrL hkbL hnR₂
  have haD : (a * (a + 2)).Coprime d := hAk.mul_right hAL
  let u := a % d
  have hu : u < d := Nat.mod_lt _ hd
  have huA : u ≡ a [MOD d] := Nat.mod_modEq a d
  have huAdm : (u * (u + 2)).Coprime d := by
    unfold Nat.Coprime
    rw [(huA.mul (huA.add_right 2)).gcd_eq]
    exact haD
  obtain ⟨q, hqBound, hqSix, hqChen, hqu⟩ :=
    unbounded_in_admissible_class hd hu huAdm (max B (k * (L + 1) + r))
  have hqU : q ≡ u [MOD d] := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hu] using hqu
  have hqA := hqU.trans huA
  have hqR : q ≡ r [MOD k] := (hqA.of_dvd (dvd_mul_right k L)).trans hAmodK
  have hqLarge : k * (L + 1) + r < q := (le_max_right B _).trans_lt hqBound
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (show r ≤ q by omega)).mp hqR.symm
  have hqEq : q = k * t + r := by omega
  have htL : L < t := by
    by_contra! h
    have hMul := Nat.mul_le_mul_left k (show t ≤ L + 1 by omega)
    omega
  have hqL : q ≡ a [MOD L] := hqA.of_dvd (dvd_mul_left L k)
  have hAdded := hqL.add_right (k * b)
  rw [show q + k * b = k * (t + b) + r by rw [hqEq]; ring, seed_add k L r b hbL] at hAdded
  have hProduct := Nat.ModEq.add_right_cancel' r hAdded
  have hZero : k * L ≡ 0 [MOD L] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left L k)
  have hDiv := Nat.modEq_zero_iff_dvd.mp (hProduct.trans hZero)
  have hDivImage := hLprime.dvd_mul.mp hDiv |>.resolve_left (Nat.not_dvd_of_pos_of_lt hkpos hkL)
  have hComposite : ¬ (t + b).Prime := by
    intro hPrime
    rcases hPrime.eq_one_or_self_of_dvd L hDivImage with h | h
    · exact hLprime.ne_one h
    · omega
  exact ⟨t, hqEq ▸ (le_max_left B _).trans_lt hqBound, hqEq ▸ hqSix, hqEq ▸ hqChen, hComposite⟩

theorem signed_compression_loses_primality {k r : ℕ} (hk : 2 ≤ k)
    (hAdm : (r * (r + 2)).Coprime k) (b : ℤ) (B : ℕ) :
    ∃ t u : ℕ, B < k * t + r ∧ (k * t + r) % 6 = 5 ∧ IsChen (k * t + r) ∧
      (u : ℤ) = (t : ℤ) + b ∧ ¬u.Prime := by
  let s := (-b).toNat
  let c := b.toNat
  let r' := k * s + r
  have hr' : r' ≡ r [MOD k] := by
    have hZero : k * s ≡ 0 [MOD k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right k s)
    simpa only [r', zero_add] using hZero.add_right r
  have hAdm' : (r' * (r' + 2)).Coprime k := by
    unfold Nat.Coprime
    rw [(hr'.mul (hr'.add_right 2)).gcd_eq]
    exact hAdm
  obtain ⟨j, hjB, hjSix, hChen, hPrime⟩ := compression_loses_primality hk hAdm' c B
  have hq : k * (j + s) + r = k * j + r' := by dsimp [r']; ring
  have hc : (c : ℤ) = (s : ℤ) + b := by dsimp [s, c]; omega
  have hImage : ((j + c : ℕ) : ℤ) = ((j + s : ℕ) : ℤ) + b := by
    simp only [Nat.cast_add, hc, add_assoc]
  exact ⟨j + s, j + c, hq ▸ hjB, hq ▸ hjSix, hq ▸ hChen, hImage, hPrime⟩

#print axioms compression_loses_primality
#print axioms signed_compression_loses_primality

end Chen39AffineCompression
