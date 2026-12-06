import ChenResidueTransfer

namespace ChenFiveBarrier

open Filter

/-- A power saving for mod-five mismatches on the original right-hand window. -/
def FiveMismatchPowerSaving : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
    ((ChenResidueTransfer.mismatch X 5).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

private theorem matched_in_progression (h : FiveMismatchPowerSaving)
    {a L : ℕ} (ha : 0 < a) (haL : a < L) (haThirty : a % 30 = 16) (hLThirty : 30 ∣ L) :
    ∃ k : ℕ, 0 < k ∧ ChenResidueTransfer.Matched 5 (a + L * k) := by
  classical
  by_contra hNone
  obtain ⟨δ, C, hδ, _, _, T, hWindowBound⟩ := h
  let K : ℝ := C * (2 * (L : ℝ)) ^ (1 - δ)
  have hPower : ∀ᶠ u : ℕ in atTop, K < (u : ℝ) ^ δ :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop K)
  obtain ⟨U, hU⟩ := eventually_atTop.mp hPower
  let M := max (max U T) 1
  have hUM : U ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hTM : T ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM : 0 < M := (by decide : 0 < 1).trans_le (le_max_right _ _)
  have hL : 0 < L := ha.trans haL
  let X := 2 * (L * M)
  let target (j : ℕ) := L * (3 * M + j) + a
  have hMLe : M ≤ L * M := by
    simpa using Nat.mul_le_mul_right M (show 1 ≤ L by omega)
  have hXT : T ≤ X := by dsimp [X]; omega
  have hHalf : X + X / 2 = 3 * (L * M) := by dsimp [X]; omega
  have hCard : (M : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
    refine le_trans ?_ (hWindowBound X hXT)
    apply Nat.cast_le.mpr
    rw [← Finset.card_range M]
    apply Finset.card_le_card_of_injOn target
    · intro j hj
      have hjM := Finset.mem_range.mp hj
      have hStep : L * j + L ≤ L * M := by
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left L (by omega)
      have hTarget : target j = 3 * (L * M) + L * j + a := by dsimp [target]; ring
      have hMember : target j ∈ Finset.Icc (X + X / 2 + 1) (2 * X) := by
        rw [Finset.mem_Icc, hTarget, hHalf]
        dsimp [X]
        omega
      have hForm : target j = a + L * (3 * M + j) := by dsimp [target]; ring
      have hMultiple : 30 ∣ L * (3 * M + j) := hLThirty.trans (dvd_mul_right _ _)
      have hThirty : target j % 30 = 16 := by
        rw [hForm, Nat.add_mod, haThirty, Nat.mod_eq_zero_of_dvd hMultiple]
      have hSix : target j % 6 = 4 := by
        simpa [hThirty] using (Nat.mod_mod_of_dvd (target j) (by decide : 6 ∣ 30)).symm
      have hMiss : ¬ ChenResidueTransfer.Matched 5 (target j) := fun hm =>
        hNone ⟨3 * M + j, by omega, hForm ▸ hm⟩
      change target j ∈ ChenResidueTransfer.mismatch X 5
      rw [ChenResidueTransfer.mismatch, Finset.mem_filter]
      exact ⟨hMember, hSix, hMiss⟩
    · intro i _ j _ hEq
      dsimp [target] at hEq
      have hIJ := Nat.eq_of_mul_eq_mul_left hL (Nat.add_right_cancel hEq)
      omega
  have hXReal : (X : ℝ) = (2 * (L : ℝ)) * (M : ℝ) := by
    simp [X, Nat.cast_mul, mul_assoc]
  rw [hXReal, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at hCard
  change (M : ℝ) ≤ K * (M : ℝ) ^ (1 - δ) at hCard
  have hMReal : (0 : ℝ) < M := by exact_mod_cast hM
  have hStrict := mul_lt_mul_of_pos_right (hU M hUM) (Real.rpow_pos_of_pos hMReal (1 - δ))
  rw [← Real.rpow_add hMReal, show δ + (1 - δ) = (1 : ℝ) by ring, Real.rpow_one] at hStrict
  exact (not_lt_of_ge hCard) hStrict

private theorem prime_summands_large {B a F k p q : ℕ}
    (ha : B + 2 ≤ a) (haF : a ≤ F) (hk : 0 < k)
    (hp : p.Prime) (hq : q.Prime) (hSum : p + q = a + F.factorial * k) :
    B < p ∧ B < q := by
  have hFactorial : 0 < F.factorial * k := Nat.mul_pos (Nat.factorial_pos F) hk
  have large {u v : ℕ} (hv : v.Prime) (hUV : u + v = a + F.factorial * k) : B < u := by
    by_contra! hSmall
    have hDivisor : 1 < a - u := by omega
    have hDvd : a - u ∣ F.factorial * k :=
      (Nat.dvd_factorial (by omega : 0 < a - u) ((Nat.sub_le a u).trans haF)).trans
        (dvd_mul_right _ _)
    have hV : v = (a - u) + F.factorial * k := by omega
    have hDiv : a - u ∣ v := by
      rw [hV]
      exact dvd_add (dvd_refl _) hDvd
    rcases hv.eq_one_or_self_of_dvd (a - u) hDiv with hOne | hSelf <;> omega
  exact ⟨large hq hSum, large hp (by simpa [Nat.add_comm] using hSum)⟩

private theorem prime_mod_five_nonzero {t : ℕ} (ht : t.Prime) (hFive : 5 < t) : t % 5 ≠ 0 := by
  intro hZero
  have hDiv : 5 ∣ t := Nat.dvd_of_mod_eq_zero hZero
  rcases ht.eq_one_or_self_of_dvd 5 hDiv with hOne | hSelf <;> omega

private theorem prime_cofactor_of_chen {t : ℕ} (ht : ChenResidueTransfer.Chen t)
    (hLarge : 5 < t) (hResidue : t % 5 = 3) : 5 ∣ t + 2 ∧ ((t + 2) / 5).Prime := by
  have hDiv : 5 ∣ t + 2 := by omega
  refine ⟨hDiv, ?_⟩
  let u := (t + 2) / 5
  have hMul : 5 * u = t + 2 := Nat.mul_div_cancel' hDiv
  have hu : 1 < u := by omega
  have hLength := (Nat.perm_primeFactorsList_mul (a := 5) (b := u)
    (by decide) (by omega)).length_eq
  rw [hMul, Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at hLength
  have hAdd : (t + 2).primeFactorsList.length = 1 + u.primeFactorsList.length := by
    simpa only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] using hLength
  have hProd := Nat.prod_primeFactorsList (n := u) (by omega)
  have hNeNil : u.primeFactorsList ≠ [] := by
    intro hNil
    simp only [hNil, List.prod_nil] at hProd
    omega
  have hLenPos : 0 < u.primeFactorsList.length := List.length_pos_iff.mpr hNeNil
  have hLen : u.primeFactorsList.length = 1 := by
    have := ht.2
    omega
  obtain ⟨f, hf⟩ := List.length_eq_one_iff.mp hLen
  have hPrime : f.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hf]; simp)
  have hEq : f = u := by simpa only [hf, List.prod_cons, List.prod_nil, mul_one] using hProd
  change u.Prime
  exact hEq ▸ hPrime

/-- Mod-five matching with power-sparse exceptions would give unbounded prime/cofactor pairs. -/
theorem unbounded_five_cofactor_primes_of_power_saving (h : FiveMismatchPowerSaving) (B : ℕ) :
    ∃ t : ℕ, B < t ∧ t.Prime ∧ 5 ∣ t + 2 ∧ ((t + 2) / 5).Prime := by
  let b := max B 5
  let a := 30 * (b + 1) + 16
  let L := (a + 6).factorial
  have hB : B ≤ b := le_max_left _ _
  have hFive : 5 ≤ b := le_max_right _ _
  have haB : b + 2 ≤ a := by dsimp [a]; omega
  have ha : 0 < a := by omega
  have hL : a + 6 ≤ L := Nat.self_le_factorial (a + 6)
  have haL : a < L := by omega
  have hLThirty : 30 ∣ L := Nat.dvd_factorial (by decide) (by dsimp [a]; omega)
  have haThirty : a % 30 = 16 := by dsimp [a]; omega
  obtain ⟨k, hk, p, q, r, s, hp, hq, hr, hs, hpq, hrs, hMatch⟩ :=
    matched_in_progression h ha haL haThirty hLThirty
  obtain ⟨hpB, hqB⟩ := prime_summands_large haB (show a ≤ a + 6 by omega) hk hp.1 hq.1 hpq
  have hrs' : r + s = (a + 6) + L * k := by omega
  obtain ⟨_, hsB⟩ := prime_summands_large (show b + 2 ≤ a + 6 by omega)
    (le_refl (a + 6)) hk hr.1 hs.1 hrs'
  have hpNZ := prime_mod_five_nonzero hp.1 (hFive.trans_lt hpB)
  have hqNZ := prime_mod_five_nonzero hq.1 (hFive.trans_lt hqB)
  have hsNZ := prime_mod_five_nonzero hs.1 (hFive.trans_lt hsB)
  have hLFive : 5 ∣ L := (by decide : 5 ∣ 30).trans hLThirty
  have hLkFive : (L * k) % 5 = 0 := Nat.mod_eq_zero_of_dvd (hLFive.trans (dvd_mul_right _ _))
  have haFive : a % 5 = 1 := by dsimp [a]; omega
  have hResidue : p % 5 = 3 ∨ s % 5 = 3 := by omega
  rcases hResidue with hP | hS
  · exact ⟨p, hB.trans_lt hpB, hp.1, prime_cofactor_of_chen hp (hFive.trans_lt hpB) hP⟩
  · exact ⟨s, hB.trans_lt hsB, hs.1, prime_cofactor_of_chen hs (hFive.trans_lt hsB) hS⟩

/-- The same hypothesis forces two genuine prime values of the forms `u` and `5*u-2`. -/
theorem unbounded_linear_prime_pair_of_power_saving (h : FiveMismatchPowerSaving) (B : ℕ) :
    ∃ u : ℕ, B < u ∧ u.Prime ∧ (5 * u - 2).Prime := by
  obtain ⟨t, ht, hPrime, hDiv, hUPrime⟩ := unbounded_five_cofactor_primes_of_power_saving h (5 * B)
  have hMul := Nat.mul_div_cancel' hDiv
  refine ⟨(t + 2) / 5, by omega, hUPrime, ?_⟩
  have hEq : 5 * ((t + 2) / 5) - 2 = t := by omega
  exact hEq.symm ▸ hPrime

end ChenFiveBarrier
