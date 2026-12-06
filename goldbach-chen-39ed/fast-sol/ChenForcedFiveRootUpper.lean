import ChenSixUpper39
import ChenSquareTailSlice

namespace ChenForcedFiveRootUpper

open Finset ChenSquareSample.RoughModel ChenSquareSample.BrunCut ChenSquareSample.WindowModel
open ChenQuadBrunOverlap
open scoped Classical

open private ChenSquareSample.RoughModel.admissible ChenSquareSample.RoughModel.primes_eq
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def fifthCollision (n : ℕ) : ℕ := 30 * (n + 8) * (n + 10)

def fiveRoots (n p : ℕ) : Finset (ZMod p) :=
  if p ∣ 30 then ∅ else insert (-8) (forbidden n p)

noncomputable def cofactorPrimeSlice (n w : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun q =>
    Clean w q ∧ Clean w (q + 2) ∧ Clean w (n - q) ∧ Clean w (n - q + 2) ∧
      5 ∣ q + 8 ∧ ((q + 8) / 5).Prime ∧ w < (q + 8) / 5

private theorem large_of_not_dvd_thirty {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ 30) : 7 ≤ p := by
  have hlo := hp.two_le
  by_contra! hhi
  interval_cases p <;> first | exact h (by decide) | norm_num at hp

private theorem five_local (n p : ℕ) (hp : p.Prime) :
    (fiveRoots n p).card ≤ 6 ∧ localMass (fiveRoots n) p ≤ 4 / 5 := by
  by_cases h : p ∣ 30
  · norm_num [fiveRoots, localMass, h]
  have hCard : (fiveRoots n p).card ≤ 5 := by
    rw [fiveRoots, ite_eq_right h]
    apply (card_insert_le _ _).trans
    unfold forbidden
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right ((card_insert_le _ _).trans _) 1
    apply Nat.add_le_add_right ((card_insert_le _ _).trans _) 1
    simp
  have hP : (7 : ℝ) ≤ p := Nat.cast_le.mpr (large_of_not_dvd_thirty hp h)
  have hR : ((fiveRoots n p).card : ℝ) ≤ 5 := Nat.cast_le.mpr hCard
  have hPos : 0 < (p : ℝ) := by linarith
  refine ⟨hCard.trans (by decide), ?_⟩
  unfold localMass
  exact (div_le_iff₀ hPos).mpr (by linarith)

private noncomputable def inverseFactor (p : ℕ) : ℝ := 1 + 1 / ((p : ℝ) - 1)

private theorem one_le_inverseFactor {p : ℕ} (hp : p.Prime) : 1 ≤ inverseFactor p := by
  have h : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
  unfold inverseFactor
  linarith only [one_div_nonneg.mpr (show 0 ≤ (p : ℝ) - 1 by linarith)]

private theorem inverseFactor_cancel {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p : ℝ)) * inverseFactor p = 1 := by
  have hP : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
  unfold inverseFactor
  field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

private theorem fifth_root_new {n p : ℕ} (hp : p.Prime) (hD : ¬ p ∣ fifthCollision n) :
    (-8 : ZMod p) ∉ forbidden n p := by
  have h30 : ¬ p ∣ 30 := fun h => hD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hSeven := large_of_not_dvd_thirty hp h30
  have h8 : ¬ p ∣ 8 := by
    intro h
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h)
    exact h30 (h2.trans (by decide))
  have h6 : ¬ p ∣ 6 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hn8 : ¬ p ∣ n + 8 := fun h => hD (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hn10 : ¬ p ∣ n + 10 := fun h => hD (dvd_mul_of_dvd_right h _)
  simp only [forbidden, mem_insert, mem_singleton]
  intro h
  rcases h with h | h | h | h
  · apply h8 ((ZMod.natCast_eq_zero_iff 8 p).mp ?_)
    linear_combination -h
  · apply h6 ((ZMod.natCast_eq_zero_iff 6 p).mp ?_)
    linear_combination -h
  · apply hn8 ((ZMod.natCast_eq_zero_iff (n + 8) p).mp ?_)
    push_cast
    linear_combination -h
  · apply hn10 ((ZMod.natCast_eq_zero_iff (n + 10) p).mp ?_)
    push_cast
    linear_combination -h

private theorem normalized_fifth (n p : ℕ) (hp : p.Prime) :
    (1 - localMass (fiveRoots n) p) * inverseFactor p ≤
      (if p ∣ 30 then 1 else 1 - localMass (forbidden n) p) *
        (if p ∣ fifthCollision n then inverseFactor p else 1) := by
  by_cases h30 : p ∣ 30
  · have hD : p ∣ fifthCollision n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h30 _) _
    simp [h30, hD, fiveRoots, localMass]
  have hInv : 0 ≤ inverseFactor p := zero_le_one.trans (one_le_inverseFactor hp)
  simp only [ite_eq_right h30]
  by_cases hD : p ∣ fifthCollision n
  · rw [ite_eq_left hD]
    apply mul_le_mul_of_nonneg_right _ hInv
    apply sub_le_sub_left _ _
    unfold localMass
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    apply Nat.cast_le.mpr
    rw [fiveRoots, ite_eq_right h30]
    exact card_le_card (subset_insert _ _)
  · rw [ite_eq_right hD, mul_one]
    have hMass : localMass (fiveRoots n) p = localMass (forbidden n) p + 1 / (p : ℝ) := by
      simp only [fiveRoots, ite_eq_right h30, localMass, card_insert_of_notMem (fifth_root_new hp hD),
        Nat.cast_add_one, add_div]
    have hCross : 0 ≤ localMass (forbidden n) p * (1 / (p : ℝ)) := by unfold localMass; positivity
    calc
      _ ≤ ((1 - localMass (forbidden n) p) * (1 - 1 / (p : ℝ))) * inverseFactor p :=
        mul_le_mul_of_nonneg_right (by rw [hMass]; nlinarith only [hCross]) hInv
      _ = _ := by rw [mul_assoc, inverseFactor_cancel hp, mul_one]

/-- The fifth form costs one more logarithm. Its extra collision primes divide
`30*(n+8)*(n+10)`. The factor at 5 is omitted for the cofactor row. -/
theorem five_density_le {n w : ℕ} (hn : n % 6 = 4) (hw : 2 ≤ w) :
    density (fiveRoots n) w ≤
      1024 * quadPenalty (n + 2) * primeProduct (fifthCollision n).primeFactors /
        Real.log ((w : ℝ) + 1) ^ 5 := by
  let P := w.primesLE
  let D := fifthCollision n
  let L := Real.log ((w : ℝ) + 1)
  have hD0 : D ≠ 0 := by dsimp [D, fifthCollision]; positivity
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < w + 1 by omega))
  have hSub : P.filter (· ∣ D) ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨hP, hDiv⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hP, hDiv, hD0⟩
  have hPen : (∏ p ∈ P.filter (· ∣ D), inverseFactor p) ≤ primeProduct D.primeFactors := by
    unfold primeProduct
    exact prod_le_prod_of_subset_of_one_le₀ hSub
      (fun _ hp => zero_le_one.trans (one_le_inverseFactor (Nat.prime_of_mem_primeFactors (hSub hp))))
      (fun _ hp _ => one_le_inverseFactor (Nat.prime_of_mem_primeFactors hp))
  have h₀ : 0 ≤ density (fiveRoots n) w := prod_nonneg fun p hp =>
    by linarith only [(five_local n p (Nat.prime_of_mem_primesLE hp)).2]
  have hMain : (∏ p ∈ P.filter (fun p => ¬p ∣ 30), (1 - localMass (forbidden n) p)) ≤
      density (forbidden n) w * 512 := by
    have h := density_omit (forbidden n) w (d := 30) (by decide)
      (fun _ hp => (ChenSquareSample.RoughModel.admissible hn _ hp).2)
    simpa only [show (30 : ℕ).divisors.card = 8 by decide, Nat.cast_ofNat,
      show (8 : ℝ) ^ 3 = 512 by norm_num] using h
  have hF : (∏ p ∈ P, if p ∣ 30 then 1 else 1 - localMass (forbidden n) p) =
      ∏ p ∈ P.filter (fun p => ¬p ∣ 30), (1 - localMass (forbidden n) p) := by
    rw [prod_filter]
    exact prod_congr rfl fun p _ => by by_cases h : p ∣ 30 <;> simp [h]
  have hNorm := prod_le_prod₀ (s := P)
    (f := fun p => (1 - localMass (fiveRoots n) p) * inverseFactor p)
    (g := fun p => (if p ∣ 30 then 1 else 1 - localMass (forbidden n) p) *
      (if p ∣ D then inverseFactor p else 1))
    (fun p hp => by
      have hpr := Nat.prime_of_mem_primesLE hp
      exact mul_nonneg (by linarith only [(five_local n p hpr).2])
        (zero_le_one.trans (one_le_inverseFactor hpr)))
    (fun p hp => normalized_fifth n p (Nat.prime_of_mem_primesLE hp))
  rw [prod_mul_distrib, prod_mul_distrib, hF, ← prod_filter] at hNorm
  have hPart : 0 ≤ ∏ p ∈ P.filter (fun p => ¬p ∣ 30), (1 - localMass (forbidden n) p) := by
    apply prod_nonneg
    intro p hp
    have h := (ChenSquareSample.RoughModel.admissible hn p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).2
    linarith
  have hPenNonneg : 0 ≤ primeProduct D.primeFactors :=
    zero_le_one.trans (product_one_le _ (fun _ => Nat.prime_of_mem_primeFactors))
  change density (fiveRoots n) w * primeProduct P ≤ _ at hNorm
  change _ ≤ 1024 * quadPenalty (n + 2) * primeProduct D.primeFactors / L ^ 5
  rw [show L ^ 5 = L ^ 4 * L by ring, ← div_div]
  apply (le_div_iff₀ hL).mpr
  calc
    _ ≤ density (fiveRoots n) w * primeProduct P := mul_le_mul_of_nonneg_left (log_le_prime_product w) h₀
    _ ≤ _ := hNorm
    _ ≤ (∏ p ∈ P.filter (fun p => ¬p ∣ 30), (1 - localMass (forbidden n) p)) *
        primeProduct D.primeFactors := mul_le_mul_of_nonneg_left hPen hPart
    _ ≤ (density (forbidden n) w * 512) * primeProduct D.primeFactors :=
      mul_le_mul_of_nonneg_right hMain hPenNonneg
    _ ≤ ((2 * quadPenalty (n + 2) / L ^ 4) * 512) * primeProduct D.primeFactors :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ChenSquareTailSlice.forbidden_density_le hn hw) (by norm_num)) hPenNonneg
    _ = _ := by ring

private theorem cofactor_sub_sifted (n w : ℕ) : cofactorPrimeSlice n w ⊆ sifted (fiveRoots n) w 0 n := by
  intro q hq
  obtain ⟨hqRange, h0, h2, hP, hP2, h5, hU, hwU⟩ := mem_filter.mp hq
  have hqn := Nat.lt_succ_iff.mp (mem_range.mp hqRange)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hqn⟩, ?_⟩
  intro p hp hBad
  rw [ChenSquareSample.RoughModel.primes_eq] at hp
  obtain ⟨hpw, hpPrime⟩ := Nat.mem_primesLE.mp hp
  by_cases h30 : p ∣ 30
  · simp only [fiveRoots, ite_eq_left h30, notMem_empty] at hBad
  simp only [fiveRoots, ite_eq_right h30, mem_insert] at hBad
  rcases hBad with he | he
  · have hDiv : p ∣ q + 8 := (ZMod.natCast_eq_zero_iff (q + 8) p).mp (by push_cast; linear_combination he)
    rw [← Nat.mul_div_cancel' h5] at hDiv
    have hDivU := hpPrime.dvd_mul.mp hDiv |>.resolve_left (fun h => h30 (h.trans (by decide : 5 ∣ 30)))
    exact (hU.eq_one_or_self_of_dvd p hDivU).elim (fun h => hpPrime.ne_one h) (by omega)
  · simp only [forbidden, mem_insert, mem_singleton] at he
    rcases he with he | he | he | he
    · exact h0 p hp ((ZMod.natCast_eq_zero_iff q p).mp he)
    · exact h2 p hp ((ZMod.natCast_eq_zero_iff (q + 2) p).mp (by push_cast; linear_combination he))
    · exact hP p hp ((ZMod.natCast_eq_zero_iff (n - q) p).mp (by rw [Nat.cast_sub hqn]; linear_combination -he))
    · exact hP2 p hp ((ZMod.natCast_eq_zero_iff (n - q + 2) p).mp (by
        rw [Nat.cast_add, Nat.cast_sub hqn]; linear_combination -he))

/-- A uniform capacity bound for the genuine prime cofactor on the forced row. -/
theorem cofactor_prime_slice_card_le {n w : ℕ} (hn : n % 6 = 4) (hw : 2 ≤ w) :
    ((cofactorPrimeSlice n w).card : ℝ) ≤
      4096 * ((n : ℝ) + 1) * quadPenalty (n + 2) * primeProduct (fifthCollision n).primeFactors /
        Real.log ((w : ℝ) + 1) ^ 5 + (w : ℝ) ^ 4128 := by
  have hSieve := ChenSixUpper39.interval_upper_zero_six (fiveRoots n) w n (five_local n)
  rw [Nat.cast_pow, ← pow_mul, show 8 * (256 + 2) * 2 = 4128 by decide] at hSieve
  refine ((Nat.cast_le.mpr (card_le_card (cofactor_sub_sifted n w))).trans hSieve).trans ?_
  calc
    _ ≤ 4 * ((n : ℝ) + 1) *
        (1024 * quadPenalty (n + 2) * primeProduct (fifthCollision n).primeFactors /
          Real.log ((w : ℝ) + 1) ^ 5) + (w : ℝ) ^ 4128 :=
      add_le_add (mul_le_mul_of_nonneg_left (five_density_le hn hw) (by positivity)) le_rfl
    _ = _ := by ring

end ChenForcedFiveRootUpper
