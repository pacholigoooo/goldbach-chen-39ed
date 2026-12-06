import Conjectures.TwinPrimes.CofactorTwoLinearSieve

namespace Chen39Third

open Filter Finset
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux
open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337
open scoped Classical

def UpperTwinTail (L Z : ℕ) : Finset ℕ :=
  (Ioc L Z).filter (fun p => p.Prime ∧ (p - 2).Prime)

-- The accepted cofactor residue count has a separate r ≥ 2 premise to
-- justify natural subtraction. At r = 1 it suffices to start at Y ≥ 2.
private theorem twin_rem_le (Y P d : ℕ) [NeZero d]
    (hY : 2 ≤ Y) (hP : Squarefree P) (hd : Squarefree d) :
    |(cofactorSieve Y 1 P hP).rem d| ≤ goldbachSieveRootCount 2 d := by
  have hI : Ioc Y (2 * Y) = Ico (Y + 1) (Y + 1 + Y) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  have hfilt : (Ioc Y (2 * Y)).filter (fun s => d ∣ s * (1 * s - 2)) =
      (Ico (Y + 1) (Y + 1 + Y)).filter
        (fun s : ℕ => (s : ZMod d) * ((1 : ZMod d) * (s : ZMod d) - 2) = 0) := by
    rw [← hI]
    apply filter_congr
    intro s hs
    have h2 : 2 ≤ 1 * s := by
      have := (mem_Ioc.mp hs).1
      omega
    simpa only [Nat.cast_one, Nat.cast_ofNat] using cof_dvd_iff_zmod 2 1 d s h2
  have hc : cofRootCount 2 1 d = goldbachSieveRootCount 2 d := by
    simpa using cofRootCount_two_eq 1 d (by decide : Odd (1 : ℕ)) hd
  have h := zmod_predicate_Ico_discrepancy d
    (fun x : ZMod d => x * ((1 : ZMod d) * x - 2) = 0) (Y + 1) Y
  rw [cofactorSieve_rem, hfilt]
  have hRoot : ((Finset.univ.filter
      (fun x : ZMod d => x * ((1 : ZMod d) * x - 2) = 0)).card : ℕ) =
      goldbachSieveRootCount 2 d := by
    rw [← hc, cofRootCount_eq_filter_card]
    norm_num
  rw [hRoot] at h
  simpa only [Nat.mul_one, Nat.one_mul, goldbachSieveDensity_apply, div_mul_eq_mul_div,
    mul_div_assoc, mul_comm] using h

private theorem twin_sifted_upper (Y y : ℕ) (hY : 2 ≤ Y) (hy : 2 ≤ y)
    (hCut : y ≤ Y) :
    ((UpperTwinTail Y (2 * Y)).card : ℝ) ≤
      (Y : ℝ) / GoldbachSelberg.denominator 2 (primorial y) (y ^ 8) +
      ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log (y ^ 8 : ℕ)) ^ 4 + 2 * (y : ℝ) := by
  let P := primorial y
  have hP : Squarefree P := squarefree_primorial y
  let S := cofactorSieve Y 1 P hP
  have hRem (a : ℕ) (ha : a ∈ P.divisors) (b : ℕ) (hb : b ∈ P.divisors) :
      |S.rem (Nat.lcm a b)| ≤
        (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ b.primeFactors.card := by
    let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
    let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
    let : NeZero (Nat.lcm a b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    have haD := Nat.dvd_of_mem_divisors ha
    have hbD := Nat.dvd_of_mem_divisors hb
    have ha2 := goldbachSieveRootCount_le_two_pow 2 a (hP.squarefree_of_dvd haD)
    have hb2 := goldbachSieveRootCount_le_two_pow 2 b (hP.squarefree_of_dvd hbD)
    calc
      _ ≤ (goldbachSieveRootCount 2 (Nat.lcm a b) : ℝ) :=
        twin_rem_le Y P _ hY hP (hP.squarefree_of_dvd (Nat.lcm_dvd haD hbD))
      _ ≤ (goldbachSieveRootCount 2 a : ℝ) * goldbachSieveRootCount 2 b := by
        exact_mod_cast goldbachSieveRootCount_lcm_le 2 a b
      _ ≤ _ := by exact_mod_cast Nat.mul_le_mul ha2 hb2
  have hz : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hS := SelbergOptimal.siftedSum_le_log_error S hz hRem
  dsimp only [S] at hS
  rw [cofactorSieve_siftedSum, cofactorSieve_totalMass, cof_normalizer] at hS
  simp only [Nat.one_mul, Nat.mul_one] at hS
  let sifted := (Ioc Y (2 * Y)).filter (fun s => P.Coprime (s * (s - 2)))
  have hSub : UpperTwinTail Y (2 * Y) ⊆ sifted ∪ Icc (Y + 1) (Y + 2) := by
    intro s hs
    obtain ⟨hsI, hsP, hsQ⟩ := mem_filter.mp hs
    have hsY : Y < s := (mem_Ioc.mp hsI).1
    by_cases hn : s ≤ Y + 2
    · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, hn⟩)
    have hNotDvd (p : ℕ) (hp : p.Prime) (hpy : y < p) : ¬ p ∣ P := by
      intro hd
      have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, primorial_ne_zero y⟩
      change p ∈ (primorial y).primeFactors at hm
      rw [primeFactors_primorial] at hm
      exact (not_le_of_gt hpy) (Nat.mem_primesLE.mp hm).1
    have hsC := hsP.coprime_iff_not_dvd.mpr (hNotDvd s hsP (hCut.trans_lt hsY))
    have hQY : y < s - 2 := by omega
    have hqC := hsQ.coprime_iff_not_dvd.mpr (hNotDvd (s - 2) hsQ hQY)
    exact mem_union_left _ (mem_filter.mpr ⟨hsI, hsC.symm.mul_right hqC.symm⟩)
  have hCard : ((UpperTwinTail Y (2 * Y)).card : ℝ) ≤ (sifted.card : ℝ) + 2 := by
    have h := (card_le_card hSub).trans (card_union_le _ _)
    have hTwo : (Icc (Y + 1) (Y + 2)).card = 2 := by
      rw [Nat.card_Icc]
      omega
    rw [hTwo] at h
    exact_mod_cast h
  have hTwo : (2 : ℝ) ≤ 2 * (y : ℝ) := by exact_mod_cast (show 2 ≤ 2 * y by omega)
  calc
    _ ≤ (sifted.card : ℝ) + 2 := hCard
    _ ≤ _ := add_le_add hS hTwo

/-- The dyadic upper bound for actual twin primes. The count records the
larger prime so the two sieve forms are s and s - 2. -/
theorem upper_twin_dyadic :
    ∀ᶠ Y : ℕ in atTop,
      ((UpperTwinTail Y (2 * Y)).card : ℝ) * (Real.log (Y : ℝ)) ^ 2 ≤ 4114 * Y := by
  filter_upwards [CentralSelberg.scales2, eventually_ge_atTop (2 : ℕ)] with Y hY hY2
  obtain ⟨y, hy, hyY, hLog, hErr⟩ := hY
  let D := GoldbachSelberg.denominator 2 (primorial y) (y ^ 8)
  have hSing : CentralSelberg.singular 2 = 1 := by
    unfold CentralSelberg.singular
    have hEmpty : (2 : ℕ).primeFactors.filter (fun p => 2 < p) = ∅ := by
      ext p
      simp only [mem_filter, notMem_empty, iff_false]
      rintro ⟨hp, hp₂⟩
      exact (not_le_of_gt hp₂) (Nat.le_of_mem_primeFactors hp)
    rw [hEmpty, prod_empty]
  have hEu := CentralSelberg.euler_mass 2 y (dvd_refl 2) (by norm_num)
  change _ ≤ 2 * CentralSelberg.singular 2 * CentralSelberg.mass 2 y at hEu
  have hCut : CentralSelberg.mass 2 y ≤ 2 * D :=
    CentralSelberg.retained 2 y (dvd_refl 2) hy
  rw [hSing, mul_one] at hEu
  have hDen : (Real.log ((y : ℝ) + 1)) ^ 2 ≤ 4 * D := by linarith only [hEu, hCut]
  have hD : 0 < D := GoldbachSelberg.denominator_pos 2 (primorial y) (dvd_refl 2)
    (squarefree_primorial y) (Nat.one_le_pow _ _ (by omega))
  have hSq := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))) hLog 2
  have hLogD : (Real.log (Y : ℝ)) ^ 2 ≤ 4096 * D := by
    nlinarith only [hSq, hDen]
  have hFirst : ((Y : ℝ) / D) * (Real.log (Y : ℝ)) ^ 2 ≤ 4096 * (Y : ℝ) := by
    calc
      _ ≤ ((Y : ℝ) / D) * (4096 * D) :=
        mul_le_mul_of_nonneg_left hLogD (div_nonneg (Nat.cast_nonneg Y) hD.le)
      _ = _ := by field_simp
  have hT := mul_le_mul_of_nonneg_right (twin_sifted_upper Y y hY2 hy hyY)
    (sq_nonneg (Real.log (Y : ℝ)))
  change _ ≤ ((Y : ℝ) / D + _ + _) * _ at hT
  rw [add_assoc, add_mul] at hT
  exact hT.trans (by linarith only [hFirst, hErr])

end Chen39Third
