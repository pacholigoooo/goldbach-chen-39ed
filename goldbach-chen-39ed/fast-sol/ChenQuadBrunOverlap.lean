import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-!
# A uniform four-form Brun bound for intersections of translated Chen supports

All dependence on the positive shift `h`, a multiple of six, appears in the
explicit Euler factors of the finitely many primes dividing `6*h*(h-2)*(h+2)`.
-/

namespace ChenQuadBrunOverlap

open Finset Filter
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel ChenSquareSample.BrunCut
open scoped Classical Topology

/-- An integer whose prime factors are precisely the possible collision primes. -/
def quadBadProduct (h : ℕ) : ℕ := 6 * h * (h - 2) * (h + 2)

/-- The multiplicative cost of the exceptional prime divisors of the shift. -/
noncomputable def quadPenalty (h : ℕ) : ℝ :=
  (∏ ℓ ∈ (quadBadProduct h).primeFactors, (1 - (ℓ : ℝ)⁻¹)⁻¹) ^ 2

/-- Points of the dyadic block whose four forms pass the same cutoff. -/
noncomputable def cleanQuad (X w h : ℕ) : Finset ℕ :=
  (Ioc X (2 * X)).filter fun p =>
    Clean w p ∧ Clean w (p + 2) ∧ Clean w (p + h) ∧ Clean w (p + h + 2)

/-- The four forms with no prime divisor at most `X^α`. -/
noncomputable def roughQuad (X : ℕ) (α : ℝ) (h : ℕ) : Finset ℕ :=
  (Ioc X (2 * X)).filter fun p =>
    ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℝ) ≤ (X : ℝ) ^ α →
      ¬ℓ ∣ p ∧ ¬ℓ ∣ (p + 2) ∧ ¬ℓ ∣ (p + h) ∧ ¬ℓ ∣ (p + h + 2)

/-- The forbidden residue classes for the four translated forms. -/
def quadRoots (h ℓ : ℕ) : Finset (ZMod ℓ) := {0, -2, -(h : ZMod ℓ), -((h + 2 : ℕ) : ZMod ℓ)}

theorem quadBadProduct_pos {h : ℕ} (hh : 0 < h) (h6 : 6 ∣ h) : 0 < quadBadProduct h := by
  have hSix := Nat.le_of_dvd hh h6
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hh) (by omega)) (by omega)

private noncomputable def inverseLocal (ℓ : ℕ) : ℝ := (1 - (ℓ : ℝ)⁻¹)⁻¹

private theorem one_sub_inv_pos {ℓ : ℕ} (hℓ : ℓ.Prime) : 0 < 1 - (ℓ : ℝ)⁻¹ := by
  have hTwo : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  apply sub_pos.mpr
  rw [← one_div]
  exact (div_lt_one (by linarith : (0 : ℝ) < ℓ)).mpr (by linarith)

private theorem one_le_inverseLocal {ℓ : ℕ} (hℓ : ℓ.Prime) : 1 ≤ inverseLocal ℓ := by
  exact (one_le_inv₀ (one_sub_inv_pos hℓ)).mpr (sub_le_self _ (by positivity))

private theorem inverseLocal_eq {ℓ : ℕ} (hℓ : ℓ.Prime) :
    inverseLocal ℓ = 1 + 1 / ((ℓ : ℝ) - 1) := by
  have hTwo : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hp : 0 < (ℓ : ℝ) := by linarith
  have hShift : 0 < (ℓ : ℝ) - 1 := by linarith
  rw [inverseLocal, ← one_div (1 - (ℓ : ℝ)⁻¹)]
  symm
  apply (eq_div_iff (one_sub_inv_pos hℓ).ne').mpr
  field_simp [hp.ne', hShift.ne']
  ring

theorem one_le_quadPenalty (h : ℕ) : 1 ≤ quadPenalty h := by
  unfold quadPenalty
  apply one_le_pow₀
  exact one_le_prod₀ fun ℓ hℓ => one_le_inverseLocal (Nat.prime_of_mem_primeFactors hℓ)

/-- Outside the bad-prime divisors all four forbidden residues are distinct. -/
theorem quad_roots_card_four {h ℓ : ℕ} (hh : 2 ≤ h)
    (hGood : ¬ℓ ∣ quadBadProduct h) : (quadRoots h ℓ).card = 4 := by
  have hℓ2 : ¬ℓ ∣ 2 := fun hd => hGood
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_trans hd (by decide : 2 ∣ 6)) h) (h - 2)) (h + 2))
  have hℓh : ¬ℓ ∣ h := fun hd => hGood
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 6) (h - 2)) (h + 2))
  have hℓm : ¬ℓ ∣ h - 2 := fun hd => hGood
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd (6 * h)) (h + 2))
  have hℓp : ¬ℓ ∣ h + 2 := fun hd => hGood (dvd_mul_of_dvd_right hd (6 * h * (h - 2)))
  have h02 : (0 : ZMod ℓ) ≠ -2 := by
    intro he
    apply hℓ2 ((ZMod.natCast_eq_zero_iff 2 ℓ).mp ?_)
    linear_combination he
  have h0h : (0 : ZMod ℓ) ≠ -(h : ZMod ℓ) := by
    intro he
    apply hℓh ((ZMod.natCast_eq_zero_iff h ℓ).mp ?_)
    linear_combination he
  have h0p : (0 : ZMod ℓ) ≠ -((h + 2 : ℕ) : ZMod ℓ) := by
    intro he
    apply hℓp ((ZMod.natCast_eq_zero_iff (h + 2) ℓ).mp ?_)
    linear_combination he
  have h2h : (-2 : ZMod ℓ) ≠ -(h : ZMod ℓ) := by
    intro he
    apply hℓm ((ZMod.natCast_eq_zero_iff (h - 2) ℓ).mp ?_)
    rw [Nat.cast_sub hh]
    linear_combination he
  have h2p : (-2 : ZMod ℓ) ≠ -((h + 2 : ℕ) : ZMod ℓ) := by
    intro he
    apply hℓh ((ZMod.natCast_eq_zero_iff h ℓ).mp ?_)
    push_cast at he
    linear_combination he
  have hhp : -(h : ZMod ℓ) ≠ -((h + 2 : ℕ) : ZMod ℓ) := by
    intro he
    apply hℓ2 ((ZMod.natCast_eq_zero_iff 2 ℓ).mp ?_)
    push_cast at he
    linear_combination he
  have hOuter : (0 : ZMod ℓ) ∉ ({-2, -(h : ZMod ℓ), -((h + 2 : ℕ) : ZMod ℓ)} : Finset _) := by
    simpa only [mem_insert, mem_singleton, not_or] using And.intro h02 (And.intro h0h h0p)
  have hMiddle : (-2 : ZMod ℓ) ∉ ({-(h : ZMod ℓ), -((h + 2 : ℕ) : ZMod ℓ)} : Finset _) := by
    simpa only [mem_insert, mem_singleton, not_or] using And.intro h2h h2p
  have hInner : -(h : ZMod ℓ) ∉ ({-((h + 2 : ℕ) : ZMod ℓ)} : Finset _) := by
    simpa only [mem_singleton] using hhp
  rw [quadRoots, card_insert_of_notMem hOuter, card_insert_of_notMem hMiddle,
    card_insert_of_notMem hInner, card_singleton]

private theorem quad_roots_eq_pair_of_dvd {h ℓ : ℕ} (hd : ℓ ∣ h) :
    quadRoots h ℓ = ({0, -2} : Finset (ZMod ℓ)) := by
  have hz : (h : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff h ℓ).mpr hd
  rw [quadRoots, Nat.cast_add, hz, zero_add, neg_zero]
  ext u
  simp only [Nat.cast_ofNat, mem_insert, mem_singleton]
  tauto

private theorem roots_locally_admissible {h : ℕ} (h6 : 6 ∣ h) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (quadRoots h ℓ).card ≤ 4 ∧ localMass (quadRoots h) ℓ ≤ 4 / 5 := by
  have hCard : (quadRoots h ℓ).card ≤ 4 := card_le_four
  refine ⟨hCard, ?_⟩
  by_cases hFive : 5 ≤ ℓ
  · unfold localMass
    apply (div_le_iff₀ (Nat.cast_pos.mpr hℓ.pos)).mpr
    have hℓReal : (5 : ℝ) ≤ ℓ := Nat.cast_le.mpr hFive
    have hCardReal : ((quadRoots h ℓ).card : ℝ) ≤ 4 := by exact_mod_cast hCard
    linarith
  have hFour : ℓ ≠ 4 := fun he => (by decide : ¬ (4 : ℕ).Prime) (he ▸ hℓ)
  have hSmall : ℓ = 2 ∨ ℓ = 3 := by have := hℓ.two_le; omega
  have hDiv : ℓ ∣ 6 := hSmall.elim (fun he => he.symm ▸ (by decide : 2 ∣ 6))
    (fun he => he.symm ▸ (by decide : 3 ∣ 6))
  rw [localMass, quad_roots_eq_pair_of_dvd (dvd_trans hDiv h6)]
  rcases hSmall with rfl | rfl
  · norm_num [show ({0, -2} : Finset (ZMod 2)).card = 1 by decide]
  · norm_num [show ({0, -2} : Finset (ZMod 3)).card = 2 by decide]

private theorem two_le_quad_roots {h ℓ : ℕ} (hℓ : ℓ.Prime) (hTwo : ℓ ≠ 2) :
    2 ≤ (quadRoots h ℓ).card := by
  have hNe : (0 : ZMod ℓ) ≠ -2 := by
    intro he
    have hz : ((2 : ℕ) : ZMod ℓ) = 0 := by linear_combination he
    exact hTwo ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 ℓ).mp hz))
  have hCard : ({0, -2} : Finset (ZMod ℓ)).card = 2 := by
    rw [card_insert_of_notMem (by simpa only [mem_singleton] using hNe), card_singleton]
  have hSub : ({0, -2} : Finset (ZMod ℓ)) ⊆ quadRoots h ℓ := by
    intro x hx
    simp only [quadRoots, mem_insert, mem_singleton] at hx ⊢
    exact hx.elim Or.inl (fun he => Or.inr (Or.inl he))
  rw [← hCard]
  exact card_le_card hSub

private theorem normalized_factor_le {h : ℕ} (hh : 2 ≤ h) (h6 : 6 ∣ h) (ℓ : ℕ)
    (hℓ : ℓ.Prime) :
    (1 - localMass (quadRoots h) ℓ) * inverseLocal ℓ ^ 4 ≤
      (if ℓ = 2 then (2 : ℝ) else 1) * (if ℓ ∣ quadBadProduct h then inverseLocal ℓ ^ 2 else 1) := by
  by_cases hEq : ℓ = 2
  · subst ℓ
    have hDiv : 2 ∣ h := dvd_trans (by decide : 2 ∣ 6) h6
    have hBad : 2 ∣ quadBadProduct h :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (by decide : 2 ∣ 6) h) (h - 2)) (h + 2)
    rw [ite_eq_left rfl, ite_eq_left hBad, localMass, quad_roots_eq_pair_of_dvd hDiv]
    norm_num [inverseLocal, show ({0, -2} : Finset (ZMod 2)).card = 1 by decide]
  rw [ite_eq_right hEq, one_mul]
  have hInv : 0 ≤ inverseLocal ℓ := zero_le_one.trans (one_le_inverseLocal hℓ)
  have hCancel : (1 - (ℓ : ℝ)⁻¹) * inverseLocal ℓ = 1 := mul_inv_cancel₀ (one_sub_inv_pos hℓ).ne'
  by_cases hBad : ℓ ∣ quadBadProduct h
  · rw [ite_eq_left hBad]
    have hCard : (2 : ℝ) ≤ (quadRoots h ℓ).card := by exact_mod_cast two_le_quad_roots hℓ hEq (h := h)
    have hMass : 2 / (ℓ : ℝ) ≤ localMass (quadRoots h) ℓ :=
      div_le_div_of_nonneg_right hCard (Nat.cast_nonneg ℓ)
    have hSquare : 1 - localMass (quadRoots h) ℓ ≤ (1 - (ℓ : ℝ)⁻¹) ^ 2 := by
      refine (sub_le_sub_left hMass 1).trans ?_
      rw [div_eq_mul_inv]
      nlinarith only [sq_nonneg ((ℓ : ℝ)⁻¹)]
    calc
      _ ≤ (1 - (ℓ : ℝ)⁻¹) ^ 2 * inverseLocal ℓ ^ 4 :=
        mul_le_mul_of_nonneg_right hSquare (pow_nonneg hInv 4)
      _ = inverseLocal ℓ ^ 2 := by
        rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, ← mul_assoc, ← mul_pow, hCancel, one_pow, one_mul]
  rw [ite_eq_right hBad]
  have hFourth : 1 - localMass (quadRoots h) ℓ ≤ (1 - (ℓ : ℝ)⁻¹) ^ 4 := by
    let y : ℝ := (ℓ : ℝ)⁻¹
    have hNonneg := mul_nonneg (sq_nonneg y) (show 0 ≤ (y - 2) ^ 2 + 2 by positivity)
    rw [localMass, quad_roots_card_four hh hBad]
    change 1 - 4 / (ℓ : ℝ) ≤ (1 - y) ^ 4
    rw [div_eq_mul_inv]
    change 1 - 4 * y ≤ (1 - y) ^ 4
    nlinarith only [hNonneg]
  calc
    _ ≤ (1 - (ℓ : ℝ)⁻¹) ^ 4 * inverseLocal ℓ ^ 4 :=
      mul_le_mul_of_nonneg_right hFourth (pow_nonneg hInv 4)
    _ = 1 := by rw [← mul_pow, hCancel, one_pow]

/-- Four logarithms with the inverse-square product over the collision primes. -/
theorem quad_density_le {h : ℕ} (hh : 0 < h) (h6 : 6 ∣ h) (w : ℕ) (hw : 2 ≤ w) :
    density (quadRoots h) w ≤ 2 * quadPenalty h / (Real.log ((w : ℝ) + 1)) ^ 4 := by
  have hSix := Nat.le_of_dvd hh h6
  have hShift : 2 ≤ h := by omega
  have hBad : (w.primesLE.filter fun ℓ => ℓ ∣ quadBadProduct h) ⊆ (quadBadProduct h).primeFactors := by
    intro ℓ hℓ
    obtain ⟨hp, hd⟩ := mem_filter.mp hℓ
    exact (Nat.prime_of_mem_primesLE hp).mem_primeFactors hd (quadBadProduct_pos hh h6).ne'
  have hBadProd : (∏ ℓ ∈ w.primesLE.filter (fun ℓ => ℓ ∣ quadBadProduct h), inverseLocal ℓ ^ 2) ≤
      quadPenalty h := by
    unfold quadPenalty
    rw [← Finset.prod_pow]
    exact prod_le_prod_of_subset_of_one_le₀ hBad (fun ℓ hℓ => pow_nonneg
      (zero_le_one.trans (one_le_inverseLocal (Nat.prime_of_mem_primesLE (mem_filter.mp hℓ).1))) 2)
      (fun ℓ hℓ _ => one_le_pow₀ (one_le_inverseLocal (Nat.prime_of_mem_primeFactors hℓ)))
  have hTwo : (2 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, Nat.prime_two⟩
  have hTwoProd : (∏ ℓ ∈ w.primesLE, (if ℓ = 2 then (2 : ℝ) else 1)) = 2 := by
    rw [← insert_erase hTwo, prod_insert (notMem_erase _ _), ite_eq_left rfl]
    have hRest : (∏ ℓ ∈ w.primesLE.erase 2, (if ℓ = 2 then (2 : ℝ) else 1)) = 1 :=
      prod_eq_one fun ℓ hℓ => ite_eq_right (mem_erase.mp hℓ).1
    simp [hRest]
  have hProduct : (∏ ℓ ∈ w.primesLE, inverseLocal ℓ) = primeProduct w.primesLE :=
    prod_congr rfl fun ℓ hℓ => inverseLocal_eq (Nat.prime_of_mem_primesLE hℓ)
  have hLeft : (∏ ℓ ∈ w.primesLE, (1 - localMass (quadRoots h) ℓ) * inverseLocal ℓ ^ 4) =
      density (quadRoots h) w * primeProduct w.primesLE ^ 4 := by
    rw [density, prod_mul_distrib, Finset.prod_pow, hProduct]
  have hRight : (∏ ℓ ∈ w.primesLE, (if ℓ = 2 then (2 : ℝ) else 1) *
      (if ℓ ∣ quadBadProduct h then inverseLocal ℓ ^ 2 else 1)) =
      2 * (∏ ℓ ∈ w.primesLE.filter (fun ℓ => ℓ ∣ quadBadProduct h), inverseLocal ℓ ^ 2) := by
    rw [prod_mul_distrib, hTwoProd, Finset.prod_ite, prod_const_one, mul_one]
  have hProd := prod_le_prod₀ (s := w.primesLE)
    (f := fun ℓ => (1 - localMass (quadRoots h) ℓ) * inverseLocal ℓ ^ 4)
    (g := fun ℓ => (if ℓ = 2 then (2 : ℝ) else 1) *
      (if ℓ ∣ quadBadProduct h then inverseLocal ℓ ^ 2 else 1))
    (fun ℓ hℓ => by
      have hp := Nat.prime_of_mem_primesLE hℓ
      exact mul_nonneg (by linarith only [(roots_locally_admissible h6 ℓ hp).2])
        (pow_nonneg (zero_le_one.trans (one_le_inverseLocal hp)) 4))
    (fun ℓ hℓ => normalized_factor_le hShift h6 ℓ (Nat.prime_of_mem_primesLE hℓ))
  rw [hLeft, hRight] at hProd
  have hLog : 0 < Real.log ((w : ℝ) + 1) := Real.log_pos (by
    have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith)
  have hNonneg : 0 ≤ density (quadRoots h) w := prod_nonneg fun ℓ hℓ => by
    linarith only [(roots_locally_admissible h6 ℓ (Nat.prime_of_mem_primesLE hℓ)).2]
  apply (le_div_iff₀ (pow_pos hLog 4)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog.le (log_le_prime_product w) 4) hNonneg).trans
    (hProd.trans (mul_le_mul_of_nonneg_left hBadProd (by norm_num)))

private theorem primes_eq (w : ℕ) : FareyBrun.primes w = w.primesLE := by
  ext p
  simp only [FareyBrun.primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

/-- The uniform finite-interval upper sieve before choosing the cutoff. -/
theorem cleanQuad_card_le {h : ℕ} (h6 : 6 ∣ h) (X w : ℕ) (hw : 2 ≤ w) :
    ((cleanQuad X w h).card : ℝ) ≤
      4 * ((X : ℝ) + 1) * density (quadRoots h) w + (w : ℝ) ^ 2080 := by
  have hSub : cleanQuad X w h ⊆ sifted (quadRoots h) w X (2 * X) := by
    intro p hp
    obtain ⟨hpI, h0, h2, hD, hD₂⟩ := mem_filter.mp hp
    obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hpI
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hLo.le, hHi⟩, ?_⟩
    intro ℓ hℓ hBad
    rw [primes_eq] at hℓ
    simp only [quadRoots, mem_insert, mem_singleton] at hBad
    rcases hBad with he | he | he | he
    · exact h0 ℓ hℓ ((ZMod.natCast_eq_zero_iff p ℓ).mp he)
    · apply h2 ℓ hℓ ((ZMod.natCast_eq_zero_iff (p + 2) ℓ).mp ?_)
      push_cast
      linear_combination he
    · apply hD ℓ hℓ ((ZMod.natCast_eq_zero_iff (p + h) ℓ).mp ?_)
      push_cast
      linear_combination he
    · apply hD₂ ℓ hℓ ((ZMod.natCast_eq_zero_iff (p + h + 2) ℓ).mp ?_)
      push_cast at he ⊢
      linear_combination he
  refine (Nat.cast_le.mpr (card_le_card hSub)).trans ?_
  simpa only [show 2 * X - X + 1 = X + 1 by omega, Nat.cast_add_one, Nat.cast_pow,
    primes_eq, density, ← pow_mul, show 8 * (128 + 2) * 2 = 2080 by decide] using
    (interval_upper (quadRoots h) hw (lo := X) (hi := 2 * X) (by omega)
      (roots_locally_admissible h6))

private theorem eventually_rounding_le_log_four :
    ∀ᶠ X : ℕ in atTop, ∀ w : ℕ, w ≤ FareyBrun.cut (2 * X) 131072 →
      (w : ℝ) ^ 2080 ≤ (X : ℝ) / Real.log (X : ℝ) ^ 4 := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hSmall := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hCast.eventually hSmall] with X hX hPower w hCut
  have hXPos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  change ‖Real.log (X : ℝ) ^ (4 : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(X : ℝ) ^ (1 / 2 : ℝ)‖ at hPower
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hLog.le 4),
    Real.norm_of_nonneg (Real.rpow_nonneg hXPos.le _)] at hPower
  have hW : (w : ℝ) ≤ (((2 * X : ℕ) : ℝ)) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hCut).trans (Nat.floor_le (by positivity))
  have hBase : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
  have hBasePos := zero_lt_one.trans_le hBase
  have hRoot : (w : ℝ) ^ 2080 ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ (((2 * X : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
        refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hW _).trans ?_
        rw [← Real.rpow_mul_natCast hBasePos.le]
        exact Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
      _ ≤ _ := by
        push_cast
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hXPos.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
  apply (le_div_iff₀ (pow_pos hLog 4)).mpr
  calc
    _ ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (1 / 2 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hRoot hPower (by positivity) (by positivity)
    _ = (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ = X := by rw [← Real.rpow_add hXPos]; norm_num

private theorem eventually_card_cleanQuad_le_log_four_of_scale {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ w : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (2 * X) 131072 →
      ρ * Real.log (X : ℝ) ≤ Real.log ((w : ℝ) + 1) →
      ∀ h : ℕ, 0 < h → 6 ∣ h →
        ((cleanQuad X w h).card : ℝ) ≤ K * quadPenalty h * (X : ℝ) / Real.log (X : ℝ) ^ 4 := by
  refine ⟨16 / ρ ^ 4 + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_rounding_le_log_four]
    with X hX hRound w hw hCut hRough h hh h6
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hLog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hPenalty : 1 ≤ quadPenalty h := one_le_quadPenalty h
  have hB : 0 ≤ quadPenalty h := zero_le_one.trans hPenalty
  have hErr : (w : ℝ) ^ 2080 ≤ quadPenalty h * (X : ℝ) / Real.log (X : ℝ) ^ 4 := by
    refine (hRound w hCut).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact le_mul_of_one_le_left (Nat.cast_nonneg X) hPenalty
  have hDensity : density (quadRoots h) w ≤ 2 * quadPenalty h / (ρ * Real.log (X : ℝ)) ^ 4 := by
    refine (quad_density_le hh h6 w hw).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hB) (pow_pos (mul_pos hρ hLog) 4)
      (pow_le_pow_left₀ (mul_pos hρ hLog).le hRough 4)
  have hNonneg : 0 ≤ density (quadRoots h) w := prod_nonneg fun ℓ hℓ => by
    linarith only [(roots_locally_admissible h6 ℓ (Nat.prime_of_mem_primesLE hℓ)).2]
  have hSize : 4 * ((X : ℝ) + 1) ≤ 8 * (X : ℝ) := by linarith
  calc
    _ ≤ 4 * ((X : ℝ) + 1) * density (quadRoots h) w + (w : ℝ) ^ 2080 :=
      cleanQuad_card_le h6 X w hw
    _ ≤ 8 * (X : ℝ) * (2 * quadPenalty h / (ρ * Real.log (X : ℝ)) ^ 4) +
        quadPenalty h * (X : ℝ) / Real.log (X : ℝ) ^ 4 :=
      add_le_add (mul_le_mul hSize hDensity hNonneg (by positivity)) hErr
    _ = _ := by
      field_simp [hρ.ne', hLog.ne']
      norm_num

/-- The genuine Chen-block cutoff yields a bound uniform in all positive shifts divisible by six. -/
theorem eventually_card_cleanQuad_le_log_four_of_cut {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ w : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (2 * X) 131072 →
      ρ * Real.log (((3 * X : ℕ) : ℝ) + 3) ≤ Real.log (w : ℝ) →
      ∀ h : ℕ, 0 < h → 6 ∣ h →
        ((cleanQuad X w h).card : ℝ) ≤ K * quadPenalty h * (X : ℝ) / Real.log (X : ℝ) ^ 4 := by
  obtain ⟨K, hK, hBound⟩ := eventually_card_cleanQuad_le_log_four_of_scale hρ
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hBound] with X hX hXBound w hw hCut hRough
  have hXPos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLong : Real.log (X : ℝ) ≤ Real.log (((3 * X : ℕ) : ℝ) + 3) := by
    apply Real.log_le_log hXPos
    push_cast
    linarith
  have hShort : Real.log (w : ℝ) ≤ Real.log ((w : ℝ) + 1) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith)
  exact hXBound w hw hCut ((mul_le_mul_of_nonneg_left hLong hρ.le).trans (hRough.trans hShort))

/-- At a fixed positive power of `X`, the constant and starting scale are uniform in `h`. -/
theorem eventually_card_roughQuad_le_log_four {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → 6 ∣ h →
      ((roughQuad X α h).card : ℝ) ≤ K * quadPenalty h * (X : ℝ) / Real.log (X : ℝ) ^ 4 := by
  let β := min α (1 / 131072)
  have hβ : 0 < β := lt_min hα (by norm_num)
  have hβ₁ : β ≤ α := min_le_left ..
  have hβ₂ : β ≤ 1 / 131072 := min_le_right ..
  obtain ⟨K, hK, hBound⟩ := eventually_card_cleanQuad_le_log_four_of_scale hβ
  refine ⟨K, hK, ?_⟩
  have hPower := (tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPower.eventually_ge_atTop 2, hBound]
    with X hX hXPower hXBound h hh h6
  let w := ⌊(X : ℝ) ^ β⌋₊
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXPos : 0 < (X : ℝ) := zero_lt_one.trans_le hX₁
  have hX₂ : (X : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : X ≤ 2 * X)
  have hw : 2 ≤ w := Nat.le_floor (by simpa using hXPower)
  have hCut : w ≤ FareyBrun.cut (2 * X) 131072 := by
    apply Nat.floor_mono
    refine (Real.rpow_le_rpow_of_exponent_le hX₁ hβ₂).trans ?_
    apply Real.rpow_le_rpow hXPos.le hX₂
    norm_num
  have hLog : β * Real.log (X : ℝ) ≤ Real.log ((w : ℝ) + 1) := by
    rw [← Real.log_rpow hXPos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hXPos _) (Nat.lt_floor_add_one _).le
  have hSub : roughQuad X α h ⊆ cleanQuad X w h := by
    intro p hp
    obtain ⟨hpI, hpR⟩ := mem_filter.mp hp
    have hPrimes (ℓ : ℕ) (hℓ : ℓ ∈ w.primesLE) :
        ¬ℓ ∣ p ∧ ¬ℓ ∣ (p + 2) ∧ ¬ℓ ∣ (p + h) ∧ ¬ℓ ∣ (p + h + 2) := by
      obtain ⟨hℓw, hℓP⟩ := Nat.mem_primesLE.mp hℓ
      apply hpR ℓ hℓP
      exact (Nat.cast_le.mpr hℓw).trans ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hX₁ hβ₁))
    exact mem_filter.mpr ⟨hpI, fun ℓ hℓ => (hPrimes ℓ hℓ).1,
      fun ℓ hℓ => (hPrimes ℓ hℓ).2.1, fun ℓ hℓ => (hPrimes ℓ hℓ).2.2.1,
      fun ℓ hℓ => (hPrimes ℓ hℓ).2.2.2⟩
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans (hXBound w hw hCut hLog h hh h6)

#print axioms quad_density_le
#print axioms eventually_card_cleanQuad_le_log_four_of_cut
#print axioms eventually_card_roughQuad_le_log_four

end ChenQuadBrunOverlap
