import ChenFiniteShiftAmplification

/-! The collision of two translated genuine Chen supports tests four forms.
The prime factors of their differences cost two inverse Mertens products. -/

namespace Chen39UniformShiftOverlap

open Finset Filter
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel ChenSquareSample.BrunCut
open ChenTripleBrunOverlap ChenFiniteShiftCounting ChenCommonRoughLeft
open scoped Classical Topology

open private ChenTripleBrunOverlap.primes_eq from ChenTripleBrunOverlap

noncomputable section

def logLogScale (X : ℕ) : ℝ := 1 + Real.log (Real.log (X : ℝ) + 2)

theorem one_le_logLogScale (X : ℕ) : 1 ≤ logLogScale X := by
  unfold logLogScale
  have h := Real.log_natCast_nonneg X
  linarith only [Real.log_nonneg (show 1 ≤ Real.log (X : ℝ) + 2 by linarith)]

def collisionProduct (delta : ℕ) : ℕ := 2 * delta * (delta - 2) * (delta + 2)

def fourRoots (delta p : ℕ) : Finset (ZMod p) :=
  insert (-((delta + 2 : ℕ) : ZMod p)) (tripleRoots delta p)

def cleanFour (X w delta : ℕ) : Finset ℕ :=
  (Ioc X (2 * X)).filter fun b =>
    Clean w b ∧ Clean w (b + 2) ∧ Clean w (b + delta) ∧ Clean w (b + delta + 2)

def roughFour (X : ℕ) (α : ℝ) (delta : ℕ) : Finset ℕ :=
  (Ioc X (2 * X)).filter fun b =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (X : ℝ) ^ α →
      ¬ p ∣ b ∧ ¬ p ∣ (b + 2) ∧ ¬ p ∣ (b + delta) ∧ ¬ p ∣ (b + delta + 2)

private theorem four_roots_of_dvd {delta p : ℕ} (h : p ∣ delta) :
    fourRoots delta p = {0, -2} := by
  have hz := (ZMod.natCast_eq_zero_iff delta p).2 h
  ext b
  simp only [fourRoots, tripleRoots, Nat.cast_add, Nat.cast_ofNat, hz, zero_add, neg_zero,
    mem_insert, mem_singleton]
  tauto

private theorem four_roots_card_le (delta p : ℕ) : (fourRoots delta p).card ≤ 4 := by
  have h := card_insert_le (-((delta + 2 : ℕ) : ZMod p)) (tripleRoots delta p)
  have ht : (tripleRoots delta p).card ≤ 3 := card_le_three
  unfold fourRoots
  omega

private theorem four_roots_local {delta : ℕ} (h6 : 6 ∣ delta) (p : ℕ) (hp : p.Prime) :
    (fourRoots delta p).card ≤ 4 ∧ localMass (fourRoots delta) p ≤ 4 / 5 := by
  refine ⟨four_roots_card_le delta p, ?_⟩
  by_cases h5 : 5 ≤ p
  · unfold localMass
    apply (div_le_iff₀ (Nat.cast_pos.mpr hp.pos)).2
    have hC : ((fourRoots delta p).card : ℝ) ≤ 4 := by exact_mod_cast four_roots_card_le delta p
    have hP : (5 : ℝ) ≤ p := by exact_mod_cast h5
    linarith only [hC,hP]
  have h4 : p ≠ 4 := fun e => (by decide : ¬ (4 : ℕ).Prime) (e ▸ hp)
  have hSmall : p = 2 ∨ p = 3 := by have := hp.two_le; omega
  rcases hSmall with rfl | rfl
  · rw [localMass, four_roots_of_dvd (dvd_trans (by decide : 2 ∣ 6) h6)]
    norm_num [show ({0, -2} : Finset (ZMod 2)).card = 1 by decide]
  · rw [localMass, four_roots_of_dvd (dvd_trans (by decide : 3 ∣ 6) h6)]
    norm_num [show ({0, -2} : Finset (ZMod 3)).card = 2 by decide]

theorem four_roots_card_of_good {delta p : ℕ} (hdelta : 2 ≤ delta)
    (hgood : ¬ p ∣ collisionProduct delta) : (fourRoots delta p).card = 4 := by
  have hprev : ¬ p ∣ 2 * delta * (delta - 2) :=
    fun h => hgood (dvd_mul_of_dvd_left h (delta + 2))
  have h2 : ¬ p ∣ 2 :=
    fun h => hprev (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h delta) (delta - 2))
  have hd : ¬ p ∣ delta :=
    fun h => hprev (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h 2) (delta - 2))
  have hd2 : ¬ p ∣ delta + 2 :=
    fun h => hgood (dvd_mul_of_dvd_right h (2 * delta * (delta - 2)))
  have hnot : (-((delta + 2 : ℕ) : ZMod p)) ∉ tripleRoots delta p := by
    intro h
    simp only [tripleRoots, mem_insert, mem_singleton] at h
    rcases h with h | h | h
    · apply hd2 ((ZMod.natCast_eq_zero_iff (delta + 2) p).1 ?_)
      linear_combination -h
    · apply hd ((ZMod.natCast_eq_zero_iff delta p).1 ?_)
      push_cast at h
      linear_combination -h
    · apply h2 ((ZMod.natCast_eq_zero_iff 2 p).1 ?_)
      push_cast at h ⊢
      linear_combination -h
  rw [fourRoots, card_insert_of_notMem hnot, triple_roots_card_three hdelta hprev]

private theorem two_le_four_roots {delta p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ≤ (fourRoots delta p).card := by
  have hne : (0 : ZMod p) ≠ -2 := by
    intro h
    apply hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ?_)
    apply (ZMod.natCast_eq_zero_iff 2 p).1
    push_cast
    linear_combination h
  have hsub : ({0, -2} : Finset (ZMod p)) ⊆ fourRoots delta p := by
    intro z hz
    simp only [fourRoots, tripleRoots, mem_insert, mem_singleton] at hz ⊢
    tauto
  have hcard := card_le_card hsub
  rwa [card_insert_of_notMem (by simpa only [mem_singleton] using hne),
    card_singleton] at hcard

private def invFactor (p : ℕ) : ℝ := 1 + 1 / ((p : ℝ) - 1)

private theorem one_le_invFactor {p : ℕ} (hp : p.Prime) : 1 ≤ invFactor p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold invFactor
  linarith only [one_div_nonneg.mpr (show 0 ≤ (p : ℝ) - 1 by linarith)]

private theorem prime_product_mono {S T : Finset ℕ} (hsub : S ⊆ T)
    (hp : ∀ p ∈ T, Nat.Prime p) : primeProduct S ≤ primeProduct T := by
  change (∏ p ∈ S, invFactor p) ≤ ∏ p ∈ T, invFactor p
  apply prod_le_prod_of_subset_of_one_le₀ hsub
  · intro p hpS
    exact zero_le_one.trans (one_le_invFactor (hp p (hsub hpS)))
  · intro p hpT _
    exact one_le_invFactor (hp p hpT)

private theorem normalized_four_factor {delta p : ℕ} (hdelta : 2 ≤ delta) (h6 : 6 ∣ delta)
    (hp : p.Prime) :
    (1 - localMass (fourRoots delta) p) * invFactor p ^ 4 ≤
      (if p = 2 then 2 else 1) * (if p ∣ collisionProduct delta then invFactor p ^ 2 else 1) := by
  have hTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hP : (0 : ℝ) < p := by linarith
  have hP1 : 0 < (p : ℝ) - 1 := by linarith
  have hF : 0 ≤ invFactor p := zero_le_one.trans (one_le_invFactor hp)
  by_cases hp2 : p = 2
  · subst p
    have hBad : 2 ∣ collisionProduct delta := by
      unfold collisionProduct
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 delta) _) _
    rw [ite_eq_left rfl, ite_eq_left hBad, localMass,
      four_roots_of_dvd (dvd_trans (by decide : 2 ∣ 6) h6)]
    norm_num [invFactor, show ({0, -2} : Finset (ZMod 2)).card = 1 by decide]
  rw [ite_eq_right hp2, one_mul]
  by_cases hBad : p ∣ collisionProduct delta
  · rw [ite_eq_left hBad]
    have hc : (2 : ℝ) ≤ ((fourRoots delta p).card : ℝ) := by
      exact_mod_cast two_le_four_roots hp hp2
    calc
      _ ≤ (1 - 2 / (p : ℝ)) * invFactor p ^ 4 := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hF _)
        exact sub_le_sub_left (div_le_div_of_nonneg_right hc hP.le) _
      _ = invFactor p ^ 2 - (p : ℝ)^2 / ((p : ℝ) - 1)^4 := by
        unfold invFactor
        field_simp [hP.ne',hP1.ne']
        ring
      _ ≤ _ := sub_le_self _ (by positivity)
  rw [ite_eq_right hBad, localMass, four_roots_card_of_good hdelta hBad, Nat.cast_ofNat]
  calc
    _ = 1 - ((2 * (p : ℝ) - 1)^2 + 2 * (p : ℝ)^2) / ((p : ℝ) - 1)^4 := by
      unfold invFactor
      field_simp [hP.ne',hP1.ne']
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

private theorem prime_factor_product_le :
    ∃ K : ℝ, 0 < K ∧ ∀ X E : ℕ, 1 ≤ Real.log (X : ℝ) → 0 < E → E ≤ X^4 →
      primeProduct E.primeFactors ≤ K * logLogScale X := by
  obtain ⟨B,hB,hband⟩ := prime_product_band
  refine ⟨B * Real.exp (4 / Real.log 2), by positivity, ?_⟩
  intro X E hX hE hEX
  let L := Real.log (X : ℝ)
  let Y := ⌈L⌉₊
  let small := E.primeFactors.filter (fun p => p ≤ Y)
  let large := E.primeFactors.filter (fun p => ¬ p ≤ Y)
  have hL : 0 < L := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hYlo : L ≤ (Y : ℝ) := Nat.le_ceil _
  have hYhi : ((Y : ℝ) + 1) ≤ L + 2 :=
    by linarith [Nat.ceil_lt_add_one hL.le]
  have hsmallSub : small ⊆ Y.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  have hZero : (0 : ℕ).primesLE = ∅ := by simp
  have hAll := hband Y 0 (Nat.zero_le Y)
  simp only [hZero,sdiff_empty,Nat.cast_zero,zero_add,Real.log_one,add_zero,div_one] at hAll
  have hsmall : primeProduct small ≤ B * logLogScale X := by
    refine (prime_product_mono hsmallSub (fun _ => Nat.prime_of_mem_primesLE)).trans (hAll.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hB)
    unfold logLogScale
    linarith only [Real.log_le_log (by positivity : 0 < (Y : ℝ) + 1) hYhi]
  have hpow : (2 : ℕ) ^ E.primeFactors.card ≤ E := by
    have hp : (∏ _p ∈ E.primeFactors, (2 : ℕ)) ≤ ∏ p ∈ E.primeFactors, p :=
      prod_le_prod (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    simpa using hp.trans (Nat.le_of_dvd hE E.prod_primeFactors_dvd)
  have hpowR : (2 : ℝ)^E.primeFactors.card ≤ E := by exact_mod_cast hpow
  have hcount := Real.log_le_log (by positivity : 0 < (2 : ℝ)^E.primeFactors.card) hpowR
  rw [Real.log_pow] at hcount
  have hElog := Real.log_le_log (Nat.cast_pos.mpr hE) (Nat.cast_le.mpr hEX : (E : ℝ) ≤ ((X^4 : ℕ) : ℝ))
  rw [Nat.cast_pow, Real.log_pow] at hElog
  have hlargeCount : (large.card : ℝ) * Real.log 2 ≤ 4 * L := by
    have hh : (large.card : ℝ) ≤ E.primeFactors.card := by
      exact_mod_cast card_filter_le E.primeFactors (fun p => ¬ p ≤ Y)
    exact (mul_le_mul_of_nonneg_right hh hlog2.le).trans (hcount.trans hElog)
  have hlarge : primeProduct large ≤ Real.exp (4 / Real.log 2) := by
    calc
      primeProduct large ≤ ∏ _p ∈ large, Real.exp (1 / L) := by
        apply prod_le_prod₀
        · intro p hp
          exact zero_le_one.trans (one_le_invFactor (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
        · intro p hp
          have hpL : (Y : ℝ) + 1 ≤ (p : ℝ) := by
            exact_mod_cast (show Y + 1 ≤ p from (Nat.lt_of_not_ge (mem_filter.mp hp).2))
          have hRec := one_div_le_one_div_of_le hL (show L ≤ (p : ℝ) - 1 by linarith)
          change 1 + 1 / ((p : ℝ) - 1) ≤ Real.exp (1 / L)
          calc
            _ ≤ 1 + 1 / L := by linarith only [hRec]
            _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (1 / L)
      _ = Real.exp ((large.card : ℝ) * (1 / L)) := by
        rw [prod_const, Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_div_iff₀ hL hlog2]
        exact hlargeCount
  have hpart : primeProduct small * primeProduct large = primeProduct E.primeFactors :=
    prod_filter_mul_prod_filter_not ..
  have hLarge₀ : 0 ≤ primeProduct large :=
    prod_nonneg fun p hp => zero_le_one.trans
      (one_le_invFactor (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
  have hScale : 0 ≤ logLogScale X := zero_le_one.trans (one_le_logLogScale X)
  rw [← hpart]
  exact (mul_le_mul hsmall hlarge hLarge₀ (mul_nonneg (zero_le_one.trans hB) hScale)).trans_eq (by ring)

theorem four_density_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ X delta w : ℕ, 90 ≤ X → 1 ≤ Real.log (X : ℝ) →
      0 < delta → 6 ∣ delta → delta ≤ 3 * X → 2 ≤ w →
      density (fourRoots delta) w ≤ K * logLogScale X ^ 2 / Real.log ((w : ℝ) + 1) ^ 4 := by
  obtain ⟨C,hC,hfactors⟩ := prime_factor_product_le
  refine ⟨2 * C^2, by positivity, ?_⟩
  intro X delta w hX hLogX hd h6 hdX hw
  let E := collisionProduct delta
  have hd6 : 6 ≤ delta := Nat.le_of_dvd hd h6
  have hE : 0 < E := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega)) (by omega)
  have hEX : E ≤ X^4 := by
    calc
      E ≤ 2 * (3 * X) * (3 * X) * (5 * X) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdX) (by omega)) (by omega)
      _ = 90 * X^3 := by ring
      _ ≤ X^4 := by
        rw [show X^4 = X * X^3 from pow_succ' X 3]
        exact Nat.mul_le_mul_right (X^3) hX
  have hsub : w.primesLE.filter (fun p => p ∣ E) ⊆ E.primeFactors := fun p hp =>
    (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hE.ne'
  have hFactor := prime_product_mono hsub (fun _ => Nat.prime_of_mem_primeFactors)
  have hW : 0 < Real.log ((w : ℝ) + 1) := Real.log_pos (by
    have hwr : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith)
  have hnonneg : 0 ≤ density (fourRoots delta) w := prod_nonneg fun p hp => by
    linarith only [(four_roots_local h6 p (Nat.prime_of_mem_primesLE hp)).2]
  have hprod := prod_le_prod₀ (s := w.primesLE)
    (f := fun p => (1 - localMass (fourRoots delta) p) * invFactor p ^ 4)
    (g := fun p => (if p = 2 then 2 else 1) * (if p ∣ E then invFactor p ^ 2 else 1))
    (fun p hp => by
      have hp' := Nat.prime_of_mem_primesLE hp
      exact mul_nonneg (by linarith only [(four_roots_local h6 p hp').2])
        (pow_nonneg (zero_le_one.trans (one_le_invFactor hp')) 4))
    (fun p hp => normalized_four_factor (by omega) h6 (Nat.prime_of_mem_primesLE hp))
  have hTwo : (2 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw,Nat.prime_two⟩
  rw [prod_mul_distrib,Finset.prod_pow,prod_mul_distrib,
    show (∏ p ∈ w.primesLE, if p = 2 then (2 : ℝ) else 1) = 2 by simp [hTwo],
    Finset.prod_ite,prod_const_one,mul_one,Finset.prod_pow] at hprod
  change density (fourRoots delta) w * primeProduct w.primesLE ^ 4 ≤
    2 * primeProduct (w.primesLE.filter (fun p => p ∣ E))^2 at hprod
  have hpart : 0 ≤ primeProduct (w.primesLE.filter (fun p => p ∣ E)) := by
    exact prod_nonneg fun p hp => zero_le_one.trans
      (one_le_invFactor (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))
  apply (le_div_iff₀ (pow_pos hW 4)).2
  calc
    _ ≤ density (fourRoots delta) w * primeProduct w.primesLE^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le (log_le_prime_product w) 4) hnonneg
    _ ≤ 2 * primeProduct (w.primesLE.filter (fun p => p ∣ E))^2 := hprod
    _ ≤ 2 * (C * logLogScale X)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpart (hFactor.trans (hfactors X E hLogX hE hEX)) 2)
        (by norm_num)
    _ = _ := by ring

theorem cleanFour_card_le {delta : ℕ} (h6 : 6 ∣ delta) (X w : ℕ) (hw : 2 ≤ w) :
    ((cleanFour X w delta).card : ℝ) ≤
      4 * ((X : ℝ) + 1) * density (fourRoots delta) w + (w : ℝ)^2080 := by
  have hsub : cleanFour X w delta ⊆ sifted (fourRoots delta) w X (2 * X) := by
    intro b hb
    obtain ⟨hbI,h0,h2,hd,hd2⟩ := mem_filter.mp hb
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hbI
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hlo.le,hhi⟩,?_⟩
    intro p hp hbad
    rw [ChenTripleBrunOverlap.primes_eq] at hp
    simp only [fourRoots, tripleRoots, mem_insert, mem_singleton] at hbad
    rcases hbad with h | h | h | h
    · apply hd2 p hp ((ZMod.natCast_eq_zero_iff (b + delta + 2) p).1 ?_)
      push_cast at h ⊢
      linear_combination h
    · exact h0 p hp ((ZMod.natCast_eq_zero_iff b p).1 h)
    · apply h2 p hp ((ZMod.natCast_eq_zero_iff (b + 2) p).1 ?_)
      push_cast
      linear_combination h
    · apply hd p hp ((ZMod.natCast_eq_zero_iff (b + delta) p).1 ?_)
      push_cast
      linear_combination h
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  simpa only [show 2 * X - X + 1 = X + 1 by omega, Nat.cast_add_one, Nat.cast_pow,
    ChenTripleBrunOverlap.primes_eq, density, ← pow_mul, show 8 * (128 + 2) * 2 = 2080 by decide] using
    interval_upper (fourRoots delta) hw (lo := X) (hi := 2 * X) (by omega) (four_roots_local h6)

/-- The rank and the scale threshold are independent of the shift up to three times the block scale. -/
theorem eventually_card_cleanFour_le_log_four {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ w delta : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (2 * X) 131072 →
      ρ * Real.log (X : ℝ) ≤ Real.log ((w : ℝ) + 1) →
      0 < delta → 6 ∣ delta → delta ≤ 3 * X →
      ((cleanFour X w delta).card : ℝ) ≤ C * (X : ℝ) * logLogScale X^2 / Real.log (X : ℝ)^4 := by
  obtain ⟨B,hB,hDensityBound⟩ := four_density_uniform
  refine ⟨8 * B / ρ^4 + 1, by positivity, ?_⟩
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLogGrow := Real.tendsto_log_atTop.comp hCast
  have hSmall := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show (0 : ℝ) < 1/2 by norm_num)).bound
    (show (0 : ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (90 : ℕ),hLogGrow.eventually_ge_atTop 1,hCast.eventually hSmall]
    with X hX hLog₁ hPower w delta hw hCut hRough hd h6 hdX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  change 1 ≤ Real.log (X : ℝ) at hLog₁
  have hLog : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLog₁
  have hScale : 1 ≤ logLogScale X ^ 2 := by
    nlinarith only [one_le_logLogScale X, sq_nonneg (logLogScale X - 1)]
  change ‖Real.log (X : ℝ) ^ (4 : ℝ)‖ ≤ (1 / 2 : ℝ) * ‖(X : ℝ) ^ (1 / 2 : ℝ)‖ at hPower
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg hLog.le 4), Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hPower
  have hW : (w : ℝ) ≤ (((2 * X : ℕ) : ℝ)) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hCut).trans (Nat.floor_le (by positivity))
  have hErr : (w : ℝ)^2080 ≤ (X : ℝ) / Real.log (X : ℝ)^4 := by
    have hBase : (1 : ℝ) ≤ ((2 * X : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * X)
    have hRoot : (w : ℝ)^2080 ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        _ ≤ (((2 * X : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
          refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hW _).trans ?_
          rw [← Real.rpow_mul_natCast (zero_lt_one.trans_le hBase).le]
          exact Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
        _ ≤ _ := by
          push_cast
          rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx.le]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1)
    apply (le_div_iff₀ (pow_pos hLog 4)).2
    calc
      _ ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ)) * (1 / 2 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hRoot hPower (by positivity) (by positivity)
      _ = (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ = X := by rw [← Real.rpow_add hx]; norm_num
  have hErr' : (w : ℝ)^2080 ≤ (X : ℝ) * logLogScale X^2 / Real.log (X : ℝ)^4 :=
    hErr.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right hx.le hScale) (pow_nonneg hLog.le _))
  have hDensity : density (fourRoots delta) w ≤ B * logLogScale X^2 / (ρ * Real.log (X : ℝ))^4 := by
    refine (hDensityBound X delta w hX hLog₁ hd h6 hdX hw).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos hρ hLog) 4)
      (pow_le_pow_left₀ (mul_pos hρ hLog).le hRough 4)
  have hnonneg : 0 ≤ density (fourRoots delta) w := prod_nonneg fun p hp => by
    linarith only [(four_roots_local h6 p (Nat.prime_of_mem_primesLE hp)).2]
  have hSize : 4 * ((X : ℝ) + 1) ≤ 8 * (X : ℝ) := by linarith
  calc
    _ ≤ 4 * ((X : ℝ) + 1) * density (fourRoots delta) w + (w : ℝ)^2080 :=
      cleanFour_card_le h6 X w hw
    _ ≤ 8 * (X : ℝ) * (B * logLogScale X^2 / (ρ * Real.log (X : ℝ))^4) +
          (X : ℝ) * logLogScale X^2 / Real.log (X : ℝ)^4 :=
      add_le_add (mul_le_mul hSize hDensity hnonneg (by positivity)) hErr'
    _ = _ := by field_simp [hρ.ne',hLog.ne']

theorem eventually_card_roughFour_le_log_four {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ delta : ℕ,
      0 < delta → 6 ∣ delta → delta ≤ 3 * X →
      ((roughFour X α delta).card : ℝ) ≤ C * (X : ℝ) * logLogScale X^2 / Real.log (X : ℝ)^4 := by
  let β := min α (1 / 131072)
  have hβ : 0 < β := lt_min hα (by norm_num)
  have hβα : β ≤ α := min_le_left ..
  have hβCut : β ≤ 1 / 131072 := min_le_right ..
  obtain ⟨C,hC,hBound⟩ := eventually_card_cleanFour_le_log_four hβ
  refine ⟨C,hC,?_⟩
  have hPower := (tendsto_rpow_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ),hPower.eventually_ge_atTop 2,hBound]
    with X hX hXPower hXBound delta hd h6 hdX
  let w := ⌊(X : ℝ) ^ β⌋₊
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hx₁
  have hw : 2 ≤ w := Nat.le_floor (by simpa using hXPower)
  have hCut : w ≤ FareyBrun.cut (2 * X) 131072 := by
    apply Nat.floor_mono
    refine (Real.rpow_le_rpow_of_exponent_le hx₁ hβCut).trans ?_
    exact Real.rpow_le_rpow hx.le (by exact_mod_cast (show X ≤ 2 * X by omega)) (by norm_num)
  have hLog : β * Real.log (X : ℝ) ≤ Real.log ((w : ℝ) + 1) := by
    rw [← Real.log_rpow hx]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx _) (Nat.lt_floor_add_one _).le
  have hsub : roughFour X α delta ⊆ cleanFour X w delta := by
    intro b hb
    obtain ⟨hbI,hbR⟩ := mem_filter.mp hb
    have hR (p : ℕ) (hp : p ∈ w.primesLE) :
        ¬ p ∣ b ∧ ¬ p ∣ b + 2 ∧ ¬ p ∣ b + delta ∧ ¬ p ∣ b + delta + 2 := by
      obtain ⟨hpw,hpP⟩ := Nat.mem_primesLE.mp hp
      apply hbR p hpP
      exact (Nat.cast_le.mpr hpw).trans ((Nat.floor_le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hx₁ hβα))
    exact mem_filter.mpr ⟨hbI,fun p hp => (hR p hp).1,fun p hp => (hR p hp).2.1,
      fun p hp => (hR p hp).2.2.1,fun p hp => (hR p hp).2.2.2⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hXBound w delta hw hCut hLog hd h6 hdX)

theorem ordered_intersection_le_roughFour {X q r : ℕ} {α : ℝ} {P : Finset ℕ}
    (hqr : q < r) (hP : P ⊆ rightRoughChens X α) :
    (shiftTargets X P q ∩ shiftTargets X P r).card ≤ (roughFour X α (r - q)).card := by
  apply card_le_card_of_injOn (fun n : ℕ => n - r)
  · intro n hn
    obtain ⟨hnq,hnr⟩ := mem_inter.mp hn
    obtain ⟨a,ha,_,hSumA⟩ := mem_shiftTargets.mp hnq
    obtain ⟨b,hb,_,hSumB⟩ := mem_shiftTargets.mp hnr
    obtain ⟨hbI,_,_,hbR⟩ := mem_rightRoughChens.mp (hP hb)
    obtain ⟨hbLo,hbHi⟩ := mem_Icc.mp hbI
    have haR := (mem_rightRoughChens.mp (hP ha)).2.2.2
    have hDiff : b + (r - q) = a := by omega
    change n - r ∈ roughFour X α (r - q)
    rw [show n - r = b by omega]
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hbHi⟩,?_⟩
    intro p hp hCut
    rw [hDiff]
    exact ⟨(hbR p hp hCut).1,(hbR p hp hCut).2,(haR p hp hCut).1,(haR p hp hCut).2⟩
  · intro n hn m hm hEq
    change n - r = m - r at hEq
    obtain ⟨b,_,_,hb⟩ := mem_shiftTargets.mp (mem_inter.mp hn).2
    obtain ⟨c,_,_,hc⟩ := mem_shiftTargets.mp (mem_inter.mp hm).2
    omega

#print axioms four_roots_card_of_good
#print axioms four_density_uniform
#print axioms cleanFour_card_le
#print axioms eventually_card_roughFour_le_log_four
#print axioms ordered_intersection_le_roughFour

end
end Chen39UniformShiftOverlap
