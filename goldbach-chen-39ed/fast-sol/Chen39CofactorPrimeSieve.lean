import ChenPowerRows
import Conjectures.Goldbach.RoughFifthMass

namespace Chen39CofactorPrimeSieve

open Finset Filter
open OAI.LargePrimeGaps GoldbachRoughFifth
open scoped Classical Topology

def cofactorWindow (X : ℕ) : Finset ℕ :=
  Ioc (X / 6) (7 * X / 40)

def rightOf (u : ℕ) : ℕ := 5 * u - 8

/-- A single interval for the cofactor works for every target in the
original window, and puts both summands in the physical Chen block. -/
theorem cofactor_physical {X n u : ℕ} (hX : 480 ≤ X) (hn : n ∈ ChenPowerRows.window X)
    (hu : u ∈ cofactorWindow X) :
    let q := rightOf u
    q ≤ n ∧ q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
      n - q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
        q + 8 = 5 * u ∧ (q + 8) / 5 = u := by
  obtain ⟨hnLow, hnHigh⟩ := mem_Icc.mp (mem_filter.mp hn).1
  obtain ⟨huLow, huHigh⟩ := mem_Ioc.mp hu
  dsimp only [rightOf]
  refine ⟨by omega, mem_Ioc.mpr ⟨by omega, by omega⟩, mem_Ioc.mpr ⟨by omega, by omega⟩,
    by omega, by omega⟩

theorem cofactor_window_length {X : ℕ} (hX : 240 ≤ X) :
    (X : ℝ) / 240 ≤ ((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ) := by
  have h : X ≤ 240 * (7 * X / 40 - X / 6) := by omega
  have hle : X / 6 ≤ 7 * X / 40 := by omega
  have hCast : (X : ℝ) ≤ 240 * ((7 * X / 40 - X / 6 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub hle] at hCast
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 240)).mpr (by linarith only [hCast])

/-- The fixed wheel in the cofactor variable. On each hard target the
other five forms are also units modulo 30. -/
theorem hard_wheel {n u : ℕ} (hLeft : 8 ≤ 5 * u) (hRight : rightOf u ≤ n)
    (hnSix : n % 6 = 4) (hnFive : n % 5 = 1 ∨ n % 5 = 4) (hu : u % 30 = 11) :
    let q := rightOf u
    q % 150 = 47 ∧ (q + 2) % 30 = 19 ∧ (q + 6) % 30 = 23 ∧
      ((n - q) % 30 = 17 ∨ (n - q) % 30 = 29) ∧
      ((n - q + 2) % 30 = 19 ∨ (n - q + 2) % 30 = 1) := by
  have hSix : (n % 30) % 6 = 4 :=
    (Nat.mod_mod_of_dvd n (by decide : 6 ∣ 30)).trans hnSix
  have hFive : (n % 30) % 5 = 1 ∨ (n % 30) % 5 = 4 := by
    rwa [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 30)]
  have hn : n % 30 = 4 ∨ n % 30 = 16 := by omega
  dsimp only [rightOf] at hRight ⊢
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩ <;> rcases hn with hn | hn <;> omega

/-- Roots of the five companion forms in the coordinate `5*u`. -/
noncomputable def companionRoots (n ℓ : ℕ) : Finset (ZMod ℓ) :=
  {8, 6, 2, (n : ZMod ℓ) + 8, (n : ZMod ℓ) + 10}

noncomputable def forbiddenUnits (n ℓ : ℕ) [Fact ℓ.Prime] : Finset (ZMod ℓ) :=
  univ.filter (fun a => a ≠ 0 ∧ (5 : ZMod ℓ) * a ∈ companionRoots n ℓ)

theorem forbidden_units_card_le {n ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 7 ≤ ℓ) :
    (forbiddenUnits n ℓ).card ≤ 5 := by
  have hFive : (5 : ZMod ℓ) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < ℓ)
      ((ZMod.natCast_eq_zero_iff 5 ℓ).mp h)
  have hSub : (forbiddenUnits n ℓ).card ≤ (companionRoots n ℓ).card := by
    apply card_le_card_of_injOn (fun a => (5 : ZMod ℓ) * a)
    · intro a ha
      exact (mem_filter.mp ha).2.2
    · intro a _ b _ h
      exact mul_left_cancel₀ hFive h
  have hRoots : (companionRoots n ℓ).card ≤ 5 := by
    unfold companionRoots
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_insert_le _ _).trans (by simp)) 1)) 1)) 1)
  exact hSub.trans hRoots

theorem exists_unit_avoiding_companions (n ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 7 ≤ ℓ) :
    ∃ a : ZMod ℓ, a ≠ 0 ∧ (5 : ZMod ℓ) * a ∉ companionRoots n ℓ := by
  by_contra! h
  have hSub : (univ.erase (0 : ZMod ℓ)) ⊆ forbiddenUnits n ℓ := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp ha).1, h a (mem_erase.mp ha).1⟩
  have hCard := (card_le_card hSub).trans (forbidden_units_card_le hℓ)
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at hCard
  omega

theorem avoids_companions_iff {n u ℓ : ℕ} (hL : 8 ≤ 5 * u) (hR : rightOf u ≤ n) :
    let q := rightOf u
    (5 : ZMod ℓ) * (u : ZMod ℓ) ∉ companionRoots n ℓ ↔
      ¬ ℓ ∣ q ∧ ¬ ℓ ∣ q + 2 ∧ ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ n - q ∧ ¬ ℓ ∣ n - q + 2 := by
  let q := rightOf u
  let t := (5 : ZMod ℓ) * (u : ZMod ℓ)
  have hSum : q + 8 = 5 * u := by dsimp only [q, rightOf]; omega
  have hQ : (q : ZMod ℓ) + 8 = t := by
    dsimp only [t]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun v : ℕ => (v : ZMod ℓ)) hSum
  have hP : ((n - q : ℕ) : ZMod ℓ) + (q : ZMod ℓ) = n := by
    simpa only [Nat.cast_add] using congrArg (fun v : ℕ => (v : ZMod ℓ))
      (Nat.sub_add_cancel (show q ≤ n from hR))
  have e₀ : t = 8 ↔ (q : ZMod ℓ) = 0 :=
    ⟨fun h => by linear_combination hQ + h, fun h => by linear_combination -hQ + h⟩
  have e₂ : t = 6 ↔ ((q + 2 : ℕ) : ZMod ℓ) = 0 := by
    push_cast
    exact ⟨fun h => by linear_combination hQ + h, fun h => by linear_combination -hQ + h⟩
  have e₆ : t = 2 ↔ ((q + 6 : ℕ) : ZMod ℓ) = 0 := by
    push_cast
    exact ⟨fun h => by linear_combination hQ + h, fun h => by linear_combination -hQ + h⟩
  have eP : t = (n : ZMod ℓ) + 8 ↔ ((n - q : ℕ) : ZMod ℓ) = 0 :=
    ⟨fun h => by linear_combination hP - hQ - h, fun h => by linear_combination hP - hQ - h⟩
  have eP₂ : t = (n : ZMod ℓ) + 10 ↔ ((n - q + 2 : ℕ) : ZMod ℓ) = 0 := by
    rw [Nat.cast_add]
    exact ⟨fun h => by linear_combination hP - hQ - h, fun h => by linear_combination hP - hQ - h⟩
  change t ∉ companionRoots n ℓ ↔
    ¬ ℓ ∣ q ∧ ¬ ℓ ∣ q + 2 ∧ ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ n - q ∧ ¬ ℓ ∣ n - q + 2
  simp only [companionRoots, mem_insert, mem_singleton, not_or, e₀, e₂, e₆, eP, eP₂,
    ZMod.natCast_eq_zero_iff]

private theorem coprime_of_modEq {a b d : ℕ} (h : a ≡ b [MOD d]) (hb : b.Coprime d) :
    a.Coprime d := by
  change a % d = b % d at h
  have hg : Nat.gcd d a = Nat.gcd d b := by
    rw [Nat.gcd_rec d a, Nat.gcd_rec d b, h]
  change Nat.gcd a d = 1
  rw [Nat.gcd_comm a d, hg, Nat.gcd_comm d b]
  exact hb

/-- The cofactor, rather than its multiple by five, is a reduced class
after the wheel and any finite set of companion masks are joined. -/
theorem companion_crt_class (n : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p) :
    let M := 30 * ∏ p ∈ P, p
    ∃ a < M, a.Coprime M ∧ ∀ u : ℕ, u ≡ a [MOD M] →
      u % 30 = 11 ∧ ∀ p ∈ P, (5 : ZMod p) * (u : ZMod p) ∉ companionRoots n p := by
  let d := ∏ p ∈ P, p
  have hD : 0 < d := prod_pos (fun p hp => (hP p hp).1.pos)
  have hLocal (p : ℕ) (hp : p ∈ P) :
      ∃ v : ℕ, v.Coprime p ∧ (5 : ZMod p) * (v : ZMod p) ∉ companionRoots n p := by
    have hPrime := (hP p hp).1
    let _ : Fact p.Prime := ⟨hPrime⟩
    obtain ⟨a, ha, hAvoid⟩ := exists_unit_avoiding_companions n p (hP p hp).2
    refine ⟨a.val, (hPrime.coprime_iff_not_dvd.mpr ?_).symm, ?_⟩
    · intro hd
      exact ha (by simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff a.val p).mpr hd)
    · simpa only [ZMod.natCast_zmod_val] using hAvoid
  choose a haC haAvoid using hLocal
  let f (p : ℕ) := if hp : p ∈ P then a p hp else 0
  have hNZ (p : ℕ) (hp : p ∈ P) : p ≠ 0 := (hP p hp).1.ne_zero
  have hPair : Set.Pairwise (↑P : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq
  let A := Nat.chineseRemainderOfFinset f id P hNZ hPair
  have h30 : Nat.Coprime 30 d := by
    apply Nat.Coprime.prod_right
    intro p hp
    have hpPrime := (hP p hp).1
    have hpSeven := (hP p hp).2
    apply (hpPrime.coprime_iff_not_dvd.mpr ?_).symm
    intro hDvd
    change p ∣ (2 * 3) * 5 at hDvd
    simp only [hpPrime.dvd_mul] at hDvd
    rcases hDvd with (h | h) | h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  let B := Nat.chineseRemainder h30 11 A.val
  have hB30 : B.val ≡ 11 [MOD 30] := B.property.1
  have hBPrime (p : ℕ) (hp : p ∈ P) : B.val ≡ a p hp [MOD p] := by
    have hpD : p ∣ d := dvd_prod_of_mem id hp
    have hA : A.val ≡ f p [MOD p] := A.property p hp
    exact (B.property.2.of_dvd hpD).trans (by simpa only [f, dite_eq_left hp] using hA)
  have hBD : B.val.Coprime d := Nat.Coprime.prod_right fun p hp =>
    coprime_of_modEq (hBPrime p hp) (haC p hp)
  refine ⟨B.val, Nat.chineseRemainder_lt_mul h30 _ _ (by decide) hD.ne',
    (coprime_of_modEq hB30 (by decide : Nat.Coprime 11 30)).mul_right hBD, ?_⟩
  intro u hu
  refine ⟨?_, fun p hp => ?_⟩
  · have h := (hu.of_dvd (dvd_mul_right 30 d)).trans hB30
    change u % 30 = 11 % 30 at h
    exact h.trans (by decide)
  · have hpD : p ∣ d := dvd_prod_of_mem id hp
    have hU := (hu.of_dvd (hpD.trans (dvd_mul_left d 30))).trans (hBPrime p hp)
    rw [(ZMod.natCast_eq_natCast_iff u (a p hp) p).mpr hU]
    exact haAvoid p hp

private theorem bv_prefix_eq {T M a : ℕ} (ha : a < M) :
    bvAPMass ArithmeticFunction.vonMangoldt 0 T M a =
      residuePrefix ArithmeticFunction.vonMangoldt T M a := by
  rw [bvAPMass, residuePrefix, residueSlice, Nat.mod_eq_of_lt ha]

/-- Actual logarithmically weighted primes in an arbitrary reduced class.
Both endpoint errors retain their original modulus, with one prime-power
correction over the whole physical cofactor interval. -/
theorem prime_class_error {L U M a : ℕ} (hLU : L ≤ U) (ha : a < M) (hcop : a.Coprime M) :
    |bvAPMass bvPrimeWeight L U M a - ((U : ℝ) - (L : ℝ)) / (M.totient : ℝ)| ≤
      (endpointError U M : ℝ) + (endpointError L M : ℝ) + (Chebyshev.psi U - Chebyshev.theta U) := by
  have h := bvAPMass_prime_error_from_prefix hLU (le_refl U) M a
    (fun T => (T : ℝ) / (M.totient : ℝ))
  rw [← sub_div, bv_prefix_eq ha, bv_prefix_eq ha] at h
  exact h.trans (add_le_add (add_le_add (endpointClassError_le U ha hcop)
    (endpointClassError_le L ha hcop)) le_rfl)

/-- Any set of reduced classes coming from the CRT incurs the classwise
endpoint error times its actual number of classes. -/
theorem prime_classes_lower {L U M : ℕ} (hLU : L ≤ U) (R : Finset ℕ)
    (hR : ∀ a ∈ R, a < M ∧ a.Coprime M) :
    (R.card : ℝ) * (((U : ℝ) - (L : ℝ)) / (M.totient : ℝ) -
      ((endpointError U M : ℝ) + (endpointError L M : ℝ) + (Chebyshev.psi U - Chebyshev.theta U))) ≤
      ∑ a ∈ R, bvAPMass bvPrimeWeight L U M a := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro a ha
  have h := (abs_le.mp (prime_class_error hLU (hR a ha).1 (hR a ha).2)).1
  linarith only [h]

private theorem log_neg_rpow_compare {x X b : ℝ} (hx : 0 < x) (hX : 0 < X)
    (h : X ≤ 2 * x) (hb : 0 < b) :
    x ^ (-b) ≤ (2 : ℝ) ^ b * X ^ (-b) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg hX.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hX b)).mpr
  rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hx b)]
  exact (Real.rpow_le_rpow hX.le h hb.le).trans_eq (Real.mul_rpow (by norm_num) hx.le)

/-- Every reduced class of any fixed polylogarithmic modulus has a
positive true-prime mass in the same physical cofactor interval. -/
theorem eventually_cofactor_class_lower {A : ℝ} (hA : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ M a : ℕ, a < M → a.Coprime M →
      (M : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        (X : ℝ) / (480 * (M : ℝ)) ≤ bvAPMass bvPrimeWeight (X / 6) (7 * X / 40) M a := by
  let b : ℝ := A + 1
  have hb : 0 < b := by dsimp only [b]; linarith
  obtain ⟨C, hC, hBV⟩ := roughFifthBVSubHalf (1 / 4) b (by norm_num) hb
  let K : ℝ := (2 * C + 1) * (2 : ℝ) ^ b
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hLo : Tendsto (fun X : ℕ => X / 6) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    filter_upwards [eventually_ge_atTop (6 * y)] with X hX
    omega
  have hHi : Tendsto (fun X : ℕ => 7 * X / 40) atTop atTop := by
    apply tendsto_atTop.mpr
    intro y
    filter_upwards [eventually_ge_atTop (40 * y)] with X hX
    omega
  filter_upwards [eventually_ge_atTop (480 : ℕ), (hCast.comp hLo).eventually hBV,
    (hCast.comp hHi).eventually hBV, hHi.eventually (eventually_bvPrimePower_cost b 1 zero_lt_one),
    hCast.eventually (eventually_log_rpow_le_rpow A (by norm_num : (0 : ℝ) < 1 / 8)),
    hLog.eventually_ge_atTop (480 * K)] with X hX hBVLo hBVHi hPP hSmall hBig M a ha hcop hM
  let L := X / 6
  let U := 7 * X / 40
  let x : ℝ := X
  let ℓ := Real.log x
  have hLU : L ≤ U := by dsimp only [L, U]; omega
  have hUX : U ≤ X := by dsimp only [U]; omega
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hℓ : 0 < ℓ := by
    apply Real.log_pos
    change (1 : ℝ) < (X : ℝ)
    exact_mod_cast (show 1 < X by omega)
  have hMPos : 0 < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLroot : x ^ (1 / 2 : ℝ) ≤ (L : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hStart : X ≤ 7 * L := by dsimp only [L]; omega
    have hL7 : 7 ≤ L := by dsimp only [L]; omega
    have hSquare : X ≤ L ^ 2 := by
      rw [pow_two]
      exact hStart.trans (Nat.mul_le_mul_right L hL7)
    change (X : ℝ) ≤ (L : ℝ) ^ 2
    exact_mod_cast hSquare
  have hLocal (y : ℕ) (hy : L ≤ y) : 0 < Real.log (y : ℝ) ∧ ℓ ≤ 2 * Real.log (y : ℝ) := by
    have ht := Real.log_le_log (Real.rpow_pos_of_pos hx (1 / 2 : ℝ))
      (hLroot.trans (Nat.cast_le.mpr hy))
    rw [Real.log_rpow hx] at ht
    constructor <;> linarith only [hℓ, ht]
  have hMod (y : ℕ) (hy : L ≤ y) : (M : ℝ) ≤ (y : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ x ^ (1 / 8 : ℝ) := hM.trans hSmall
      _ = (x ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hx.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (hLroot.trans (Nat.cast_le.mpr hy)) (by norm_num)
  have hEndpoint (y : ℕ) (hy : L ≤ y) (hyX : y ≤ X)
      (hSum : (∑ d ∈ Icc 1 ⌊(y : ℝ) ^ (1 / 4 : ℝ)⌋₊, (endpointError y d : ℝ)) ≤
        C * (y : ℝ) * (Real.log (y : ℝ)) ^ (-b)) :
      (endpointError y M : ℝ) ≤ C * x * ((2 : ℝ) ^ b * ℓ ^ (-b)) := by
    have hMem : M ∈ Icc 1 ⌊(y : ℝ) ^ (1 / 4 : ℝ)⌋₊ :=
      mem_Icc.mpr ⟨by omega, Nat.le_floor (hMod y hy)⟩
    obtain ⟨hLogY, hCompare⟩ := hLocal y hy
    calc
      _ ≤ C * (y : ℝ) * (Real.log (y : ℝ)) ^ (-b) :=
        (single_le_sum (f := fun d => (endpointError y d : ℝ))
          (fun d _ => (endpointError y d).coe_nonneg) hMem).trans hSum
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hyX) hC.le)
        (log_neg_rpow_compare hLogY hℓ hCompare hb) (by positivity) (by positivity)
  have hEL := hEndpoint L le_rfl (hLU.trans hUX) hBVLo
  have hEU := hEndpoint U hLU hUX hBVHi
  have hGap : Chebyshev.psi (U : ℝ) - Chebyshev.theta (U : ℝ) ≤ x * ((2 : ℝ) ^ b * ℓ ^ (-b)) := by
    have hULog := hLocal U hLU
    have hU₁ : (1 : ℝ) ≤ U := by
      exact_mod_cast (show 1 ≤ U by dsimp only [U]; omega)
    have hOne : ((1 : ℕ) : ℝ) ≤ (U : ℝ) ^ (9 / 20 : ℝ) := by
      simpa only [Nat.cast_one] using Real.one_le_rpow hU₁ (by norm_num : (0 : ℝ) ≤ 9 / 20)
    have h₁ := hPP 1 hOne
    simp only [Nat.cast_one, one_mul] at h₁
    calc
      _ ≤ (U : ℝ) / (Real.log (U : ℝ)) ^ b := h₁
      _ = (U : ℝ) * (Real.log (U : ℝ)) ^ (-b) := by rw [Real.rpow_neg hULog.1.le, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul (Nat.cast_le.mpr hUX)
        (log_neg_rpow_compare hULog.1 hℓ hULog.2 hb) (by positivity) hx.le
  have hℓA : 0 < ℓ ^ A := Real.rpow_pos_of_pos hℓ A
  change 480 * K ≤ ℓ at hBig
  have hScaled : K * x * ℓ ^ (-b) ≤ x / (480 * ℓ ^ A) := by
    have hK : K / ℓ ≤ 1 / 480 := (div_le_iff₀ hℓ).mpr (by linarith only [hBig])
    calc
      _ = (x / ℓ ^ A) * (K / ℓ) := by
        rw [Real.rpow_neg hℓ.le]
        change K * x * (ℓ ^ (A + 1))⁻¹ = (x / ℓ ^ A) * (K / ℓ)
        rw [Real.rpow_add hℓ, Real.rpow_one]
        field_simp [hℓ.ne', hℓA.ne']
      _ ≤ (x / ℓ ^ A) * (1 / 480) := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = _ := by ring
  have hErr : (endpointError U M : ℝ) + (endpointError L M : ℝ) +
      (Chebyshev.psi (U : ℝ) - Chebyshev.theta (U : ℝ)) ≤ x / (480 * (M : ℝ)) := by
    calc
      _ ≤ C * x * ((2 : ℝ) ^ b * ℓ ^ (-b)) + C * x * ((2 : ℝ) ^ b * ℓ ^ (-b)) +
          x * ((2 : ℝ) ^ b * ℓ ^ (-b)) := add_le_add (add_le_add hEU hEL) hGap
      _ = K * x * ℓ ^ (-b) := by dsimp only [K]; ring
      _ ≤ x / (480 * ℓ ^ A) := hScaled
      _ ≤ _ := div_le_div_of_nonneg_left hx.le (by positivity) (mul_le_mul_of_nonneg_left hM (by norm_num))
  have hφ : 0 < (M.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hMain : x / (240 * (M : ℝ)) ≤ ((U : ℝ) - (L : ℝ)) / (M.totient : ℝ) := by
    calc
      _ = (x / 240) / (M : ℝ) := by ring
      _ ≤ (x / 240) / (M.totient : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hφ (Nat.cast_le.mpr (Nat.totient_le M))
      _ ≤ _ := div_le_div_of_nonneg_right (cofactor_window_length (by omega)) hφ.le
  have hLive := (abs_le.mp (prime_class_error hLU ha hcop)).1
  change x / (480 * (M : ℝ)) ≤ bvAPMass bvPrimeWeight L U M a
  rw [show x / (240 * (M : ℝ)) = 2 * (x / (480 * (M : ℝ))) by ring] at hMain
  linarith only [hMain, hErr, hLive]

noncomputable def primeCofactors (X n : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (cofactorWindow X).filter fun u => u.Prime ∧ u % 30 = 11 ∧
    ∀ p ∈ P, (5 : ZMod p) * (u : ZMod p) ∉ companionRoots n p

theorem mem_primeCofactors_physical {X n u : ℕ} {P : Finset ℕ} (hX : 480 ≤ X)
    (hn : n ∈ ChenPowerRows.window X) (hn5 : n % 5 = 1 ∨ n % 5 = 4)
    (hu : u ∈ primeCofactors X n P) :
    let q := rightOf u
    q ≤ n ∧ q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
      n - q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧ q % 150 = 47 ∧
      ((q + 8) / 5).Prime ∧ (q + 8).primeFactorsList.length = 2 ∧
        ∀ ℓ ∈ P, ¬ ℓ ∣ q ∧ ¬ ℓ ∣ q + 2 ∧ ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ n - q ∧ ¬ ℓ ∣ n - q + 2 := by
  obtain ⟨hI, hp, h30, hAvoid⟩ := mem_filter.mp hu
  obtain ⟨hqn, hqI, hpI, hProd, hQuot⟩ := cofactor_physical hX hn hI
  have hU : 8 ≤ 5 * u := by omega
  have hqMod := (hard_wheel hU hqn (mem_filter.mp hn).2 hn5 h30).1
  have hTwo : (rightOf u + 8).primeFactorsList.length = 2 := by
    rw [hProd]
    have hLen := (Nat.perm_primeFactorsList_mul (by decide : 5 ≠ 0) hp.ne_zero).length_eq
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 5), Nat.primeFactorsList_prime hp] at hLen
    exact hLen
  exact ⟨hqn, hqI, hpI, hqMod, hQuot.symm ▸ hp, hTwo, fun ℓ hℓ =>
    (avoids_companions_iff hU hqn).mp (hAvoid ℓ hℓ)⟩

/-- A uniform genuine-prime count on a CRT wheel. For every target, one
reduced class enforces all of the requested companion masks. -/
theorem eventually_prime_cofactor_crt_lower {A : ℝ} (hA : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 7 ≤ p) →
      let M := 30 * ∏ p ∈ P, p
      (M : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
        (X : ℝ) / (480 * (M : ℝ) * Real.log (X : ℝ)) ≤ ((primeCofactors X n P).card : ℝ) := by
  filter_upwards [eventually_cofactor_class_lower hA, eventually_ge_atTop (480 : ℕ)]
    with X hAP hX n P hP M hSmall
  obtain ⟨a, ha, hCoprime, hClass⟩ := companion_crt_class n P hP
  let S := ((cofactorWindow X).filter (fun u => u % M = a)).filter Nat.Prime
  have hSub : S ⊆ primeCofactors X n P := by
    intro u hu
    obtain ⟨hU, hp⟩ := mem_filter.mp hu
    obtain ⟨hI, hMod⟩ := mem_filter.mp hU
    have hCong : u ≡ a [MOD M] := by
      change u % M = a % M
      rw [Nat.mod_eq_of_lt ha]
      exact hMod
    exact mem_filter.mpr ⟨hI, hp, hClass u hCong⟩
  have hMass := hAP M a ha hCoprime hSmall
  have hReindex : bvAPMass bvPrimeWeight (X / 6) (7 * X / 40) M a =
      ∑ u ∈ S, Real.log (u : ℝ) := by
    rw [bvAPMass, Nat.mod_eq_of_lt ha]
    simp only [S, cofactorWindow, sum_filter, bvPrimeWeight]
  have hUpper : (∑ u ∈ S, Real.log (u : ℝ)) ≤ ((primeCofactors X n P).card : ℝ) * Real.log (X : ℝ) := by
    calc
      _ ≤ ∑ _u ∈ S, Real.log (X : ℝ) := by
        apply sum_le_sum
        intro u hu
        have hU := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hu).1).1).2
        apply Real.log_le_log (Nat.cast_pos.mpr ((mem_filter.mp hu).2.pos))
        exact Nat.cast_le.mpr (hU.trans (by omega))
      _ = (S.card : ℝ) * Real.log (X : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub)) (Real.log_natCast_nonneg X)
  rw [hReindex] at hMass
  rw [← div_div]
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))).mpr (hMass.trans hUpper)

#print axioms cofactor_physical
#print axioms cofactor_window_length
#print axioms hard_wheel
#print axioms forbidden_units_card_le
#print axioms exists_unit_avoiding_companions
#print axioms avoids_companions_iff
#print axioms companion_crt_class
#print axioms prime_class_error
#print axioms prime_classes_lower
#print axioms eventually_cofactor_class_lower
#print axioms mem_primeCofactors_physical
#print axioms eventually_prime_cofactor_crt_lower

end Chen39CofactorPrimeSieve
