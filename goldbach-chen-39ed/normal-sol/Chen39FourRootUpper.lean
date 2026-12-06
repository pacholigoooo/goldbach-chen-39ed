import Chen39ThirdNecessary

/-!
Four-root upper bounds for the actual right endpoints in the frozen 39ed problem.
-/

namespace Chen39FourRootUpper

open Finset Filter Sol39ChenObstruction
open ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut ChenSquareSample.WindowModel
open scoped Classical Topology

open private ChenSquareSample.RoughModel.interval_upper_zero ChenSquareSample.RoughModel.affine_card
  ChenSquareSample.RoughModel.affine_density ChenSquareSample.RoughModel.primes_eq
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

private def offsets : Finset ℕ := {0, 2, 6, 8}

private noncomputable def fourRoots (p : ℕ) : Finset (ZMod p) :=
  if 5 ≤ p then offsets.image (fun a : ℕ => -(a : ZMod p)) else ∅

private theorem offset_inj {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) :
    Set.InjOn (fun a : ℕ => -(a : ZMod p)) offsets := by
  have no_lt {a b : ℕ} (ha : a ∈ offsets) (hb : b ∈ offsets) (hab : a < b)
      (he : (a : ZMod p) = (b : ZMod p)) : False := by
    have hd := (Nat.modEq_iff_dvd' hab.le).mp ((ZMod.natCast_eq_natCast_iff a b p).mp he)
    have hpb := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hd
    simp only [offsets, mem_insert, mem_singleton] at ha hb
    have h8 : p ≤ 8 := by omega
    have hBoth : a % 2 = 0 ∧ b % 2 = 0 := by omega
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    interval_cases p
    · omega
    · exact (by decide : ¬ Nat.Prime 6) hp
    · omega
    · exact (by decide : ¬ Nat.Prime 8) hp
  intro a ha b hb he
  have hEq : (a : ZMod p) = (b : ZMod p) := neg_injective he
  rcases lt_trichotomy a b with h | h | h
  · exact (no_lt ha hb h hEq).elim
  · exact h
  · exact (no_lt hb ha h hEq.symm).elim

private theorem roots_card {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) : (fourRoots p).card = 4 := by
  rw [fourRoots, ite_eq_left hp₅, card_image_of_injOn (offset_inj hp hp₅)]
  decide

private theorem roots_admissible (p : ℕ) (hp : p.Prime) :
    (fourRoots p).card ≤ 4 ∧ localMass fourRoots p ≤ 4 / 5 := by
  by_cases h₅ : 5 ≤ p
  · rw [localMass, roots_card hp h₅]
    have hP : (5 : ℝ) ≤ p := Nat.cast_le.mpr h₅
    exact ⟨by decide, div_le_div_of_nonneg_left (by positivity) (by norm_num) hP⟩
  · simp [localMass, fourRoots, h₅]
    norm_num

private theorem support_factor {p : ℕ} (hp : p.Prime) :
    (1 - localMass fourRoots p) * (1 + 1 / ((p : ℝ) - 1)) ^ 4 ≤ if p < 5 then 16 else 1 := by
  have hP : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
  have hPos : 0 < (p : ℝ) := by linarith
  have hM : 0 < (p : ℝ) - 1 := by linarith
  have hRec : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hP
  have hBase : 0 ≤ 1 + 1 / ((p : ℝ) - 1) := by positivity
  by_cases h₅ : p < 5
  · have hMass : localMass fourRoots p = 0 := by simp [localMass, fourRoots, Nat.not_le_of_lt h₅]
    rw [hMass, sub_zero, one_mul, ite_eq_left h₅]
    have hRec' : 1 / ((p : ℝ) - 1) ≤ 1 := (div_le_one hM).mpr (by linarith)
    exact (pow_le_pow_left₀ hBase (show 1 + 1 / ((p : ℝ) - 1) ≤ 2 by linarith) 4).trans_eq (by norm_num)
  · rw [ite_eq_right h₅, localMass, roots_card hp (le_of_not_gt h₅)]
    change (1 - 4 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ^ 4 ≤ 1
    have hBern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (p : ℝ)) by linarith) 4
    norm_num only [Nat.cast_ofNat] at hBern
    have hB : 1 - 4 / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ 4 := by
      convert hBern using 1; ring
    have hEq : (1 - 1 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) = 1 := by
      field_simp [hPos.ne', hM.ne']
      ring
    calc
      _ ≤ (1 - 1 / (p : ℝ)) ^ 4 * (1 + 1 / ((p : ℝ) - 1)) ^ 4 :=
        mul_le_mul_of_nonneg_right hB (pow_nonneg hBase _)
      _ = 1 := by rw [← mul_pow, hEq, one_pow]

private theorem density_le_fourth {z : ℕ} (hz : 5 ≤ z) :
    density fourRoots z ≤ 256 / Real.log ((z : ℝ) + 1) ^ 4 := by
  have hProd := prod_le_prod₀ (s := z.primesLE)
    (f := fun p => (1 - localMass fourRoots p) * (1 + 1 / ((p : ℝ) - 1)) ^ 4)
    (g := fun p => if p < 5 then (16 : ℝ) else 1)
    (fun p hp => mul_nonneg (by linarith only [(roots_admissible p (Nat.prime_of_mem_primesLE hp)).2])
      (by positivity)) (fun p hp => support_factor (Nat.prime_of_mem_primesLE hp))
  have hSmall : z.primesLE.filter (· < 5) = {2, 3} := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨_, hP⟩, h₅⟩
      have h₂ := hP.two_le
      interval_cases p
      · simp
      · simp
      · exact (by decide : ¬ Nat.Prime 4) hP |>.elim
    · rintro (rfl | rfl)
      · exact ⟨⟨by omega, Nat.prime_two⟩, by decide⟩
      · exact ⟨⟨by omega, Nat.prime_three⟩, by decide⟩
  have hExc : (∏ p ∈ z.primesLE, if p < 5 then (16 : ℝ) else 1) = 256 := by
    rw [← prod_filter, hSmall, prod_insert (by decide), prod_singleton]
    norm_num
  rw [prod_mul_distrib, Finset.prod_pow, hExc] at hProd
  change density fourRoots z * primeProduct z.primesLE ^ 4 ≤ 256 at hProd
  have hL : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by
    have hz' : (5 : ℝ) ≤ z := Nat.cast_le.mpr hz
    linarith)
  have hDen : 0 ≤ density fourRoots z := prod_nonneg (fun p hp => by
    linarith only [(roots_admissible p (Nat.prime_of_mem_primesLE hp)).2])
  apply (le_div_iff₀ (pow_pos hL _)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le (log_le_prime_product z) 4) hDen).trans hProd

def smallChoices (z : ℕ) : Finset ℕ := insert 1 z.primesLE

def chosenFactor (z m : ℕ) : ℕ := if m.minFac ≤ z then m.minFac else 1

private theorem chosen_mem {z m : ℕ} (hm : 1 < m) : chosenFactor z m ∈ smallChoices z := by
  unfold chosenFactor
  split_ifs with hc
  · exact mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨hc, Nat.minFac_prime (by omega)⟩)
  · exact mem_insert_self _ _

private theorem chosen_dvd (z m : ℕ) : chosenFactor z m ∣ m := by
  unfold chosenFactor
  split_ifs
  · exact Nat.minFac_dvd _
  · exact one_dvd _

private theorem prime_of_le_one_factor {m : ℕ} (hm : 1 < m) (h : m.primeFactorsList.length ≤ 1) :
    m.Prime := by
  have hProd := Nat.prod_primeFactorsList (n := m) (by omega)
  cases hf : m.primeFactorsList with
  | nil =>
    simp [hf] at hProd
    omega
  | cons p ps =>
    have hTail : ps.length = 0 := by simp only [hf, List.length_cons] at h; omega
    have hp := Nat.prime_of_mem_primeFactorsList (n := m) (show p ∈ m.primeFactorsList by simp [hf])
    have hEq : p = m := by simpa [hf, List.eq_nil_of_length_eq_zero hTail] using hProd
    exact hEq ▸ hp

/-- The only possible prime divisor at most `z` of a `P₂` number above `z²` is its chosen factor. -/
theorem small_prime_eq_chosen {z m p : ℕ} (hZ : 1 ≤ z) (hm : z ^ 2 < m) (hP₂ : P2 m)
    (hp : p.Prime) (hpz : p ≤ z) (hpm : p ∣ m) : p = chosenFactor z m := by
  let r := m.minFac
  let t := m / r
  have hrz : r ≤ z := (Nat.minFac_le_of_dvd hp.two_le hpm).trans hpz
  have hm₁ : 1 < m := lt_of_le_of_lt (Nat.one_le_pow 2 z hZ) hm
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have he : r * t = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have htz : z < t := by
    by_contra! h
    have hMul := Nat.mul_le_mul hrz h
    rw [he, ← pow_two] at hMul
    exact (not_le_of_gt hm) hMul
  have hTail := (Nat.perm_primeFactorsList_mul hr.ne_zero (show t ≠ 0 by omega)).length_eq
  rw [he, Nat.primeFactorsList_prime hr, List.length_append] at hTail
  have ht : t.Prime := prime_of_le_one_factor (by omega) (by simp at hTail; omega)
  have hChoice : chosenFactor z m = r := ite_eq_left hrz
  rw [hChoice]
  rw [← he] at hpm
  rcases hp.dvd_mul.mp hpm with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp hr).mp h
  · have hEq := (Nat.prime_dvd_prime_iff_eq hp ht).mp h
    omega

noncomputable def genuineUpTo (U : ℕ) : Finset ℕ := (range (U + 1)).filter RightEndpoint

noncomputable def genuineTail (z U : ℕ) : Finset ℕ := (Ioc (z ^ 2) U).filter RightEndpoint

noncomputable def cofactorRow (z U r s : ℕ) : Finset ℕ :=
  (genuineTail z U).filter (fun q => chosenFactor z (q + 2) = r ∧ chosenFactor z (q + 8) = s)

private theorem small_choice_data {z r : ℕ} (hz : 1 ≤ z) (hr : r ∈ smallChoices z) :
    0 < r ∧ r ≤ z ∧ (r = 1 ∨ r.Prime) := by
  rcases mem_insert.mp hr with rfl | h
  · exact ⟨by decide, hz, Or.inl rfl⟩
  · obtain ⟨hrz, hp⟩ := Nat.mem_primesLE.mp h
    exact ⟨hp.pos, hrz, Or.inr hp⟩

private theorem cofactor_lcm_divisors {r s : ℕ} (hr : r = 1 ∨ r.Prime) (hs : s = 1 ∨ s.Prime) :
    (r.lcm s).divisors.card ≤ 4 := by
  let R : Finset ℕ := {1, r}
  let S : Finset ℕ := {1, s}
  let f (a : ℕ × ℕ) := a.1 * a.2
  have mem_pair {a j : ℕ} (h : j = 1 ∨ j.Prime) (ha : a ∣ j) : a ∈ ({1, j} : Finset ℕ) := by
    rcases h with rfl | hp
    · have ha' : a = 1 := Nat.dvd_one.mp ha
      simp [ha']
    · simpa only [mem_insert, mem_singleton] using (Nat.dvd_prime hp).mp ha
  have hSub : (r.lcm s).divisors ⊆ (R ×ˢ S).image f := by
    intro d hd
    obtain ⟨a, b, ha, hb, he⟩ := Nat.dvd_mul.mp
      ((Nat.mem_divisors.mp hd).1.trans (Nat.lcm_dvd_mul _ _))
    exact mem_image.mpr ⟨(a, b), mem_product.mpr ⟨mem_pair hr ha, mem_pair hs hb⟩, he⟩
  have hR : R.card ≤ 2 := by simpa [R] using card_insert_le 1 ({r} : Finset ℕ)
  have hS : S.card ≤ 2 := by simpa [S] using card_insert_le 1 ({s} : Finset ℕ)
  calc
    _ ≤ ((R ×ˢ S).image f).card := card_le_card hSub
    _ ≤ R.card * S.card := card_image_le.trans_eq (card_product _ _)
    _ ≤ 4 := Nat.mul_le_mul hR hS

private theorem row_avoids_roots {z U r s q p : ℕ} (hz : 5 ≤ z)
    (hq : q ∈ cofactorRow z U r s) (hp : p.Prime) (hpz : p ≤ z)
    (hpd : ¬ p ∣ r.lcm s) : (q : ZMod p) ∉ fourRoots p := by
  obtain ⟨ht, hr, hs⟩ := mem_filter.mp hq
  obtain ⟨hI, ⟨hqP, hq2⟩, hq6, hq8⟩ := mem_filter.mp ht
  have hqZ := (mem_Ioc.mp hI).1
  have hzSq : z ≤ z ^ 2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left z (show 1 ≤ z by omega)
  have hqz := hzSq.trans_lt hqZ
  intro h
  unfold fourRoots at h
  split_ifs at h with h5
  · obtain ⟨c, hc, hEq⟩ := mem_image.mp h
    have hZero : ((q + c : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, ← hEq, neg_add_cancel]
    have hDiv := (ZMod.natCast_eq_zero_iff _ _).mp hZero
    simp only [offsets, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · have hPq := (Nat.prime_dvd_prime_iff_eq hp hqP).mp (by simpa using hDiv)
      omega
    · have hPr := (small_prime_eq_chosen (by omega) (by omega) hq2 hp hpz hDiv).trans hr
      exact hpd (by simpa only [hPr] using Nat.dvd_lcm_left r s)
    · have hPq := (Nat.prime_dvd_prime_iff_eq hp hq6).mp hDiv
      omega
    · have hq8' : P2 (q + 8) := by simpa only [Nat.add_assoc] using hq8
      have hPs := (small_prime_eq_chosen (by omega) (by omega) hq8' hp hpz hDiv).trans hs
      exact hpd (by simpa only [hPs] using Nat.dvd_lcm_right r s)
  · exact (notMem_empty _ h).elim

private theorem row_factors_dvd {z U r s q : ℕ} (hq : q ∈ cofactorRow z U r s) :
    r ∣ q + 2 ∧ s ∣ q + 8 := by
  obtain ⟨_, hr, hs⟩ := mem_filter.mp hq
  exact ⟨hr ▸ chosen_dvd z (q + 2), hs ▸ chosen_dvd z (q + 8)⟩

private theorem codivisor_modEq {p n m a : ℕ} (hn : p ∣ n + a) (hm : p ∣ m + a) :
    n ≡ m [MOD p] :=
  Nat.ModEq.add_right_cancel' a ((Nat.modEq_zero_iff_dvd.mpr hn).trans (Nat.modEq_zero_iff_dvd.mpr hm).symm)

/-- The bound is for actual double Chen endpoints with the displayed chosen factors. -/
theorem genuine_cofactor_row_upper {z U r s : ℕ} (hz : 5 ≤ z) (hU : z ^ 2 ≤ U)
    (hr : r ∈ smallChoices z) (hs : s ∈ smallChoices z) :
    ((cofactorRow z U r s).card : ℝ) ≤
      (786432 * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4) / ((r : ℝ) * (s : ℝ)) + (z : ℝ) ^ 2080 := by
  let D := r.lcm s
  let A := cofactorRow z U r s
  have hLog : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by
    have hzr : (5 : ℝ) ≤ z := Nat.cast_le.mpr hz
    linarith)
  by_cases hA : A.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hA
    obtain ⟨hr₀, hrZ, hrType⟩ := small_choice_data (by omega) hr
    obtain ⟨hs₀, hsZ, hsType⟩ := small_choice_data (by omega) hs
    have hD : 0 < D := Nat.lcm_pos hr₀ hs₀
    have hDU : D ≤ U := (Nat.le_of_dvd (Nat.mul_pos hr₀ hs₀) (Nat.lcm_dvd_mul r s)).trans
      ((Nat.mul_le_mul hrZ hsZ).trans (by simpa only [pow_two] using hU))
    let a := q₀ % D
    let R := affineForbidden fourRoots a D
    have hC₀ := row_factors_dvd hq₀
    have hRepresent {q : ℕ} (hq : q ∈ A) : a + D * (q / D) = q := by
      have hC := row_factors_dvd hq
      have hCong : q ≡ q₀ [MOD D] := Nat.mod_lcm (codivisor_modEq hC.1 hC₀.1)
        (codivisor_modEq hC.2 hC₀.2)
      have he : q % D = a := hCong
      rw [← he, Nat.mod_add_div]
    have hInj : Set.InjOn (fun q : ℕ => q / D) A := by
      intro i hi j hj he
      exact (hRepresent hi).symm.trans ((congrArg (fun k => a + D * k) he).trans (hRepresent hj))
    have hSub : A.image (fun q : ℕ => q / D) ⊆ sifted R z 0 (U / D) := by
      intro t ht
      obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
      have hqU : q ≤ U := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hqU⟩, ?_⟩
      intro p hp hbad
      rw [ChenSquareSample.RoughModel.primes_eq] at hp
      obtain ⟨hpz, hpP⟩ := Nat.mem_primesLE.mp hp
      let _ : Fact p.Prime := ⟨hpP⟩
      simp only [R, affineForbidden, dite_eq_left hpP] at hbad
      by_cases hpd : p ∣ D
      · simp only [ite_eq_left hpd, notMem_empty] at hbad
      rw [ite_eq_right hpd] at hbad
      obtain ⟨v, hv, he⟩ := mem_image.mp hbad
      have hDn : (D : ZMod p) ≠ 0 := fun hh => hpd ((ZMod.natCast_eq_zero_iff D p).mp hh)
      have h₁ := (div_eq_iff hDn).mp he
      have h₂ := congrArg (fun x : ℕ => (x : ZMod p)) (hRepresent hq)
      simp only [Nat.cast_add, Nat.cast_mul] at h₂
      have heq : (q : ZMod p) = v := by linear_combination -h₁ - h₂
      exact row_avoids_roots hz hq hpP hpz hpd (heq.symm ▸ hv)
    have hLocal (p : ℕ) (hp : p.Prime) : (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5 := by
      have hh := ChenSquareSample.RoughModel.affine_card fourRoots a D hp
      by_cases hpd : p ∣ D
      · simp only [ite_eq_left hpd] at hh
        norm_num [localMass, R, hh]
      · rw [ite_eq_right hpd] at hh
        simpa only [localMass, R, hh] using roots_admissible p hp
    have hBound := ChenSquareSample.RoughModel.interval_upper_zero R z (U / D) hLocal
    rw [show 8 * (128 + 2) = 1040 by decide, Nat.cast_pow, ← pow_mul,
      show 1040 * 2 = 2080 by decide] at hBound
    have hQ : (A.card : ℝ) ≤ ((sifted R z 0 (U / D)).card : ℝ) := by
      exact Nat.cast_le.mpr ((card_image_of_injOn hInj).symm.trans_le (card_le_card hSub))
    have hDense : density R z ≤ 16384 / Real.log ((z : ℝ) + 1) ^ 4 := by
      rw [show density R z = _ from ChenSquareSample.RoughModel.affine_density fourRoots a D z]
      refine (density_omit fourRoots z hD (fun p h => (roots_admissible p h).2)).trans ?_
      have hDiv : ((D.divisors.card : ℕ) : ℝ) ≤ 4 := Nat.cast_le.mpr (cofactor_lcm_divisors hrType hsType)
      calc
        _ ≤ (256 / Real.log ((z : ℝ) + 1) ^ 4) * (4 : ℝ) ^ 3 := mul_le_mul
          (density_le_fourth hz) (pow_le_pow_left₀ (Nat.cast_nonneg _) hDiv 3) (by positivity) (by positivity)
        _ = _ := by ring
    have hGcd : r.gcd s ≤ 6 := by
      have h₁ := (Nat.gcd_dvd_left r s).trans hC₀.1
      have h₂ := (Nat.gcd_dvd_right r s).trans hC₀.2
      have hSix := Nat.dvd_sub h₂ h₁
      rw [show q₀ + 8 - (q₀ + 2) = 6 by omega] at hSix
      exact Nat.le_of_dvd (by decide) hSix
    have hMul : (r : ℝ) * (s : ℝ) ≤ 6 * (D : ℝ) := by
      have heq : r * s = r.gcd s * D := (Nat.gcd_mul_lcm r s).symm
      have hNat : r * s ≤ 6 * D := heq.le.trans (Nat.mul_le_mul_right D hGcd)
      exact_mod_cast hNat
    have hDR : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
    have hRS : 0 < (r : ℝ) * (s : ℝ) := mul_pos (Nat.cast_pos.mpr hr₀) (Nat.cast_pos.mpr hs₀)
    have hRat : (U : ℝ) / (D : ℝ) ≤ 6 * (U : ℝ) / ((r : ℝ) * (s : ℝ)) := by
      apply (le_div_iff₀ hRS).mpr
      calc
        _ ≤ ((U : ℝ) / (D : ℝ)) * (6 * (D : ℝ)) := mul_le_mul_of_nonneg_left hMul (by positivity)
        _ = _ := by field_simp
    have hDivOne : (1 : ℝ) ≤ (U : ℝ) / (D : ℝ) := (le_div_iff₀ hDR).mpr (by
      simpa only [one_mul] using (Nat.cast_le.mpr hDU : (D : ℝ) ≤ U))
    have hBox : 4 * (((U / D : ℕ) : ℝ) + 1) ≤ 8 * ((U : ℝ) / (D : ℝ)) := by
      linarith only [hDivOne, (Nat.cast_div_le (α := ℝ) (m := U) (n := D))]
    have hMain : 4 * (((U / D : ℕ) : ℝ) + 1) * density R z ≤
         (786432 * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4) / ((r : ℝ) * (s : ℝ)) := by
      have hRNonneg : 0 ≤ density R z := prod_nonneg fun p hp => by
        linarith only [(hLocal p (Nat.prime_of_mem_primesLE hp)).2]
      calc
        _ ≤ (8 * ((U : ℝ) / (D : ℝ))) * (16384 / Real.log ((z : ℝ) + 1) ^ 4) :=
          mul_le_mul hBox hDense hRNonneg (by positivity)
        _ ≤ (8 * (6 * (U : ℝ) / ((r : ℝ) * (s : ℝ)))) * (16384 / Real.log ((z : ℝ) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRat (by norm_num)) (by positivity)
        _ = _ := by ring
    change (A.card : ℝ) ≤ _
    linarith only [hQ, hBound, hMain]
  · have hEmpty : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    change (A.card : ℝ) ≤ _
    rw [hEmpty, card_empty, Nat.cast_zero]
    positivity

#print axioms genuine_cofactor_row_upper

noncomputable def reciprocalMass (S : Finset ℕ) : ℝ := ∑ a ∈ S, 1 / (a : ℝ)

private theorem reciprocal_choices (z : ℕ) :
    reciprocalMass (smallChoices z) = 1 + ∑ p ∈ z.primesLE, 1 / (p : ℝ) := by
  rw [reciprocalMass, smallChoices, sum_insert]
  · norm_num
  · exact fun h => Nat.not_prime_one (Nat.prime_of_mem_primesLE h)

private theorem upper_of_choice_cover {z U : ℕ} (hz : 5 ≤ z) (hU : z ^ 2 ≤ U)
    {F R S : Finset ℕ} (hF : F ⊆ genuineUpTo U)
    (hR : R ⊆ smallChoices z) (hS : S ⊆ smallChoices z)
    (hChoice : ∀ q ∈ F, z ^ 2 < q → chosenFactor z (q + 2) ∈ R ∧ chosenFactor z (q + 8) ∈ S) :
    (F.card : ℝ) ≤ (786432 * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4) *
      reciprocalMass R * reciprocalMass S + 6 * (z : ℝ) ^ 2082 := by
  let box := R ×ˢ S
  let C := 786432 * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4
  let row (rs : ℕ × ℕ) := cofactorRow z U rs.1 rs.2
  have hCover : F ⊆ range (z ^ 2 + 1) ∪ box.biUnion row := by
    intro q hq
    by_cases hqZ : q ≤ z ^ 2
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · have hqZ' := lt_of_not_ge hqZ
      obtain ⟨hqR, hqS⟩ := hChoice q hq hqZ'
      obtain ⟨hqU, hQ⟩ := mem_filter.mp (hF hq)
      exact mem_union_right _ (mem_biUnion.mpr ⟨(chosenFactor z (q + 2), chosenFactor z (q + 8)),
        mem_product.mpr ⟨hqR, hqS⟩, mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqZ', Nat.le_of_lt_succ (mem_range.mp hqU)⟩, hQ⟩, rfl, rfl⟩⟩)
  have hCount : (F.card : ℝ) ≤ (z : ℝ) ^ 2 + 1 + ∑ rs ∈ box, ((row rs).card : ℝ) := by
    have hNat : F.card ≤ z ^ 2 + 1 + ∑ rs ∈ box, (row rs).card := by
      refine (card_le_card hCover).trans ((card_union_le _ _).trans ?_)
      rw [card_range]
      exact Nat.add_le_add_left card_biUnion_le _
    exact_mod_cast hNat
  have hRows : (∑ rs ∈ box, ((row rs).card : ℝ)) ≤
      ∑ rs ∈ box, (C / ((rs.1 : ℝ) * (rs.2 : ℝ)) + (z : ℝ) ^ 2080) := by
    apply sum_le_sum
    intro rs hrs
    obtain ⟨hr, hs⟩ := mem_product.mp hrs
    exact genuine_cofactor_row_upper hz hU (hR hr) (hS hs)
  have hMain : (∑ rs ∈ box, C / ((rs.1 : ℝ) * (rs.2 : ℝ))) =
      C * reciprocalMass R * reciprocalMass S := by
    dsimp only [box, reciprocalMass]
    rw [Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  have hRR (A : Finset ℕ) (hA : A ⊆ smallChoices z) : (A.card : ℝ) ≤ 2 * (z : ℝ) := by
    have hAZ : A ⊆ range (z + 1) := by
      intro r hr
      exact mem_range.mpr (Nat.lt_succ_of_le (small_choice_data (by omega) (hA hr)).2.1)
    have hNat : A.card ≤ z + 1 := (card_le_card hAZ).trans_eq (card_range _)
    have hReal : (A.card : ℝ) ≤ (z : ℝ) + 1 := by exact_mod_cast hNat
    have hz' : (1 : ℝ) ≤ z := Nat.cast_le.mpr (show (1 : ℕ) ≤ z by omega)
    linarith only [hReal, hz']
  have hPow : (z : ℝ) ^ 2 * (z : ℝ) ^ 2080 = (z : ℝ) ^ 2082 := by
    rw [← pow_add]
  have hz' : (1 : ℝ) ≤ z := Nat.cast_le.mpr (show (1 : ℕ) ≤ z by omega)
  have hErrorRows : (∑ _ ∈ box, (z : ℝ) ^ 2080) ≤ 4 * (z : ℝ) ^ 2082 := by
    rw [sum_const, nsmul_eq_mul, show box.card = R.card * S.card from card_product _ _, Nat.cast_mul]
    calc
      _ ≤ ((2 * (z : ℝ)) * (2 * (z : ℝ))) * (z : ℝ) ^ 2080 :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hRR R hR) (hRR S hS) (by positivity) (by positivity))
          (by positivity)
      _ = _ := by rw [show 2 * (z : ℝ) * (2 * (z : ℝ)) = 4 * (z : ℝ) ^ 2 by ring, mul_assoc, hPow]
  have hErrorSmall : (z : ℝ) ^ 2 + 1 ≤ 2 * (z : ℝ) ^ 2082 := by
    have hTwo : (1 : ℝ) ≤ (z : ℝ) ^ 2 := one_le_pow₀ hz'
    calc
      _ ≤ 2 * (z : ℝ) ^ 2 := by linarith only [hTwo]
      _ ≤ 2 * (z : ℝ) ^ 2 * (z : ℝ) ^ 2080 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz')
      _ = _ := by rw [mul_assoc, hPow]
  rw [sum_add_distrib, hMain] at hRows
  change (F.card : ℝ) ≤ C * reciprocalMass R * reciprocalMass S + _
  linarith only [hCount, hRows, hErrorRows, hErrorSmall]

theorem genuine_upper_at_cutoff {z U : ℕ} (hz : 5 ≤ z) (hU : z ^ 2 ≤ U) :
    ((genuineUpTo U).card : ℝ) ≤ (786432 * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4) *
      reciprocalMass (smallChoices z) ^ 2 + 6 * (z : ℝ) ^ 2082 := by
  have h := upper_of_choice_cover hz hU (Subset.rfl : genuineUpTo U ⊆ genuineUpTo U)
    (Subset.rfl : smallChoices z ⊆ smallChoices z) (Subset.rfl : smallChoices z ⊆ smallChoices z)
    (fun q _ _ => ⟨chosen_mem (by omega : 1 < q + 2), chosen_mem (by omega : 1 < q + 8)⟩)
  simpa only [pow_two, mul_assoc] using h

noncomputable def forcedFiveUpTo (U : ℕ) : Finset ℕ :=
  (genuineUpTo U).filter (fun q => q % 30 = 17 ∨ q % 30 = 23)

theorem forced_five_upper_at_cutoff {z U : ℕ} (hz : 5 ≤ z) (hU : z ^ 2 ≤ U) :
    ((forcedFiveUpTo U).card : ℝ) ≤ (1572864 * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4) *
      reciprocalMass (smallChoices z) + 12 * (z : ℝ) ^ 2082 := by
  let A := (genuineUpTo U).filter (fun q => q % 30 = 17)
  let B := (genuineUpTo U).filter (fun q => q % 30 = 23)
  have hCover : forcedFiveUpTo U ⊆ A ∪ B := by
    intro q hq
    obtain ⟨hQ, hr | hr⟩ := mem_filter.mp hq
    · exact mem_union_left _ (mem_filter.mpr ⟨hQ, hr⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hQ, hr⟩)
  have hQ : ((forcedFiveUpTo U).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast (card_le_card hCover).trans (card_union_le _ _)
  have h5 : ({5} : Finset ℕ) ⊆ smallChoices z := singleton_subset_iff.mpr
    (mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨hz, by decide⟩))
  have hA := upper_of_choice_cover hz hU (filter_subset _ _ : A ⊆ genuineUpTo U)
    (Subset.rfl : smallChoices z ⊆ smallChoices z) h5 (by
      intro q hq hqz
      obtain ⟨hQ, hq17⟩ := mem_filter.mp hq
      have hP := (mem_filter.mp hQ).2.2.2
      have h5Div : 5 ∣ q + 8 := Nat.dvd_of_mod_eq_zero (by omega)
      have hFive := small_prime_eq_chosen (by omega) (by omega) (by simpa only [Nat.add_assoc] using hP)
        (by decide : Nat.Prime 5) hz h5Div
      exact ⟨chosen_mem (by omega), mem_singleton.mpr hFive.symm⟩)
  have hB := upper_of_choice_cover hz hU (filter_subset _ _ : B ⊆ genuineUpTo U)
    h5 (Subset.rfl : smallChoices z ⊆ smallChoices z) (by
      intro q hq hqz
      obtain ⟨hQ, hq23⟩ := mem_filter.mp hq
      have hP := (mem_filter.mp hQ).2.1.2
      have h5Div : 5 ∣ q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
      have hFive := small_prime_eq_chosen (by omega) (by omega) hP (by decide : Nat.Prime 5) hz h5Div
      exact ⟨mem_singleton.mpr hFive.symm, chosen_mem (by omega)⟩)
  let C := 786432 * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4
  let M := reciprocalMass (smallChoices z)
  let K := reciprocalMass ({5} : Finset ℕ)
  change (A.card : ℝ) ≤ C * M * K + 6 * (z : ℝ) ^ 2082 at hA
  change (B.card : ℝ) ≤ C * K * M + 6 * (z : ℝ) ^ 2082 at hB
  have hMass : K ≤ 1 := by norm_num [K, reciprocalMass]
  have hNonneg : 0 ≤ M := sum_nonneg fun _ _ => by positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hMA := mul_le_mul_of_nonneg_left hMass (mul_nonneg hC hNonneg)
  have hMB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass hC) hNonneg
  rw [show 1572864 * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4 = 2 * C by dsimp [C]; ring]
  nlinarith only [hQ, hA, hB, hMA, hMB]

noncomputable def forcedThreeUpTo (U : ℕ) : Finset ℕ :=
  (genuineUpTo U).filter (fun q => q % 6 = 1)

theorem forced_three_upper_at_cutoff {z U : ℕ} (hz : 5 ≤ z) (hU : z ^ 2 ≤ U) :
    ((forcedThreeUpTo U).card : ℝ) ≤ 786432 * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4 +
      6 * (z : ℝ) ^ 2082 := by
  have h3 : ({3} : Finset ℕ) ⊆ smallChoices z := singleton_subset_iff.mpr
    (mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_three⟩))
  have h := upper_of_choice_cover hz hU (filter_subset _ _ : forcedThreeUpTo U ⊆ genuineUpTo U) h3 h3 (by
    intro q hq hqz
    obtain ⟨hQ, hq1⟩ := mem_filter.mp hq
    obtain ⟨_, ⟨_, hQ₂⟩, _, hQ₈⟩ := mem_filter.mp hQ
    have hDiv₂ : 3 ∣ q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have hDiv₈ : 3 ∣ q + 8 := Nat.dvd_of_mod_eq_zero (by omega)
    exact ⟨mem_singleton.mpr (small_prime_eq_chosen (by omega) (by omega) hQ₂
        Nat.prime_three (by omega) hDiv₂).symm,
      mem_singleton.mpr (small_prime_eq_chosen (by omega) (by omega) (by simpa only [Nat.add_assoc] using hQ₈)
        Nat.prime_three (by omega) hDiv₈).symm⟩)
  have hM : reciprocalMass ({3} : Finset ℕ) = 1 / 3 := by norm_num [reciprocalMass]
  rw [hM] at h
  let C := 786432 * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change ((forcedThreeUpTo U).card : ℝ) ≤ C * (1 / 3) * (1 / 3) + 6 * (z : ℝ) ^ 2082 at h
  change ((forcedThreeUpTo U).card : ℝ) ≤ C + 6 * (z : ℝ) ^ 2082
  linarith only [h, hC]

private theorem cutoffs_exist : ∀ᶠ U : ℕ in atTop, ∃ z : ℕ,
    5 ≤ z ∧ z ^ 2 ≤ U ∧ z ≤ U ∧
      (1 / 8192 : ℝ) * Real.log (U : ℝ) ≤ Real.log ((z : ℝ) + 1) ∧
      (z : ℝ) ^ 2082 * Real.log (U : ℝ) ^ 4 ≤ U := by
  let e : ℝ := 1 / 8192
  have he : 0 < e := by norm_num [e]
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hPow := (tendsto_rpow_atTop he).comp hNat
  have hLogBound := ((isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
    hNat).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hPow.eventually_ge_atTop 5, hLogBound]
    with U hU hCut hLog
  let z := ⌊(U : ℝ) ^ e⌋₊
  have hU₁ : (1 : ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have hU₀ : 0 < (U : ℝ) := zero_lt_one.trans_le hU₁
  have hz : 5 ≤ z := Nat.le_floor hCut
  have hzr : (z : ℝ) ≤ (U : ℝ) ^ e := Nat.floor_le (by positivity)
  have hZPow (k : ℕ) {γ : ℝ} (h : e * (k : ℝ) ≤ γ) : (z : ℝ) ^ k ≤ ↑U ^ γ :=
    (pow_le_pow_left₀ (Nat.cast_nonneg z) hzr k).trans (by
      rw [← Real.rpow_mul_natCast hU₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hU₁ h)
  have hSq : z ^ 2 ≤ U := by
    exact_mod_cast (show (z : ℝ) ^ 2 ≤ U from (hZPow 2 (by norm_num [e] : e * ↑(2 : ℕ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hSmall : (z : ℝ) ^ 2082 ≤ (U : ℝ) ^ (1 / 2 : ℝ) := hZPow 2082 (by norm_num [e])
  change ‖Real.log (U : ℝ) ^ (4 : ℝ)‖ ≤ 1 * ‖(U : ℝ) ^ (1 / 2 : ℝ)‖ at hLog
  rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast, one_mul,
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg U) _), Real.norm_of_nonneg (by positivity)] at hLog
  have hShort : e * Real.log (U : ℝ) ≤ Real.log ((z : ℝ) + 1) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hU₀ e) (Nat.lt_floor_add_one ((U : ℝ) ^ e)).le
    simpa only [Real.log_rpow hU₀] using h
  refine ⟨z, hz, hSq, ?_, hShort, ?_⟩
  · calc
      z ≤ z ^ 2 := by
        simpa only [pow_two, mul_one] using Nat.mul_le_mul_left z (show 1 ≤ z by omega)
      _ ≤ U := hSq
  · calc
      _ ≤ (U : ℝ) ^ (1 / 2 : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul hSmall hLog (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hU₀]; norm_num

private theorem choice_mass_le {K : ℝ} (hK : 1 ≤ K)
    (hRecip : ∀ Z : ℕ, (∑ p ∈ Z.primesLE, 1 / (p : ℝ)) ≤
      Real.log (K * (1 + Real.log ((Z : ℝ) + 1))))
    {z U : ℕ} (hzU : z ≤ U) (hU : 0 < U) (hL : 1 ≤ Real.log (U : ℝ)) :
    reciprocalMass (smallChoices z) ≤ (Real.log K + Real.log 3 + 1) *
      (1 + Real.log (Real.log (U : ℝ))) := by
  have hU₁ : (1 : ℝ) ≤ U := Nat.cast_le.mpr hU
  have hU₀ : 0 < (U : ℝ) := Nat.cast_pos.mpr hU
  have hZU : (z : ℝ) ≤ U := Nat.cast_le.mpr hzU
  have hZLog := Real.log_le_log (by positivity : 0 < (z : ℝ) + 1)
    (show (z : ℝ) + 1 ≤ 2 * (U : ℝ) by linarith only [hU₁, hZU])
  rw [Real.log_mul (by norm_num) hU₀.ne'] at hZLog
  have hArg : 1 + Real.log ((z : ℝ) + 1) ≤ 3 * Real.log (U : ℝ) := by
    linarith only [hZLog, hL, Real.log_two_lt_d9]
  have hArg₀ : 0 < 1 + Real.log ((z : ℝ) + 1) := by
    have hLog := Real.log_nonneg (show (1 : ℝ) ≤ (z : ℝ) + 1 by
      linarith only [Nat.cast_nonneg (α := ℝ) z])
    linarith
  have hLogArg := Real.log_le_log hArg₀ hArg
  have hL₀ := zero_lt_one.trans_le hL
  rw [Real.log_mul (by norm_num) hL₀.ne'] at hLogArg
  have hRec := hRecip z
  rw [Real.log_mul (zero_lt_one.trans_le hK).ne' hArg₀.ne'] at hRec
  rw [reciprocal_choices]
  have hJ : 0 ≤ Real.log K + Real.log 3 :=
    add_nonneg (Real.log_nonneg hK) (Real.log_nonneg (by norm_num))
  have hV : 0 ≤ Real.log (Real.log (U : ℝ)) := Real.log_nonneg hL
  nlinarith only [hRec, hLogArg, mul_nonneg hJ hV]

private theorem rescale_count {U z : ℕ} {A M T e : ℝ} (he : 0 < e)
    (hLog : 0 < Real.log (U : ℝ)) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hShort : e * Real.log (U : ℝ) ≤ Real.log ((z : ℝ) + 1))
    (hSmall : (z : ℝ) ^ 2082 * Real.log (U : ℝ) ^ 4 ≤ U)
    (hCount : T ≤ (A * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4) * M + 12 * (z : ℝ) ^ 2082) :
    T * Real.log (U : ℝ) ^ 4 ≤ (A / e ^ 4) * (U : ℝ) * M + 12 * (U : ℝ) := by
  let L := Real.log (U : ℝ)
  have hE : 0 < e * L := mul_pos he hLog
  have hDiv := div_le_div_of_nonneg_left (mul_nonneg hA (Nat.cast_nonneg U)) (pow_pos hE 4)
    (pow_le_pow_left₀ hE.le hShort 4)
  have hMain : (A * (U : ℝ) / Real.log ((z : ℝ) + 1) ^ 4) * M * L ^ 4 ≤ (A / e ^ 4) * (U : ℝ) * M := by
    calc
      _ ≤ (A * (U : ℝ) / (e * L) ^ 4) * M * L ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDiv hM) (by positivity)
      _ = _ := by
        have hL' : L ≠ 0 := hLog.ne'
        rw [mul_pow]
        field_simp [he.ne', hL']
  have hScaled := mul_le_mul_of_nonneg_right hCount (show 0 ≤ L ^ 4 by positivity)
  nlinarith only [hScaled, hMain, hSmall]

/-- Unconditional four-logarithm upper bounds for actual right endpoints and the two
fixed-factor subfamilies. The displayed log-log factors come from one or two free choices. -/
theorem endpoint_capacities : ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℕ in atTop,
    ((genuineUpTo U).card : ℝ) * Real.log (U : ℝ) ^ 4 ≤
      C * (U : ℝ) * (1 + Real.log (Real.log (U : ℝ))) ^ 2 ∧
    ((forcedFiveUpTo U).card : ℝ) * Real.log (U : ℝ) ^ 4 ≤
      C * (U : ℝ) * (1 + Real.log (Real.log (U : ℝ))) ∧
    ((forcedThreeUpTo U).card : ℝ) * Real.log (U : ℝ) ^ 4 ≤ C * (U : ℝ) := by
  obtain ⟨K, hK, hRecip⟩ := Chen39Third.reciprocal_prime_bound
  let J := Real.log K + Real.log 3 + 1
  let e : ℝ := 1 / 8192
  let A : ℝ := 1572864
  let D := A / e ^ 4
  have he : 0 < e := by norm_num [e]
  have hA : 0 ≤ A := by norm_num [A]
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJ : 1 ≤ J := by dsimp [J]; linarith only [Real.log_nonneg hK, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
  have hJ₂ : J ≤ J ^ 2 := le_self_pow₀ hJ (by decide)
  have hJ₂₁ : 1 ≤ J ^ 2 := hJ.trans hJ₂
  let C := D * J ^ 2 + 12
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [cutoffs_exist, hLog.eventually_ge_atTop 1] with U hCut hUL
  change 1 ≤ Real.log (U : ℝ) at hUL
  obtain ⟨z, hz, hUz, hzU, hShort, hSmall⟩ := hCut
  let L := Real.log (U : ℝ)
  let V := 1 + Real.log L
  let M := reciprocalMass (smallChoices z)
  have hU : 0 < U := by omega
  have hL : 0 < L := zero_lt_one.trans_le hUL
  have hV : 1 ≤ V := by dsimp [V]; linarith only [Real.log_nonneg hUL]
  have hV₂ : 1 ≤ V ^ 2 := one_le_pow₀ hV
  have hM : 0 ≤ M := sum_nonneg (fun _ _ => by positivity)
  have hMJ : M ≤ J * V := choice_mass_le hK hRecip hzU hU hUL
  have hM₂ : M ^ 2 ≤ J ^ 2 * V ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hM hMJ _
  have hM₁ : M ≤ J ^ 2 * V := hMJ.trans (mul_le_mul_of_nonneg_right hJ₂ (zero_le_one.trans hV))
  have hGen := genuine_upper_at_cutoff hz hUz
  have hFive := forced_five_upper_at_cutoff hz hUz
  have hThree := forced_three_upper_at_cutoff hz hUz
  let Q := Real.log ((z : ℝ) + 1) ^ 4
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hCoeff : (786432 * (U : ℝ) / Q) ≤ A * (U : ℝ) / Q :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num [A]) (Nat.cast_nonneg U)) hQ
  have hRemainder : 6 * (z : ℝ) ^ 2082 ≤ 12 * (z : ℝ) ^ 2082 :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hGen' : ((genuineUpTo U).card : ℝ) ≤ A * (U : ℝ) / Q * M ^ 2 + 12 * (z : ℝ) ^ 2082 :=
    hGen.trans (add_le_add (mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)) hRemainder)
  have hThree' : ((forcedThreeUpTo U).card : ℝ) ≤ A * (U : ℝ) / Q * (1 : ℝ) + 12 * (z : ℝ) ^ 2082 := by
    rw [mul_one]
    exact hThree.trans (add_le_add hCoeff hRemainder)
  have hU₀ : 0 ≤ (U : ℝ) := Nat.cast_nonneg U
  have hDU := mul_nonneg hD hU₀
  have hGenFinal := rescale_count he hL hA (sq_nonneg M) hShort hSmall hGen'
  have hFiveFinal := rescale_count he hL hA hM hShort hSmall hFive
  have hThreeFinal := rescale_count he hL hA zero_le_one hShort hSmall hThree'
  refine ⟨hGenFinal.trans ?_, hFiveFinal.trans ?_, hThreeFinal.trans ?_⟩
  · have hMain := mul_le_mul_of_nonneg_left hM₂ hDU
    have hErr := le_mul_of_one_le_right (show 0 ≤ 12 * (U : ℝ) by positivity) hV₂
    change D * (U : ℝ) * M ^ 2 + 12 * (U : ℝ) ≤ C * (U : ℝ) * V ^ 2
    dsimp only [C]
    nlinarith only [hMain, hErr]
  · have hMain := mul_le_mul_of_nonneg_left hM₁ hDU
    have hErr := le_mul_of_one_le_right (show 0 ≤ 12 * (U : ℝ) by positivity) hV
    change D * (U : ℝ) * M + 12 * (U : ℝ) ≤ C * (U : ℝ) * V
    dsimp only [C]
    nlinarith only [hMain, hErr]
  · have hMain := le_mul_of_one_le_right hDU hJ₂₁
    change D * (U : ℝ) * (1 : ℝ) + 12 * (U : ℝ) ≤ C * (U : ℝ)
    dsimp only [C]
    nlinarith only [hMain]

#print axioms endpoint_capacities

end Chen39FourRootUpper
