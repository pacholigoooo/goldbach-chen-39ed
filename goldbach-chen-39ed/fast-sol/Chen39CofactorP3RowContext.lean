import Chen39CofactorP4Supply
import Chen39CofactorMarkedBV
import Chen39CofactorP3Radii

namespace Chen39CofactorP3RowContext

open Finset FareyBrun ErdosStraus.BrunHooley GoldbachRoughFifth
open Chen39CofactorBrunWeights Chen39CofactorBVRows Chen39CofactorBVWeight
open Chen39CofactorJointBV Chen39CofactorMarkedBV Chen39CofactorP4Hybrid
open Chen39CofactorP4Rank Chen39CofactorP3Radii Chen39LinearSieveAudit
open scoped Classical
noncomputable section

open private Chen39CofactorP4Supply.accepts Chen39CofactorP4Supply.rowLength
  Chen39CofactorP4Supply.totalError Chen39CofactorP4Supply.prime_coprime_wheel
  from Chen39CofactorP4Supply
open private Chen39CofactorRoughSupply.roots Chen39CofactorRoughSupply.roots_card_le
  Chen39CofactorRoughSupply.roots_nonzero Chen39CofactorRoughSupply.good_wheel
  Chen39CofactorRoughSupply.unitProduct Chen39CofactorRoughSupply.unitProduct_nonneg
  from Chen39CofactorRoughSupply

def unmarkedRemainder (y z level : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) : ℝ :=
  ∑ e ∈ (bandProduct y z).divisors.filter (fun e => e < level),
    |(∑ u ∈ A, if e ∣ 5 * u - 2 then w u else 0) - M / (e.totient : ℝ)|

def upperRemainder (y B : ℕ) (i : Fin 5) (A : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) (r : ℕ) : ℝ :=
  ∑ e ∈ (bandProduct y (upperCut B i)).divisors.filter (fun e => e < upperLevel B i),
    |(∑ u ∈ A.filter (fun u => r ∣ 5 * u - 2), if e ∣ 5 * u - 2 then w u else 0) -
      M * progressionDensity r / (e.totient : ℝ)|

private theorem band_divisor_properties {y z e : ℕ} (he : e ∈ (bandProduct y z).divisors) :
    Squarefree e ∧ ∀ p ∈ e.primeFactors, p.Prime ∧ y < p ∧ p < z := by
  have hSq := bandProduct_squarefree y z
  have hDiv := Nat.dvd_of_mem_divisors he
  refine ⟨hSq.squarefree_of_dvd hDiv, ?_⟩
  intro p hp
  have hBand := Nat.primeFactors_mono hDiv hSq.ne_zero hp
  rw [bandProduct_primeFactors] at hBand
  obtain ⟨hpP, hpY, hpZ⟩ := mem_bandPrimes.mp hBand
  exact ⟨hpP, (le_max_right 2 y).trans_lt hpY, hpZ⟩

private theorem mem_bvModuli_of_squarefree {d z D W : ℕ} (hd : Squarefree d)
    (hP : ∀ p ∈ d.primeFactors, p ≤ z) (hCap : W * d ≤ D) : d ∈ bvModuli z D W := by
  have hSub : d.primeFactors ⊆ z.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨hP p hp, Nat.prime_of_mem_primeFactors hp⟩
  have hD : d ∣ z.primesLE.prod id := by
    have hProd : d.primeFactors.prod id = d := Nat.prod_primeFactors_of_squarefree hd
    rw [← hProd]
    exact Finset.prod_dvd_prod_of_subset _ _ id hSub
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hD,
    (prod_pos (fun p hp => (Nat.prime_of_mem_primesLE hp).pos)).ne'⟩, hCap⟩

set_option maxHeartbeats 5000000 in
/-- One low-band upper weight and its model for the actual affine rows.
Each of the five marked bands fits the same BV error budget. -/
theorem finite_p3_row_context {B y X n a K D : ℕ} (hB : 2 ≤ B) (hy : 7 ≤ y) (hyB : y < B)
    (hX : 480 ≤ X) (ha : a < 210) (haC : a.Coprime 210)
    (hLevel : 210 * y ^ (8 * (K + 2)) * lowerLevel B ≤ D) :
    let A := wheelRow 210 a (X / 6) (7 * X / 40)
    let H := Chen39CofactorP4Supply.rowLength X
    let V := Chen39CofactorRoughSupply.unitProduct n y
    let J := Chen39CofactorP4Supply.totalError X (B ^ 36) D
    let e := lowRankError K
    ∃ (upper : ℕ → ℝ) (M : ℝ),
      (∀ u, smallIndicator (Chen39CofactorP4Supply.accepts n y) u ≤ upper u) ∧
      (∀ u, 0 ≤ bvPrimeWeight u * upper u) ∧ H * V ≤ M ∧ 0 ≤ M ∧
      smallGap A bvPrimeWeight upper (Chen39CofactorP4Supply.accepts n y) ≤
        H * V * (Real.exp e - 1 + e * Real.exp e) + (2 + 2 * (blockCount y : ℝ)) * J ∧
      unmarkedRemainder y (lowerCut B) (lowerLevel B) A (fun u => bvPrimeWeight u * upper u) M ≤ J ∧
      ∀ i : Fin 5, (∑ r ∈ marks B i, upperRemainder y B i A (fun u => bvPrimeWeight u * upper u) M r) ≤ J := by
  intro A H V J e
  let L := X / 6
  let U := 7 * X / 40
  let z := B ^ 36
  let R := Chen39CofactorRoughSupply.roots n
  let T := blockCount y
  let P := fun j : Fin T => blocks 210 y j.val
  let hit := fun (p u : ℕ) => (u : ZMod p) ∈ R p
  let rank := fun j : Fin T => FareyBrun.rank K j.val
  let k := fun j : Fin T => 2 * rank j
  let g := primeLocalMass R
  let S := ((y.primesLE.prod id).divisors).filter (fun d => d ≤ y ^ (8 * (K + 2)))
  let G := bvModuli z D 210
  let upper := fun u : ℕ => FareyBrun.box P (fun p => if (u : ZMod p) ∈ R p then 1 else 0) k
  let upperClassical := fun u : ℕ => FareyBrun.box P
    (fun p => @ite ℝ (hit p u) (Classical.propDecidable (hit p u)) 1 0) k
  let M := H * FareyBrun.box P g k
  have hUpperEq : upperClassical = upper := by
    funext u
    dsimp only [upperClassical, upper]
    congr 1
    funext p
    by_cases hp : hit p u
    · have h : (u : ZMod p) ∈ R p := hp
      simp only [ite_eq_left hp, ite_eq_left h]
    · have h : (u : ZMod p) ∉ R p := hp
      simp only [ite_eq_right hp, ite_eq_right h]
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hLU : L ≤ U := by dsimp [L, U]; omega
  have hT48 : Nat.totient 210 = 48 := by decide
  have hH : 0 ≤ H := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLU)) (by norm_num)
  have hCov : univ.biUnion P = FareyBrun.good 210 y := block_cover 210 y (by omega)
  have hSep : Pairwise (fun i j => Disjoint (P i) (P j)) := block_disjoint 210 y (by omega)
  have hLow (p : ℕ) : (R p).card ≤ 5 ∧ ∀ v ∈ R p, v ≠ 0 :=
    ⟨Chen39CofactorRoughSupply.roots_card_le n p, fun _ h => Chen39CofactorRoughSupply.roots_nonzero h⟩
  have hP (j : Fin T) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Nat.Coprime 210 p ∧ 7 < p ∧ p ≤ y := by
    have hm : p ∈ FareyBrun.good 210 y := (mem_filter.mp hp).1
    rw [Chen39CofactorRoughSupply.good_wheel] at hm
    obtain ⟨hpY, hp7⟩ := mem_filter.mp hm
    exact ⟨Nat.prime_of_mem_primesLE hpY,
      Chen39CofactorP4Supply.prime_coprime_wheel (Nat.prime_of_mem_primesLE hpY) hp7,
      hp7, Nat.le_of_mem_primesLE hpY⟩
  have hP' (j : Fin T) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Nat.Coprime 210 p ∧ p ≤ y :=
    ⟨(hP j p hp).1, (hP j p hp).2.1, (hP j p hp).2.2.2⟩
  have hMass (j : Fin T) (p : ℕ) (hp : p ∈ P j) : 0 ≤ g p ∧ g p ≤ 4 / 5 ∧ g p ≤ 6 / (p : ℝ) := by
    obtain ⟨hpP, _, h7, _⟩ := hP j p hp
    have hNat : 11 ≤ p := by by_contra! h; interval_cases p <;> norm_num at hpP
    have h11 : (11 : ℝ) ≤ p := by exact_mod_cast hNat
    have hDen : 0 < (p : ℝ) - 1 := by linarith only [h11]
    have hp₀ : 0 < (p : ℝ) := by linarith only [h11]
    have hc : ((R p).card : ℝ) ≤ 5 := by exact_mod_cast (hLow p).1
    change 0 ≤ ((R p).card : ℝ) / ((p : ℝ) - 1) ∧ _
    refine ⟨div_nonneg (Nat.cast_nonneg _) hDen.le, (div_le_iff₀ hDen).mpr ?_, ?_⟩
    · linarith only [h11, hc]
    · exact (div_le_div_of_nonneg_right hc hDen.le).trans
        ((div_le_div_iff₀ hDen hp₀).mpr (by linarith only [h11]))
  have hMassSum (j : Fin T) : ∑ p ∈ P j, g p ≤ 24 := by
    calc
      _ ≤ ∑ p ∈ P j, 3 * (2 / (p : ℝ)) := sum_le_sum fun p hp =>
        (hMass j p hp).2.2.trans_eq (by ring)
      _ = 3 * ∑ p ∈ P j, 2 / (p : ℝ) := (mul_sum ..).symm
      _ ≤ _ := by linarith only [block_mass 210 y j.val (by omega : 2 ≤ y)]
  have hV : (∏ j, ∏ p ∈ P j, (1 - g p)) = V := by
    rw [show V = ∏ p ∈ FareyBrun.good 210 y, (1 - g p) from rfl, ← hCov, prod_biUnion]
    exact hSep.set_pairwise _
  have hSupport (k' : Fin T → ℕ) (hk' : ∀ j, k' j ≤ 2 * rank j + 1) :
      ∀ f ∈ choices P k', selectedProduct f ∈ S := by
    intro f hf
    have hPr : selected f ⊆ y.primesLE := by
      intro p hp
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
      obtain ⟨hpP, _, hY⟩ := hP' j p ((mem_choices.mp hf j).1 hj)
      exact Nat.mem_primesLE.mpr ⟨hY, hpP⟩
    have hLevel' := rank_support K P hSep (z := (y : ℝ))
      (by exact_mod_cast (show 1 ≤ y by omega)) (fun j p hp => (mem_filter.mp hp).2.2) k' hk' hf
    have hBound : selectedProduct f ≤ y ^ (8 * (K + 2)) := by exact_mod_cast hLevel'
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ id hPr,
      (prod_pos (fun p hp => (Nat.prime_of_mem_primesLE hp).pos)).ne'⟩, hBound⟩
  have hSmallPos (d : ℕ) (hd : d ∈ S) : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have hPrimSq : Squarefree (y.primesLE.prod id) := by
    have hProd : y.primesLE.prod id = ∏ p ∈ y.primesLE, p :=
      prod_congr rfl (fun _ _ => rfl)
    rw [hProd, ← primorial_eq_prod_primesLE]
    exact squarefree_primorial y
  have hSmallPF (d : ℕ) (hd : d ∈ S) (p : ℕ) (hp : p ∈ d.primeFactors) : p ≤ y := by
    have hP : (y.primesLE.prod id).primeFactors = y.primesLE := Nat.primeFactors_prod
      (fun p hp => Nat.prime_of_mem_primesLE hp)
    have h := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hPrimSq.ne_zero hp
    rw [hP] at h
    exact Nat.le_of_mem_primesLE h
  have hB₀ : 0 < B := by omega
  have hBaseCut : B ≤ lowerCut B := by
    simpa only [lowerCut, pow_one] using Nat.pow_le_pow_right hB₀ (by decide : 1 ≤ 16)
  have hLowCut : y < lowerCut B := hyB.trans_le hBaseCut
  have hCutCap : lowerCut B ≤ z := Nat.pow_le_pow_right hB₀ (by decide : 16 ≤ 36)
  have hJoin (d : ℕ) (hd : d ∈ S) (t : ℕ) (ht : Squarefree t)
      (hPt : ∀ p ∈ t.primeFactors, y < p ∧ p ≤ z) (htLevel : t ≤ lowerLevel B) : d * t ∈ G := by
    have hdSq := hPrimSq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
    have hC : d.Coprime t := by
      by_contra hn
      obtain ⟨p, hp, hpd, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact ((hPt p (hp.mem_primeFactors hpt ht.ne_zero)).1).not_ge
        (hSmallPF d hd p (hp.mem_primeFactors hpd hdSq.ne_zero))
    apply mem_bvModuli_of_squarefree ((Nat.squarefree_mul hC).mpr ⟨hdSq, ht⟩)
    · intro p hp
      rw [Nat.primeFactors_mul hdSq.ne_zero ht.ne_zero] at hp
      rcases mem_union.mp hp with hp | hp
      · exact (hSmallPF d hd p hp).trans (hLowCut.le.trans hCutCap)
      · exact (hPt p hp).2
    · rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left 210 (mem_filter.mp hd).2) htLevel).trans hLevel
  have hBoxRound (k' : Fin T → ℕ) (hk' : ∀ j, k' j ≤ 2 * rank j + 1) :
      |(∑ u ∈ A, bvPrimeWeight u * FareyBrun.box P
        (fun p => @ite ℝ (hit p u) (Classical.propDecidable (hit p u)) 1 0) k') -
        H * FareyBrun.box P g k'| ≤ J := by
    have hOne : 1 ≤ lowerLevel B := Nat.succ_le_of_lt (pow_pos hB₀ _)
    have h := joint_box_remainders ha haC hLU P k' S {1} G R hLow
      (fun j p hp => ⟨(hP' j p hp).1, (hP' j p hp).2.1⟩) hSep (hSupport k' hk')
      (fun d _ f hf => by obtain rfl := mem_singleton.mp hf; exact Nat.coprime_one_right d)
      hSmallPos (fun f hf => by obtain rfl := mem_singleton.mp hf; norm_num)
      (fun d hd f hf => by obtain rfl := mem_singleton.mp hf; exact hJoin d hd 1 squarefree_one (by simp) hOne)
    simpa only [sum_singleton, Nat.primeFactors_one, Finset.notMem_empty, false_implies,
      forall_true_iff, Finset.filter_true, prod_empty, mul_one, hT48, Nat.cast_ofNat,
      H, Chen39CofactorP4Supply.rowLength, L, U, hit, g, A, J, Chen39CofactorP4Supply.totalError, G, z] using h
  have hNonneg (u : ℕ) : 0 ≤ bvPrimeWeight u := by unfold bvPrimeWeight; split_ifs <;> positivity
  have hGood (u : ℕ) : (∀ j p, p ∈ P j → ¬ hit p u) ↔ Chen39CofactorP4Supply.accepts n y u := by
    unfold Chen39CofactorP4Supply.accepts
    rw [← hCov]
    simp only [mem_biUnion, mem_univ, true_and, hit, R]
    grind
  have hUpper (u : ℕ) : smallIndicator (Chen39CofactorP4Supply.accepts n y) u ≤ upper u := by
    rw [← hUpperEq]
    simpa only [smallIndicator, hGood u, upperClassical, FareyBrun.box, k] using
      sift_indicator_le_weight P (fun p => hit p u) rank
  have hWeight (u : ℕ) : 0 ≤ bvPrimeWeight u * upper u := by
    have h : 0 ≤ smallIndicator (Chen39CofactorP4Supply.accepts n y) u := by
      unfold smallIndicator
      split_ifs <;> norm_num
    exact mul_nonneg (hNonneg u) (h.trans (hUpper u))
  have hLoc (j : Fin T) (p : ℕ) (hp : p ∈ P j) : 0 ≤ g p ∧ g p < 1 :=
    ⟨(hMass j p hp).1, (hMass j p hp).2.1.trans_lt (by norm_num)⟩
  have hTail := farey_rank_tail K P g
    (fun j p hp => ⟨(hMass j p hp).1, (hMass j p hp).2.1⟩) hMassSum
  have hGap : smallGap A bvPrimeWeight upper (Chen39CofactorP4Supply.accepts n y) ≤
      H * V * (Real.exp e - 1 + e * Real.exp e) + (2 + 2 * (T : ℝ)) * J := by
    have h := Chen39CofactorBrunGap.observed_box_gap A bvPrimeWeight (fun u _ => hNonneg u)
      P hit rank g hH hLoc hTail hBoxRound
    dsimp only at h
    rw [hV, hCov] at h
    rw [← hUpperEq]
    exact h
  have hEven : V ≤ FareyBrun.box P g k := by
    rw [← hV, FareyBrun.box]
    exact product_even_truncations_ge_product P g (fun j p hp => ⟨(hLoc j p hp).1, (hLoc j p hp).2.le⟩) rank
  have hModel : H * V ≤ M := mul_le_mul_of_nonneg_left hEven hH
  have hModel₀ : 0 ≤ M := (mul_nonneg hH (Chen39CofactorRoughSupply.unitProduct_nonneg n y)).trans hModel
  let lowerDivisors := (bandProduct y (lowerCut B)).divisors.filter (fun t => t < lowerLevel B)
  have hLowerRows (t : ℕ) (ht : t ∈ lowerDivisors) :
      Squarefree t ∧ ∀ p ∈ t.primeFactors, y < p ∧ Nat.Coprime 210 p := by
    obtain ⟨hSq, hP⟩ := band_divisor_properties (mem_filter.mp ht).1
    refine ⟨hSq, fun p hp => ?_⟩
    obtain ⟨hpP, hpY, _⟩ := hP p hp
    exact ⟨hpY, Chen39CofactorP4Supply.prime_coprime_wheel hpP (hy.trans_lt hpY)⟩
  have hLowerJoin (d : ℕ) (hd : d ∈ S) (t : ℕ) (ht : t ∈ lowerDivisors) : d * t ∈ G := by
    obtain ⟨hSq, hP⟩ := band_divisor_properties (mem_filter.mp ht).1
    exact hJoin d hd t hSq (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.le.trans hCutCap⟩)
      (mem_filter.mp ht).2.le
  have hLower : unmarkedRemainder y (lowerCut B) (lowerLevel B) A (fun u => bvPrimeWeight u * upper u) M ≤ J := by
    have h := @affine_divisor_box_remainders T 210 a L U y ha haC hLU hL hy P k S lowerDivisors G R
      hLow hP' hSep (hSupport k (fun _ => Nat.le_succ _)) hSmallPos hSmallPF hLowerRows hLowerJoin
    simpa only [unmarkedRemainder, ← sum_filter, lowerDivisors, hT48, Nat.cast_ofNat, H,
      Chen39CofactorP4Supply.rowLength, L, U, M, A, J, Chen39CofactorP4Supply.totalError, G, z, g, upper] using h
  let upperDivisors := fun i : Fin 5 =>
    (bandProduct y (upperCut B i)).divisors.filter (fun t => t < upperLevel B i)
  have hMark (i : Fin 5) (r : ℕ) (hr : r ∈ marks B i) :
      r.Prime ∧ y < r ∧ r < z ∧ Nat.Coprime 210 r := by
    have hrY := hLowCut.trans_le (mark_ge_lower_cut hB hr)
    have hrP := (mem_marks.mp hr).1
    exact ⟨hrP, hrY, (mem_Ico.mp (mem_filter.mp ((marked_subset hB i) hr)).1).2,
      Chen39CofactorP4Supply.prime_coprime_wheel hrP (hy.trans_lt hrY)⟩
  have hUpperRows (i : Fin 5) (r : ℕ) (hr : r ∈ marks B i)
      (t : ℕ) (ht : t ∈ upperDivisors i) :
      Squarefree t ∧ ∀ p ∈ t.primeFactors, y < p ∧ p < r ∧ Nat.Coprime 210 p := by
    obtain ⟨hSq, hP⟩ := band_divisor_properties (mem_filter.mp ht).1
    refine ⟨hSq, fun p hp => ?_⟩
    obtain ⟨hpP, hpY, hpZ⟩ := hP p hp
    exact ⟨hpY, (hpZ.trans (smaller_upper_cut hB i)).trans_le (mark_ge_lower_cut hB hr),
      Chen39CofactorP4Supply.prime_coprime_wheel hpP (hy.trans_lt hpY)⟩
  have hUpperJoin (i : Fin 5) (d : ℕ) (hd : d ∈ S)
      (r : ℕ) (hr : r ∈ marks B i) (t : ℕ) (ht : t ∈ upperDivisors i) : d * t * r ∈ G := by
    obtain ⟨hrP, hrY, hrZ, _⟩ := hMark i r hr
    obtain ⟨htS, htP⟩ := hUpperRows i r hr t ht
    have hC : t.Coprime r := by
      apply Nat.Coprime.symm
      refine hrP.coprime_iff_not_dvd.mpr (fun h => ?_)
      exact (htP r (hrP.mem_primeFactors h htS.ne_zero)).2.1.false
    have hP : ∀ p ∈ (t * r).primeFactors, y < p ∧ p ≤ z := by
      intro p hp
      rw [Nat.primeFactors_mul htS.ne_zero hrP.ne_zero] at hp
      rcases mem_union.mp hp with hp | hp
      · obtain ⟨hpY, hpR, _⟩ := htP p hp
        exact ⟨hpY, (hpR.trans hrZ).le⟩
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hrP).mp
          (Nat.dvd_of_mem_primeFactors hp)
        exact ⟨hrY, hrZ.le⟩
    have hTr : t * r ≤ lowerLevel B :=
      (Nat.mul_le_mul_right r (mem_filter.mp ht).2.le).trans (mark_le_total_level hr)
    rw [Nat.mul_assoc]
    exact hJoin d hd (t * r) ((Nat.squarefree_mul hC).mpr ⟨htS, hrP.squarefree⟩) hP hTr
  have hUpperRem (i : Fin 5) :
      (∑ r ∈ marks B i, upperRemainder y B i A (fun u => bvPrimeWeight u * upper u) M r) ≤ J := by
    have h := @marked_box_remainders T 210 a L U y ha haC hLU hL hy P k S G (marks B i)
      (fun _ => upperDivisors i) R hLow hP' hSep (hSupport k (fun _ => Nat.le_succ _)) hSmallPos hSmallPF
      (fun r hr => ⟨(hMark i r hr).1, (hMark i r hr).2.1, (hMark i r hr).2.2.2⟩)
      (hUpperRows i) (hUpperJoin i)
    simpa only [upperRemainder, marked_divisor_sum_eq_ite, upperDivisors, hT48, Nat.cast_ofNat, H,
      Chen39CofactorP4Supply.rowLength, L, U, M, A, J, Chen39CofactorP4Supply.totalError, G, z, g, upper] using h
  exact ⟨upper, M, hUpper, hWeight, hModel, hModel₀, hGap, hLower, hUpperRem⟩

#print axioms finite_p3_row_context

end
end Chen39CofactorP3RowContext
