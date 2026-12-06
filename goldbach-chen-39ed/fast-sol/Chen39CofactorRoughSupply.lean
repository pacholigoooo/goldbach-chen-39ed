import Chen39CofactorBVWeight
import Chen39CofactorRoughTransfer
import Chen39CofactorLeftModel

namespace Chen39CofactorRoughSupply

open Finset Filter FareyBrun ErdosStraus.BrunHooley GoldbachRoughFifth
open Chen39CofactorPrimeSieve Chen39CofactorBrunWeights Chen39CofactorBVRows
open Chen39CofactorBVWeight Chen39CofactorRoughTransfer Chen39CofactorChenCore
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open QuantRowsToJoint39FourMoment (rightRoots)
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 1000000

open private ChenSixRoughWindow.six_rank_tail from ChenSixRoughWindow
open private ChenSquareSample.RoughModel.primes_eq from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private Chen39CofactorDensityScale.scaleLog from Chen39CofactorDensityScale

private def roots (n p : ℕ) : Finset (ZMod p) :=
  if h : p.Prime ∧ 7 < p then
    let _ : Fact p.Prime := ⟨h.1⟩
    forbiddenUnits n p
  else ∅

private theorem roots_card_le (n p : ℕ) : (roots n p).card ≤ 5 := by
  unfold roots
  split_ifs with hp
  · let _ : Fact p.Prime := ⟨hp.1⟩
    exact forbidden_units_card_le hp.2.le
  · simp

private theorem roots_nonzero {n p : ℕ} {v : ZMod p} (hv : v ∈ roots n p) : v ≠ 0 := by
  unfold roots at hv
  split_ifs at hv with hp
  · exact (mem_filter.mp hv).2.1
  · simp at hv

private theorem good_wheel (z : ℕ) :
    FareyBrun.good 210 z = z.primesLE.filter (fun p => 7 < p) := by
  rw [FareyBrun.good, ChenSquareSample.RoughModel.primes_eq]
  ext p
  simp only [mem_filter, and_congr_right_iff]
  intro hp
  have hP := Nat.prime_of_mem_primesLE hp
  constructor
  · intro hn
    by_contra! h
    apply hn
    have hp₂ := hP.two_le
    interval_cases p <;> first | decide | norm_num at hP
  · intro h hd
    have hAvoid (k : ℕ) (hk₀ : 0 < k) (hk₇ : k ≤ 7) : ¬ p ∣ k :=
      Nat.not_dvd_of_pos_of_lt hk₀ (hk₇.trans_lt h)
    rw [show (210 : ℕ) = 2 * 3 * 5 * 7 by decide] at hd
    simp only [hP.dvd_mul, hAvoid 2 (by decide) (by decide),
      hAvoid 3 (by decide) (by decide), hAvoid 5 (by decide) (by decide),
      hAvoid 7 (by decide) (by decide), or_self] at hd

private def unitProduct (n z : ℕ) : ℝ :=
  ∏ p ∈ FareyBrun.good 210 z, (1 - primeLocalMass (roots n) p)

private theorem unitProduct_eq (n z : ℕ) :
    unitProduct n z = density (rightRoots n) z * primeProduct (z.primesLE \ (7 : ℕ).primesLE) := by
  rw [unitProduct, good_wheel]
  have he : z.primesLE.filter (fun p => 7 < p) = z.primesLE \ (7 : ℕ).primesLE := by
    ext p
    rw [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, hp7⟩
      exact ⟨hp, fun hs => (not_le.mpr hp7) (Nat.mem_primesLE.mp hs).1⟩
    · rintro ⟨hp, hnot⟩
      refine ⟨hp, lt_of_not_ge ?_⟩
      intro hp7
      exact hnot (Nat.mem_primesLE.mpr ⟨hp7, Nat.prime_of_mem_primesLE hp⟩)
  rw [← he]
  have h := Chen39CofactorLeftModel.product_cofactor_unit_survival n z
  calc
    _ = ∏ p ∈ z.primesLE, Chen39CofactorLeftModel.cofactorUnitSurvival n p := by
      rw [prod_filter]
      apply prod_congr rfl
      intro p hp
      by_cases h7 : 7 < p
      · have hP := Nat.prime_of_mem_primesLE hp
        simp [roots, primeLocalMass, Chen39CofactorLeftModel.cofactorUnitSurvival, hP, h7]
      · simp [Chen39CofactorLeftModel.cofactorUnitSurvival, h7]
    _ = _ := by
      rw [h]
      congr 1
      unfold primeProduct
      apply prod_congr rfl
      intro p hp
      have hp₁ : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_lt
      have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans hp₁
      have he' : (1 - (p : ℝ)⁻¹) = ((p : ℝ) - 1) / p := by field_simp
      rw [he', inv_div]
      field_simp [hp₀.ne', (sub_pos.mpr hp₁).ne']
      ring

private theorem unitProduct_nonneg (n z : ℕ) : 0 ≤ unitProduct n z := by
  rw [unitProduct_eq]
  exact mul_nonneg (Chen39CofactorCommonDensity.commonDensity_bounds n z).1
    (zero_le_one.trans (product_one_le _ (fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1)))

private def weightedMass (X n z a : ℕ) : ℝ :=
  siftedMass (wheelRow 210 a (X / 6) (7 * X / 40)) bvPrimeWeight
    (fun p u => (u : ZMod p) ∈ roots n p) (FareyBrun.good 210 z)

set_option maxHeartbeats 3000000 in
theorem finite_five_companion_lower {X n z a D : ℕ} (hz : 2 ≤ z) (ha : a < 210)
    (haC : Nat.Coprime a 210) (hLU : X / 6 ≤ 7 * X / 40)
    (hLevel : 210 * z ^ (8 * (256 + 2)) ≤ D) :
    (((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ)) / 48 * unitProduct n z / 2 -
      (1 + 2 * (FareyBrun.blockCount z : ℝ)) *
        (∑ d ∈ bvModuli z D 210, (5 : ℝ) ^ d.primeFactors.card * classError (X / 6) (7 * X / 40) (210 * d)) ≤
      weightedMass X n z a := by
  let m := FareyBrun.blockCount z
  let P := fun j : Fin m => FareyBrun.blocks 210 z j.val
  let r := fun j : Fin m => FareyBrun.rank 256 j.val
  let g := primeLocalMass (roots n)
  let L := X / 6
  let U := 7 * X / 40
  let A := wheelRow 210 a L U
  let hit := fun (p u : ℕ) => (u : ZMod p) ∈ roots n p
  let H := ((U : ℝ) - L) / 48
  let S := bvModuli z D 210
  let E := fun d : ℕ => (5 : ℝ) ^ d.primeFactors.card * classError L U (210 * d)
  let J := ∑ d ∈ S, E d
  have hH : 0 ≤ H := by dsimp [H]; exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLU)) (by norm_num)
  have hCov : univ.biUnion P = FareyBrun.good 210 z := FareyBrun.block_cover 210 z hz
  have hSep : Pairwise (fun i j => Disjoint (P i) (P j)) := FareyBrun.block_disjoint 210 z hz
  have hpP (j : Fin m) (p : ℕ) (hp : p ∈ P j) : p.Prime := FareyBrun.blocks_prime 210 z j.val p hp
  have hGood (j : Fin m) (p : ℕ) (hp : p ∈ P j) : p ∈ FareyBrun.good 210 z := (mem_filter.mp hp).1
  have hs (j : Fin m) (p : ℕ) (hp : p ∈ P j) : (11 : ℝ) ≤ p := by
    have h := hGood j p hp
    rw [good_wheel] at h
    have h7 := (mem_filter.mp h).2
    have hP := hpP j p hp
    have h11 : 11 ≤ p := by by_contra! hh; interval_cases p <;> norm_num at hP
    exact_mod_cast h11
  have hg₀ (j : Fin m) (p : ℕ) (hp : p ∈ P j) : 0 ≤ g p ∧ g p ≤ 4 / 5 := by
    have hP := hs j p hp
    have hD : 0 < (p : ℝ) - 1 := by linarith only [hP]
    have hR : (((roots n p).card : ℕ) : ℝ) ≤ 5 := by exact_mod_cast roots_card_le n p
    refine ⟨div_nonneg (Nat.cast_nonneg _) hD.le, (div_le_iff₀ hD).mpr ?_⟩
    linarith only [hP, hR]
  have hgSum (j : Fin m) : (∑ p ∈ P j, g p) ≤ 24 := by
    calc
      _ ≤ ∑ p ∈ P j, 3 * (2 / (p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hP := hs j p hp
        have hR : ((roots n p).card : ℝ) ≤ 5 := by exact_mod_cast roots_card_le n p
        have hDen : 0 < (p : ℝ) - 1 := by linarith only [hP]
        have hp₀ : 0 < (p : ℝ) := by linarith only [hP]
        dsimp only [g, primeLocalMass]
        apply (div_le_div_of_nonneg_right hR hDen.le).trans
        rw [← mul_div_assoc, show (3 : ℝ) * 2 = 6 by norm_num]
        exact (div_le_div_iff₀ hDen hp₀).mpr (by linarith only [hP])
      _ = 3 * ∑ p ∈ P j, 2 / (p : ℝ) := (mul_sum ..).symm
      _ ≤ 24 := by linarith only [FareyBrun.block_mass 210 z j.val hz]
  have hRound (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2 * r j + 1) :
      |(∑ u ∈ A, bvPrimeWeight u * FareyBrun.box P
          (fun p => @ite ℝ (hit p u) (Classical.propDecidable (hit p u)) 1 0) k) -
        H * FareyBrun.box P g k| ≤ J := by
    have hE (d : ℕ) : 0 ≤ E d :=
      mul_nonneg (pow_nonneg (by norm_num) _) (classError_nonneg L U (210 * d))
    have hSupport : ∀ f ∈ choices P k, selectedProduct f ∈ S := by
      intro f hf
      have hSel (p : ℕ) (hp : p ∈ selected f) : p ∈ z.primesLE := by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
        have hh := hGood j p ((mem_choices.mp hf j).1 hj)
        rw [good_wheel] at hh
        exact (mem_filter.mp hh).1
      have hLevel' := FareyBrun.rank_support 256 P hSep (z := (z : ℝ))
        (by exact_mod_cast (show 1 ≤ z by omega)) (fun j p hp => (mem_filter.mp hp).2.2) k hk hf
      have hExp : selectedProduct f ≤ z ^ (8 * (256 + 2)) := by exact_mod_cast hLevel'
      have hDvd : selectedProduct f ∣ z.primesLE.prod id :=
        Finset.prod_dvd_prod_of_subset (selected f) z.primesLE id hSel
      have hProd : 0 < z.primesLE.prod id := prod_pos fun p hp =>
        (Nat.prime_of_mem_primesLE hp).pos
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hDvd, hProd.ne'⟩,
        (Nat.mul_le_mul_left 210 hExp).trans hLevel⟩
    have hRemainder : ∀ f ∈ choices P k,
        |intersectionMass A bvPrimeWeight hit (selected f) -
          H * ∏ p ∈ selected f, g p| ≤ E (selectedProduct f) := by
      intro f hf
      have hSel (p : ℕ) (hp : p ∈ selected f) : p.Prime ∧ Nat.Coprime 210 p := by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
        have hF := (mem_choices.mp hf j).1 hj
        exact ⟨hpP j p hF, ((hpP j p hF).coprime_iff_not_dvd.mpr (mem_filter.mp (hGood j p hF)).2).symm⟩
      have hRow := wheel_row_intersection (roots n) (selected f) (W := 210) (L := L) (U := U)
        ha haC hLU hSel (fun _ _ _ hv => roots_nonzero hv)
      have ht : Nat.totient 210 = 48 := by decide
      rw [ht, Nat.cast_ofNat] at hRow
      have hFactors : (selectedProduct f).primeFactors = selected f :=
        Nat.primeFactors_prod (fun p hp => (hSel p hp).1)
      have hCoeff : (∏ p ∈ selected f, ((roots n p).card : ℝ)) ≤
          (5 : ℝ) ^ (selectedProduct f).primeFactors.card := by
        calc
          _ ≤ ∏ _p ∈ selected f, (5 : ℝ) := prod_le_prod₀
            (fun _ _ => Nat.cast_nonneg _) (fun p _ => by exact_mod_cast roots_card_le n p)
          _ = _ := by rw [hFactors]; simp
      exact hRow.trans (mul_le_mul_of_nonneg_right hCoeff
        (classError_nonneg L U (210 * selectedProduct f)))
    have hMean :=
      @weighted_box_mean (Fin m) ℕ (inferInstance : Fintype (Fin m))
        (inferInstance : DecidableEq (Fin m)) A bvPrimeWeight P hit k g H E J
        hE hpP hSep S hSupport hRemainder (le_refl J)
    exact hMean
  have hLower := weighted_lower A bvPrimeWeight (fun u _ => by unfold bvPrimeWeight; split_ifs <;> positivity)
    P hit r g (H := H) (D := J) (e := 1 / 16) hH
    (fun j p hp => ⟨(hg₀ j p hp).1, (hg₀ j p hp).2.trans_lt (by norm_num)⟩)
    (ChenSixRoughWindow.six_rank_tail P g hg₀ hgSum) hRound
  have hV : (∏ j, ∏ p ∈ P j, (1 - g p)) = unitProduct n z := by
    rw [unitProduct, ← hCov, prod_biUnion]
    exact hSep.set_pairwise _
  rw [hCov, hV, Fintype.card_fin] at hLower
  have hexp : Real.exp (1 / 16) ≤ 4 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 16 ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  have hHalf : (1 : ℝ) / 2 ≤ 1 - 1 / 16 * Real.exp (1 / 16) := by linarith only [hexp]
  have hMain : H * unitProduct n z / 2 ≤
      H * (unitProduct n z * (1 - 1 / 16 * Real.exp (1 / 16))) := by
    calc
      _ = H * (unitProduct n z * (1 / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hHalf (unitProduct_nonneg n z)) hH
  exact (sub_le_sub_right hMain _).trans hLower

private theorem small_prime_avoids_residue {v p : ℕ} (hp : p.Prime) (hp5 : p ≤ 5)
    (hV : Nat.Coprime (v % 30) 30) : ¬ p ∣ v := by
  have hP30 : p ∣ 30 := by interval_cases p <;> first | decide | norm_num at hp
  intro hd
  have hC := (hV.coprime_dvd_right hP30).symm
  have hDiv : p ∣ v % 30 := Nat.dvd_of_mod_eq_zero
    ((Nat.mod_mod_of_dvd v hP30).trans (Nat.mod_eq_zero_of_dvd hd))
  exact (hp.coprime_iff_not_dvd.mp hC) hDiv

/-- A survivor of the wheel and the local five-root sieve supplies all
five exact roughness conditions at the same cofactor. -/
theorem mem_rough_prime_cofactors_of_wheel_sift {X n z a u : ℕ}
    (hX : 480 ≤ X) (hn : n ∈ hardTargets X) (hz : z ≤ X / 6) (ha : a < 210)
    (hWheel : ∀ v : ℕ, v ≡ a [MOD 210] → v % 30 = 11 ∧
      (5 : ZMod 7) * (v : ZMod 7) ∉ companionRoots n 7)
    (huRow : u ∈ wheelRow 210 a (X / 6) (7 * X / 40)) (huP : u.Prime)
    (huSift : ∀ p ∈ FareyBrun.good 210 z, (u : ZMod p) ∉ roots n p) :
    u ∈ roughPrimeCofactors X n z := by
  obtain ⟨huI, hUmod⟩ := mem_filter.mp huRow
  have hUclass : u ≡ a [MOD 210] := hUmod.trans (Nat.mod_eq_of_lt ha).symm
  obtain ⟨hu30, hu7⟩ := hWheel u hUclass
  obtain ⟨hnW, hn5⟩ := mem_filter.mp hn
  have hn6 : n % 6 = 4 := (mem_filter.mp hnW).2
  have hL : 8 ≤ 5 * u := by
    have hlo := (mem_Ioc.mp huI).1
    omega
  have hR := (cofactor_physical hX hnW huI).1
  let q := rightOf u
  have huZ : z < u := hz.trans_lt (mem_Ioc.mp huI).1
  obtain ⟨hq150, hq₂, hq₆, hpl, hpl₂⟩ := hard_wheel hL hR hn6 hn5 hu30
  have hq30 : q % 30 = 17 := by
    have h := congrArg (fun t : ℕ => t % 30) hq150
    exact (Nat.mod_mod_of_dvd q (by decide : 30 ∣ 150)).symm.trans h
  have hQcp : Nat.Coprime (q % 30) 30 := by rw [hq30]; decide
  have hQ₂cp : Nat.Coprime ((q + 2) % 30) 30 := by rw [hq₂]; decide
  have hQ₆cp : Nat.Coprime ((q + 6) % 30) 30 := by rw [hq₆]; decide
  have hPcp : Nat.Coprime ((n - q) % 30) 30 := by rcases hpl with h | h <;> rw [h] <;> decide
  have hP₂cp : Nat.Coprime ((n - q + 2) % 30) 30 := by rcases hpl₂ with h | h <;> rw [h] <;> decide
  have hFive (p : ℕ) (hp : p ∈ z.primesLE) :
      ¬ p ∣ q ∧ ¬ p ∣ q + 2 ∧ ¬ p ∣ q + 6 ∧ ¬ p ∣ n - q ∧ ¬ p ∣ n - q + 2 := by
    have hpP := Nat.prime_of_mem_primesLE hp
    by_cases hp5 : p ≤ 5
    · exact ⟨small_prime_avoids_residue hpP hp5 hQcp, small_prime_avoids_residue hpP hp5 hQ₂cp,
        small_prime_avoids_residue hpP hp5 hQ₆cp, small_prime_avoids_residue hpP hp5 hPcp,
        small_prime_avoids_residue hpP hp5 hP₂cp⟩
    · by_cases h7 : p = 7
      · subst p
        exact (avoids_companions_iff hL hR).mp hu7
      · have hp7 : 7 < p := by
          by_contra! h
          have hLo : 6 ≤ p := by omega
          interval_cases p <;> first | exact h7 rfl | norm_num at hpP
        have hgood : p ∈ FareyBrun.good 210 z := by rw [good_wheel]; exact mem_filter.mpr ⟨hp, hp7⟩
        have hNo := huSift p hgood
        have hNZ : (u : ZMod p) ≠ 0 := by
          rw [ne_eq, ZMod.natCast_eq_zero_iff]
          intro hD
          rcases (Nat.dvd_prime huP).mp hD with hp1 | he
          · exact hpP.ne_one hp1
          · exact huZ.not_ge (he ▸ Nat.le_of_mem_primesLE hp)
        apply (avoids_companions_iff hL hR).mp
        intro hIn
        apply hNo
        let _ : Fact p.Prime := ⟨hpP⟩
        have hRoots : roots n p = forbiddenUnits n p := by
          unfold roots
          rw [dite_eq_left (show p.Prime ∧ 7 < p from ⟨hpP, hp7⟩)]
        rw [hRoots, forbiddenUnits]
        exact mem_filter.mpr ⟨mem_univ _, hNZ, hIn⟩
  apply mem_rough_prime_cofactors.mpr
  exact ⟨huI, huZ, huP, hu30, fun p hp => (hFive p hp).1, fun p hp => (hFive p hp).2.1,
    fun p hp => (hFive p hp).2.2.1, fun p hp => (hFive p hp).2.2.2.1, fun p hp => (hFive p hp).2.2.2.2⟩

private theorem weighted_mass_le_count {X n z a : ℕ} (hX : 480 ≤ X) (hn : n ∈ hardTargets X)
    (hz : z ≤ X / 6) (ha : a < 210)
    (hWheel : ∀ u : ℕ, u ≡ a [MOD 210] → u % 30 = 11 ∧
      (5 : ZMod 7) * (u : ZMod 7) ∉ companionRoots n 7) :
    weightedMass X n z a ≤ ((roughPrimeCofactors X n z).card : ℝ) * Real.log X := by
  let A := (wheelRow 210 a (X / 6) (7 * X / 40)).filter
    (fun u => ∀ p ∈ FareyBrun.good 210 z, (u : ZMod p) ∉ roots n p)
  let P := A.filter Nat.Prime
  have hU (u : ℕ) (hu : u ∈ A) : u ∈ cofactorWindow X := (mem_filter.mp (mem_filter.mp hu).1).1
  have hSub : P ⊆ roughPrimeCofactors X n z := by
    intro u hu
    obtain ⟨huA, huP⟩ := mem_filter.mp hu
    obtain ⟨huRow, huSift⟩ := mem_filter.mp huA
    exact mem_rough_prime_cofactors_of_wheel_sift hX hn hz ha hWheel huRow huP huSift
  have hMass : weightedMass X n z a = ∑ u ∈ P, Real.log (u : ℝ) := by
    simp only [weightedMass, siftedMass, P, A, sum_filter, bvPrimeWeight]
  rw [hMass]
  calc
    _ ≤ ∑ _u ∈ P, Real.log (X : ℝ) := by
      apply sum_le_sum
      intro u hu
      have hI := mem_Ioc.mp (hU u (mem_filter.mp hu).1)
      exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega))
    _ = (P.card : ℝ) * Real.log (X : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub)) (Real.log_natCast_nonneg _)

private theorem blockCount_le {z X : ℕ} (hz : 2 ≤ z) (hzX : z ≤ X) (hT : 1 ≤ Real.log (X : ℝ)) :
    (FareyBrun.blockCount z : ℝ) ≤ 4 * Real.log (X : ℝ) := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hT₂ : 0 < Real.log 2 := by linarith only [h2]
  have hZ := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < z)) (Nat.cast_le.mpr hzX)
  have hDiv : Real.log (z : ℝ) / Real.log 2 ≤ 2 * Real.log (X : ℝ) := by
    apply (div_le_iff₀ hT₂).mpr
    nlinarith only [hZ, mul_nonneg (sub_nonneg.mpr h2) (zero_le_one.trans hT)]
  have hc := Nat.ceil_lt_add_one (div_nonneg (Real.log_natCast_nonneg z) hT₂.le)
  unfold FareyBrun.blockCount
  push_cast
  linarith only [hDiv, hc, hT]

def roughExponent : ℝ := 1 / 5000

/-- An unconditional true-prime count at a fixed power cutoff in every
hard target of the original physical window. -/
theorem fixed_cut_prime_supply : FixedCutPrimeSupply roughExponent := by
  obtain ⟨C, hC, hBV⟩ := eventually_weighted_class_error 10
  obtain ⟨k, hk, hMertens⟩ := Chen39CofactorDensityScale.wheel_primeProduct_lower
  obtain ⟨cV, hcV, hV⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  let k₀ := k * roughExponent / 46080
  have hκ : 0 < roughExponent := by norm_num [roughExponent]
  have hk₀ : 0 < k₀ := by dsimp [k₀]; positivity
  refine ⟨k₀, hk₀, ?_⟩
  let castT := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp castT
  have hp := (tendsto_rpow_atTop hκ).comp castT
  have hLo := ((tendsto_rpow_atTop (by norm_num [roughExponent] : 0 < 1 - roughExponent)).comp castT).eventually_ge_atTop 7
  have hLvl := ((tendsto_rpow_atTop (by norm_num [roughExponent] : 0 < 9 / 20 - 2064 * roughExponent)).comp
    castT).eventually_ge_atTop 210
  filter_upwards [eventually_ge_atTop (480 : ℕ), hBV, hp.eventually_ge_atTop 7, hLo, hLvl,
    hLog.eventually_ge_atTop 1, hLog.eventually_ge_atTop (9 * C / (k₀ * cV))]
    with X hX hBV hFloor hLow hLvl hT hLarge n hn
  let z := powerFloor X roughExponent
  let T := Real.log (X : ℝ)
  change 1 ≤ T at hT
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hX₀ : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz₇ : 7 ≤ z := Nat.le_floor hFloor
  have hzR : (z : ℝ) ≤ (X : ℝ) ^ roughExponent := Nat.floor_le (by positivity)
  have hzL : z ≤ X / 6 := by
    change 7 ≤ (X : ℝ) ^ (1 - roughExponent) at hLow
    have hLow' := mul_le_mul_of_nonneg_right hLow (Real.rpow_nonneg hX₀.le roughExponent)
    rw [← Real.rpow_add hX₀, sub_add_cancel, Real.rpow_one] at hLow'
    have hx7 : (X : ℝ) ≤ 7 * ((X / 6 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 7 * (X / 6) by omega)
    exact Nat.cast_le.mp (by linarith only [hx7, hLow', hzR] : (z : ℝ) ≤ ((X / 6 : ℕ) : ℝ))
  have hzX : z ≤ X := hzL.trans (Nat.div_le_self ..)
  have hLevel : 210 * z ^ (8 * (256 + 2)) ≤ ⌊(X : ℝ) ^ (9 / 20 : ℝ)⌋₊ := by
    apply Nat.le_floor
    push_cast
    calc
      _ ≤ (210 : ℝ) * (((X : ℝ) ^ roughExponent) ^ 2064) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg z) hzR 2064) (by norm_num)
      _ = (210 : ℝ) * (X : ℝ) ^ (2064 * roughExponent) := by
        rw [← Real.rpow_mul_natCast hX₀.le]
        norm_num only [Nat.cast_ofNat, mul_comm roughExponent (2064 : ℝ)]
      _ ≤ (X : ℝ) ^ (9 / 20 - 2064 * roughExponent) * (X : ℝ) ^ (2064 * roughExponent) :=
        mul_le_mul_of_nonneg_right hLvl (by positivity)
      _ = _ := by rw [← Real.rpow_add hX₀, sub_add_cancel]
  obtain ⟨a, ha, haC, haProp⟩ := companion_crt_class n ({7} : Finset ℕ) (by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    decide)
  have ha' : a < 210 ∧ Nat.Coprime a 210 := by simpa using And.intro ha haC
  have hWheel (u : ℕ) (hu : u ≡ a [MOD 210]) : u % 30 = 11 ∧
      (5 : ZMod 7) * (u : ZMod 7) ∉ companionRoots n 7 := by
    have h := haProp u (by simpa using hu)
    exact ⟨h.1, h.2 7 (mem_singleton_self _)⟩
  have hLU : X / 6 ≤ 7 * X / 40 := by omega
  have hSieve := finite_five_companion_lower (X := X) (n := n) (by omega : 2 ≤ z) ha'.1 ha'.2 hLU hLevel
  have hWheelProd : k * roughExponent * T ≤ primeProduct (z.primesLE \ (7 : ℕ).primesLE) := by
    have hY := Real.log_le_log (Real.rpow_pos_of_pos hX₀ roughExponent)
      (Nat.lt_floor_add_one ((X : ℝ) ^ roughExponent)).le
    rw [Real.log_rpow hX₀] at hY
    apply le_trans _ (hMertens z hz₇)
    have ht : roughExponent * T ≤ Chen39CofactorDensityScale.scaleLog z := by
      unfold Chen39CofactorDensityScale.scaleLog
      change roughExponent * T ≤ Real.log ((z : ℝ) + 1) at hY
      linarith only [hY]
    calc
      _ = k * (roughExponent * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hk.le
  let V := density (rightRoots n) z
  have hVP : 0 ≤ V := (Chen39CofactorCommonDensity.commonDensity_bounds n z).1
  have hUnit : V * (k * roughExponent * T) ≤ unitProduct n z := by
    rw [unitProduct_eq]
    exact mul_le_mul_of_nonneg_left hWheelProd hVP
  have hLen := cofactor_window_length (X := X) (by omega)
  have hMain : 2 * (k₀ * (X : ℝ) * V * T) ≤
      (((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ)) / 48 * unitProduct n z / 2 := by
    calc
      _ = ((X : ℝ) / 240) / 48 * (V * (k * roughExponent * T)) / 2 := by dsimp [k₀]; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul (div_le_div_of_nonneg_right hLen (by norm_num)) hUnit
          (mul_nonneg hVP (by positivity))
          (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLU)) (by norm_num))
  have hBlocks : (FareyBrun.blockCount z : ℝ) ≤ 4 * T := blockCount_le (by omega : 2 ≤ z) hzX hT
  have hBudget := hBV z hzX 210 (by decide)
  have hErr : (1 + 2 * (FareyBrun.blockCount z : ℝ)) *
      (∑ d ∈ bvModuli z ⌊(X : ℝ) ^ (9 / 20 : ℝ)⌋₊ 210,
        (5 : ℝ) ^ d.primeFactors.card * classError (X / 6) (7 * X / 40) (210 * d)) ≤
      k₀ * (X : ℝ) * V * T := by
    have hBig : 9 * C ≤ (k₀ * cV) * T ^ 4 := by
      have ht : T ≤ T ^ 4 := by
        conv_lhs => rw [← pow_one T]
        exact pow_le_pow_right₀ hT (by decide)
      exact ((div_le_iff₀ (mul_pos hk₀ hcV)).mp hLarge).trans
        (by simpa [mul_comm] using mul_le_mul_of_nonneg_left ht (mul_nonneg hk₀.le hcV.le))
    have hFloorV : cV / T ^ 6 ≤ V := hV X n z (by omega) hzX hT
    calc
      _ ≤ 9 * T * (C * (X : ℝ) / T ^ 10) := by
        apply mul_le_mul (by linarith only [hBlocks, hT]) hBudget _ (by positivity)
        exact sum_nonneg (fun d _ => mul_nonneg (by positivity) (classError_nonneg ..))
      _ = (9 * C) * ((X : ℝ) / T ^ 10) * T := by ring
      _ ≤ ((k₀ * cV) * T ^ 4) * ((X : ℝ) / T ^ 10) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBig (by positivity)) hT₀.le
      _ = k₀ * (X : ℝ) * (cV / T ^ 6) * T := by
        rw [show (10 : ℕ) = 4 + 6 by decide, pow_add]
        field_simp [hT₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFloorV (by positivity)) hT₀.le
  have hMass : k₀ * (X : ℝ) * V * T ≤ weightedMass X n z a := by
    linarith only [hSieve, hMain, hErr]
  have hCount := hMass.trans (weighted_mass_le_count hX hn hzL ha'.1 hWheel)
  exact le_of_mul_le_mul_right hCount hT₀

#print axioms fixed_cut_prime_supply

theorem true_left_chen_and_prime_cofactor :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3 * (3 * X / 5)) Q
        let Z := powerFloor X roughExponent
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ hardTargets X, n ∉ E →
            c * (X : ℝ) / Real.log (X : ℝ) ^ 6 ≤ ((chenRow (fixedPrimeRight X Z) X n w).card : ℝ) :=
  prime_cofactor_chens_log_six_of_fixed_cut_supply (by norm_num [roughExponent] : 0 < roughExponent)
    (by norm_num [roughExponent] : roughExponent ≤ 1) fixed_cut_prime_supply

#print axioms true_left_chen_and_prime_cofactor

private theorem factor_count_lt_of_clean_power {X t k : ℕ} (hk : 0 < k)
    (ht : 0 < t) (hSize : t ≤ X) (hClean : Clean (powerFloor X (1 / (k : ℝ))) t) :
    t.primeFactorsList.length < k := by
  let z := powerFloor X (1 / (k : ℝ))
  have hCop : t.Coprime (_root_.primorial z) := by
    by_contra h
    obtain ⟨p, hp, hpT, hpZ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact hClean p (Nat.mem_primesLE.mpr ⟨hp.dvd_primorial_iff.mp hpZ, hp⟩) hpT
  have hX₀ : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hFloor : (X : ℝ) ^ (1 / (k : ℝ)) < ((z + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, z, powerFloor] using
      Nat.lt_floor_add_one ((X : ℝ) ^ (1 / (k : ℝ)))
  have hZ : X < (z + 1) ^ k := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_pow]
    calc
      _ = ((X : ℝ) ^ (1 / (k : ℝ))) ^ k := by
        rw [← Real.rpow_mul_natCast hX₀, div_mul_cancel₀ _ hk₀.ne', Real.rpow_one]
      _ < _ := pow_lt_pow_left₀ hFloor (Real.rpow_nonneg hX₀ _) hk.ne'
  exact ChenSixRoughWindow.rough_factor_count_lt ht hCop (hSize.trans_lt hZ)

/-- Every counted right endpoint has a uniformly bounded number of
prime factors in its shift, with multiplicity. -/
theorem right_shift_omega_le {X q : ℕ} (hX : 480 ≤ X)
    (hq : q ∈ fixedPrimeRight X (powerFloor X roughExponent)) :
    (q + 6).primeFactorsList.length ≤ 4999 := by
  obtain ⟨_, _, _, hClean, u, hu, _, _, _, hEq⟩ := fixed_prime_right_support hX hq
  have hSize : q + 6 ≤ X := by
    have hU := (mem_Ioc.mp hu).2
    omega
  have hLen : (q + 6).primeFactorsList.length < 5000 :=
    factor_count_lt_of_clean_power (by omega) (by omega) hSize
      (by simpa only [roughExponent, Nat.cast_ofNat] using hClean)
  exact Nat.le_of_lt_succ hLen

#print axioms right_shift_omega_le

end
end Chen39CofactorRoughSupply
