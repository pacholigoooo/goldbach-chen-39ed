import Chen39CofactorRoughSupply
import Chen39CofactorP4Rows
import Chen39CofactorBrunGap
import Chen39CofactorP4Rank
import Chen39CofactorP4Scale

namespace Chen39CofactorP4Supply

open Finset Filter FareyBrun ErdosStraus.BrunHooley GoldbachRoughFifth
open Chen39CofactorBrunWeights Chen39CofactorBVRows Chen39CofactorBVWeight
open Chen39CofactorJointBV Chen39CofactorP4Hybrid Chen39CofactorP4Rows
open Chen39CofactorRoughSupply Chen39LinearSieveAudit
open Chen39CofactorPrimeSieve Chen39CofactorRoughTransfer Chen39CofactorChenCore
open ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.WindowModel
open QuantRowsToJoint39FourMoment (rightRoots)
open scoped Classical Topology
noncomputable section

open private Chen39CofactorRoughSupply.roots Chen39CofactorRoughSupply.roots_card_le
  Chen39CofactorRoughSupply.roots_nonzero Chen39CofactorRoughSupply.good_wheel
  Chen39CofactorRoughSupply.unitProduct Chen39CofactorRoughSupply.unitProduct_eq
  Chen39CofactorRoughSupply.unitProduct_nonneg from Chen39CofactorRoughSupply
open private Chen39CofactorRoughSupply.blockCount_le from Chen39CofactorRoughSupply
open private Chen39CofactorDensityScale.scaleLog from Chen39CofactorDensityScale

private def accepts (n y u : ℕ) : Prop :=
  ∀ p ∈ FareyBrun.good 210 y, (u : ZMod p) ∉ Chen39CofactorRoughSupply.roots n p

private def cofactorMass (X n y base a : ℕ) : ℝ :=
  ∑ u ∈ survivors y (base ^ 5) (wheelRow 210 a (X / 6) (7 * X / 40)) (accepts n y), bvPrimeWeight u

private def totalError (X z D : ℕ) : ℝ :=
  ∑ d ∈ bvModuli z D 210, (5 : ℝ) ^ d.primeFactors.card * classError (X / 6) (7 * X / 40) (210 * d)

private def rowLength (X : ℕ) : ℝ := (((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ)) / 48

private theorem prime_coprime_wheel {p : ℕ} (hp : p.Prime) (h : 7 < p) : Nat.Coprime 210 p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  change p ∣ (2 * 3 * 5) * 7 at hd
  have hSmall : ∀ a : ℕ, 0 < a → a ≤ 7 → ¬p ∣ a := fun a h₀ h₁ =>
    Nat.not_dvd_of_pos_of_lt h₀ (h₁.trans_lt h)
  simp only [hp.dvd_mul, hSmall 2 (by decide) (by decide), hSmall 3 (by decide) (by decide),
    hSmall 5 (by decide) (by decide), hSmall 7 (by decide) (by decide), or_self] at hd

set_option maxHeartbeats 3000000 in
/-- The actual two-stage sieve, before the asymptotic choice of rank.
The only deduction from the upper weight is its measured low-band excess. -/
theorem finite_hard_hybrid_mass :
    ∃ c : ℝ, 0 < c ∧ ∃ base₀ : ℕ, ∀ (base y X n a K D : ℕ),
      base₀ ≤ base → 2 ≤ base → 7 ≤ y → y ≤ base ^ 5 → 480 ≤ X → a < 210 → a.Coprime 210 →
      210 * y ^ (8 * (K + 2)) * base ^ 11 ≤ D →
      let e := Real.exp 168 / (2 : ℝ) ^ (2 * K)
      c * rowLength X * Chen39CofactorRoughSupply.unitProduct n y * bandDensity y (base ^ 5) -
        rowLength X * Chen39CofactorRoughSupply.unitProduct n y * (Real.exp e - 1 + e * Real.exp e) -
        (3 + 2 * (FareyBrun.blockCount y : ℝ)) * totalError X (base ^ 5) D ≤ cofactorMass X n y base a := by
  obtain ⟨c, hc, base₀, hLinear⟩ := cofactor_hybrid_lower_at_eleven_fifths
  refine ⟨c, hc, base₀, ?_⟩
  intro base y X n a K D hBase hBase₂ hy hyz hX ha haC hLevel e
  let L := X / 6
  let U := 7 * X / 40
  let A := wheelRow 210 a L U
  let z := base ^ 5
  let R := Chen39CofactorRoughSupply.roots n
  let H := rowLength X
  let T := FareyBrun.blockCount y
  let P := fun j : Fin T => FareyBrun.blocks 210 y j.val
  let hit := fun (p u : ℕ) => (u : ZMod p) ∈ R p
  let r := fun j : Fin T => FareyBrun.rank K j.val
  let k := fun j : Fin T => 2 * r j
  let g := primeLocalMass R
  let V := Chen39CofactorRoughSupply.unitProduct n y
  let J := totalError X z D
  let S := ((y.primesLE.prod id).divisors).filter (fun d => d ≤ y ^ (8 * (K + 2)))
  let G := bvModuli z D 210
  let upper := fun u : ℕ => FareyBrun.box P (fun p => if (u : ZMod p) ∈ R p then 1 else 0) k
  let upperClassical := fun u : ℕ => FareyBrun.box P
    (fun p => @ite ℝ (hit p u) (Classical.propDecidable _) 1 0) k
  let model := H * FareyBrun.box P g k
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
  have hCov : univ.biUnion P = FareyBrun.good 210 y := FareyBrun.block_cover 210 y (by omega)
  have hSep : Pairwise (fun i j => Disjoint (P i) (P j)) := FareyBrun.block_disjoint 210 y (by omega)
  have hLow (p : ℕ) : (R p).card ≤ 5 ∧ ∀ v ∈ R p, v ≠ 0 :=
    ⟨Chen39CofactorRoughSupply.roots_card_le n p, fun _ h => Chen39CofactorRoughSupply.roots_nonzero h⟩
  have hP (j : Fin T) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Nat.Coprime 210 p ∧ 7 < p ∧ p ≤ y := by
    have hm : p ∈ FareyBrun.good 210 y := (mem_filter.mp hp).1
    rw [Chen39CofactorRoughSupply.good_wheel] at hm
    obtain ⟨hpY, hp7⟩ := mem_filter.mp hm
    exact ⟨Nat.prime_of_mem_primesLE hpY, prime_coprime_wheel (Nat.prime_of_mem_primesLE hpY) hp7,
      hp7, Nat.le_of_mem_primesLE hpY⟩
  have hMass (j : Fin T) (p : ℕ) (hp : p ∈ P j) : 0 ≤ g p ∧ g p ≤ 4 / 5 ∧ g p ≤ 6 / (p : ℝ) := by
    obtain ⟨hP, _, h7, _⟩ := hP j p hp
    have hNat : 11 ≤ p := by by_contra! h; interval_cases p <;> norm_num at hP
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
      _ ≤ _ := by linarith only [FareyBrun.block_mass 210 y j.val (by omega : 2 ≤ y)]
  have hV : (∏ j, ∏ p ∈ P j, (1 - g p)) = V := by
    rw [show V = ∏ p ∈ FareyBrun.good 210 y, (1 - g p) from rfl, ← hCov, prod_biUnion]
    exact hSep.set_pairwise _
  have hSupport (k' : Fin T → ℕ) (hk' : ∀ j, k' j ≤ 2 * r j + 1) :
      ∀ f ∈ choices P k', selectedProduct f ∈ S := by
    intro f hf
    have hPr : selected f ⊆ y.primesLE := by
      intro p hp
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
      obtain ⟨hPr, _, _, hY⟩ := hP j p ((mem_choices.mp hf j).1 hj)
      exact Nat.mem_primesLE.mpr ⟨hY, hPr⟩
    have hLevel' := FareyBrun.rank_support K P hSep (z := (y : ℝ))
      (by exact_mod_cast (show 1 ≤ y by omega)) (fun j p hp => (mem_filter.mp hp).2.2) k' hk' hf
    have hBounds : selectedProduct f ≤ y ^ (8 * (K + 2)) := by exact_mod_cast hLevel'
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ id hPr,
      (prod_pos (fun p hp => (Nat.prime_of_mem_primesLE hp).pos)).ne'⟩, hBounds⟩
  have hSmallPos (d : ℕ) (hd : d ∈ S) : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have hSmallPF (d : ℕ) (hd : d ∈ S) (p : ℕ) (hp : p ∈ d.primeFactors) : p ≤ y := by
    have hP : (y.primesLE.prod id).primeFactors = y.primesLE := Nat.primeFactors_prod
      (fun p hp => Nat.prime_of_mem_primesLE hp)
    have h := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
      (prod_pos (fun p hp => (Nat.prime_of_mem_primesLE hp).pos)).ne' hp
    rw [hP] at h
    exact Nat.le_of_mem_primesLE h
  have hJoin (d : ℕ) (hd : d ∈ S) (f : ℕ) (hf : f ∈ (bandProduct y z).divisors)
      (hSize : f < base ^ 11) : d * f ∈ G := by
    have hDisj : Disjoint y.primesLE (bandPrimes y z) := disjoint_left.mpr (fun p hp hp' =>
      ((le_max_right 2 y).trans_lt (mem_bandPrimes.mp hp').2.1).not_ge (Nat.le_of_mem_primesLE hp))
    have hUnion : y.primesLE ∪ bandPrimes y z ⊆ z.primesLE := by
      apply union_subset
      · exact fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hyz, Nat.prime_of_mem_primesLE hp⟩
      · exact filter_subset ..
    have hDiv : y.primesLE.prod id * bandProduct y z ∣ z.primesLE.prod id := by
      have hProd : (y.primesLE ∪ bandPrimes y z).prod id =
          y.primesLE.prod id * bandProduct y z := prod_union hDisj
      rw [← hProd]
      exact Finset.prod_dvd_prod_of_subset _ _ id hUnion
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
      (Nat.dvd_of_mem_divisors hf)).trans hDiv, (prod_pos (fun p hp => (Nat.prime_of_mem_primesLE hp).pos)).ne'⟩, ?_⟩
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 210 (mem_filter.mp hd).2) hSize.le).trans hLevel
  have hLabels : ∀ p ∈ bandPrimes y z, Nat.Coprime 210 p := by
    intro p hp
    obtain ⟨hp, hpY, _⟩ := mem_bandPrimes.mp hp
    exact prime_coprime_wheel hp (((hy.trans (le_max_right 2 y))).trans_lt hpY)
  have hP' (j : Fin T) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Nat.Coprime 210 p :=
    ⟨(hP j p hp).1, (hP j p hp).2.1⟩
  have hRemainder : bandRemainder y base A (fun u => bvPrimeWeight u * upper u) model ≤ J := by
    have h := cofactor_band_remainder_le_joint ha haC hLU hL hy P k S G R hLow
      (fun j p hp => ⟨(hP j p hp).1, (hP j p hp).2.1, (hP j p hp).2.2.2⟩)
      hLabels hSep (hSupport k (fun _ => Nat.le_succ _)) hSmallPos hSmallPF hJoin
    simpa only [hT48, Nat.cast_ofNat, H, rowLength, L, U, model, A, J, totalError, G, g, upper] using h
  have hBoxRound (k' : Fin T → ℕ) (hk' : ∀ j, k' j ≤ 2 * r j + 1) :
      |(∑ u ∈ A, bvPrimeWeight u * FareyBrun.box P (fun p => @ite ℝ (hit p u) (Classical.propDecidable _) 1 0) k') -
        H * FareyBrun.box P g k'| ≤ J := by
    have hOne : 1 ∈ (bandProduct y z).divisors :=
      Nat.mem_divisors.mpr ⟨one_dvd _, (bandProduct_squarefree y z).ne_zero⟩
    have hDOne : 1 < base ^ 11 := one_lt_pow₀ (by omega) (by decide)
    have h := joint_box_remainders ha haC hLU P k' S {1} G R hLow hP' hSep (hSupport k' hk')
      (fun d hd f hf => by obtain rfl := mem_singleton.mp hf; exact Nat.coprime_one_right _)
      hSmallPos (fun f hf => by obtain rfl := mem_singleton.mp hf; norm_num)
      (fun d hd f hf => by obtain rfl := mem_singleton.mp hf; exact hJoin d hd 1 hOne hDOne)
    simpa only [sum_singleton, Nat.primeFactors_one, Finset.notMem_empty, false_implies,
      forall_true_iff, Finset.filter_true, prod_empty, mul_one, hT48, Nat.cast_ofNat,
      H, rowLength, L, U, hit, g, A, J, totalError, G] using h
  have hNonneg (u : ℕ) : 0 ≤ bvPrimeWeight u := by unfold bvPrimeWeight; split_ifs <;> positivity
  have hGood (u : ℕ) :
      (∀ j p, p ∈ P j → ¬ hit p u) ↔ accepts n y u := by
    unfold accepts
    rw [← hCov]
    simp only [mem_biUnion, mem_univ, true_and, hit, R]
    grind
  have hUpper (u : ℕ) : smallIndicator (accepts n y) u ≤ upper u := by
    rw [← hUpperEq]
    simpa only [smallIndicator, hGood u, upperClassical, FareyBrun.box, k] using
      sift_indicator_le_weight P (fun p => hit p u) r
  have hLoc (j : Fin T) (p : ℕ) (hp : p ∈ P j) : 0 ≤ g p ∧ g p < 1 :=
    ⟨(hMass j p hp).1, (hMass j p hp).2.1.trans_lt (by norm_num)⟩
  have hTail := Chen39CofactorP4Rank.farey_rank_tail K P g
    (fun j p hp => ⟨(hMass j p hp).1, (hMass j p hp).2.1⟩) hMassSum
  have hGap : smallGap A bvPrimeWeight upper (accepts n y) ≤
      H * V * (Real.exp e - 1 + e * Real.exp e) + (2 + 2 * (T : ℝ)) * J := by
    have h := Chen39CofactorBrunGap.observed_box_gap A bvPrimeWeight (fun u _ => hNonneg u)
      P hit r g hH hLoc hTail hBoxRound
    dsimp only at h
    rw [hV, hCov] at h
    rw [← hUpperEq]
    exact h
  have hEven : V ≤ FareyBrun.box P g k := by
    rw [← hV, FareyBrun.box]
    exact product_even_truncations_ge_product P g (fun j p hp => ⟨(hLoc j p hp).1, (hLoc j p hp).2.le⟩) r
  have hModel : H * V ≤ model := mul_le_mul_of_nonneg_left hEven hH
  have hBand : 0 ≤ bandDensity y z := by
    unfold bandDensity
    apply prod_nonneg
    intro p hp
    have hpP := (mem_bandPrimes.mp hp).1
    have hp2 : 2 < p := (le_max_left ..).trans_lt (mem_bandPrimes.mp hp).2.1
    rw [progressionDensity_prime hpP]
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2.le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hBound := hLinear base hBase y A bvPrimeWeight upper (accepts n y) model hNonneg hUpper
    ((mul_nonneg hH (Chen39CofactorRoughSupply.unitProduct_nonneg n y)).trans hModel)
  have hMain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hModel hc.le) hBand
  change c * H * V * bandDensity y z - H * V * (Real.exp e - 1 + e * Real.exp e) -
    (3 + 2 * (T : ℝ)) * J ≤ cofactorMass X n y base a
  change c * model * bandDensity y z - bandRemainder y base A (fun u => bvPrimeWeight u * upper u) model -
    smallGap A bvPrimeWeight upper (accepts n y) ≤ cofactorMass X n y base a at hBound
  linarith only [hBound, hMain, hRemainder, hGap]

#print axioms finite_hard_hybrid_mass

def p4Cofactors (X n y z : ℕ) : Finset ℕ :=
  (roughPrimeCofactors X n y).filter (fun u =>
    (5 * u - 2).primeFactorsList.length ≤ 4 ∧ ∀ p ∈ (5 * u - 2).primeFactorsList, z ≤ p)

theorem mem_p4_cofactors {X n y z u : ℕ} :
    u ∈ p4Cofactors X n y z ↔ u ∈ roughPrimeCofactors X n y ∧
      (5 * u - 2).primeFactorsList.length ≤ 4 ∧ ∀ p ∈ (5 * u - 2).primeFactorsList, z ≤ p := by
  simp only [p4Cofactors, mem_filter]

private theorem cofactor_mass_le_card {X n y base a : ℕ} (hX : 480 ≤ X) (hn : n ∈ hardTargets X)
    (hy : 2 ≤ y) (hyX : y ≤ X / 6) (hLarge : X < (base ^ 5) ^ 5) (ha : a < 210)
    (hWheel : ∀ u : ℕ, u ≡ a [MOD 210] → u % 30 = 11 ∧
      (5 : ZMod 7) * (u : ZMod 7) ∉ companionRoots n 7) :
    cofactorMass X n y base a ≤ ((p4Cofactors X n y (base ^ 5)).card : ℝ) * Real.log X := by
  let A := survivors y (base ^ 5) (wheelRow 210 a (X / 6) (7 * X / 40)) (accepts n y)
  let P := A.filter Nat.Prime
  have hSub : P ⊆ p4Cofactors X n y (base ^ 5) := by
    intro u hu
    obtain ⟨huA, hPrime⟩ := mem_filter.mp hu
    obtain ⟨huRow, hAccept, hBand⟩ := mem_filter.mp huA
    have hRough := mem_rough_prime_cofactors_of_wheel_sift hX hn hyX ha hWheel huRow hPrime hAccept
    obtain ⟨huWindow, _, _, _, _, _, hq₆, _, _⟩ := mem_rough_prime_cofactors.mp hRough
    obtain ⟨hL, hU⟩ := mem_Ioc.mp huWindow
    have hEq : 5 * u - 2 = rightOf u + 6 := by unfold rightOf; omega
    have hp4 := cofactor_p4_of_small_and_band hy hLarge (by omega : 0 < 5 * u - 2)
      (by omega : 5 * u - 2 ≤ X) (by rw [hEq]; exact hq₆) hBand
    exact mem_p4_cofactors.mpr ⟨hRough, hp4⟩
  have hLog : cofactorMass X n y base a = ∑ u ∈ P, Real.log (u : ℝ) := by
    change (∑ u ∈ A, bvPrimeWeight u) = ∑ u ∈ A.filter Nat.Prime, Real.log (u : ℝ)
    rw [sum_filter]
    exact sum_congr rfl (fun _ _ => rfl)
  rw [hLog]
  calc
    _ ≤ ∑ _u ∈ P, Real.log (X : ℝ) := by
      apply sum_le_sum
      intro u hu
      obtain ⟨huA, huPrime⟩ := mem_filter.mp hu
      have huU := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp huA).1).1).2
      exact Real.log_le_log (Nat.cast_pos.mpr huPrime.pos) (Nat.cast_le.mpr (by omega))
    _ = (P.card : ℝ) * Real.log (X : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSub)) (Real.log_natCast_nonneg _)

set_option maxHeartbeats 2500000 in
/-- True prime cofactors with four or fewer prime factors in the shifted
form, uniformly on each hard target and its original physical window. -/
theorem eventually_p4_cofactor_supply : ∃ (K : ℕ) (c : ℝ), 0 < c ∧
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ hardTargets X,
      let y := lowCut X K
      let z := hybridBase X ^ 5
      c * (X : ℝ) * density (rightRoots n) y ≤ ((p4Cofactors X n y z).card : ℝ) := by
  obtain ⟨cL, hcL, base₀, hFinite⟩ := finite_hard_hybrid_mass
  obtain ⟨cB, hcB, hBand⟩ := Chen39CofactorP4Scale.eventually_hybrid_band_density
  obtain ⟨K, hRank⟩ := eventually_atTop.mp (Chen39CofactorP4Rank.eventually_rank_gap_le_lowExponent
    (show 0 < cL * cB / 2 by positivity))
  let κ := lowExponent K
  have hκ : 0 < κ := lowExponent_pos K
  let a₀ : ℝ := cL * cB * κ ^ 2
  obtain ⟨M, hM, hEuler⟩ := Chen39CofactorDensityScale.wheel_primeProduct_lower
  obtain ⟨C, hC, hBV⟩ := eventually_weighted_class_error 10
  obtain ⟨cV, hcV, hDensity⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  let b : ℝ := a₀ * M / 46080
  have hb : 0 < b := by dsimp [b, a₀]; positivity
  refine ⟨K, b, hb, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_hybrid_radii K, Chen39CofactorP4Scale.eventually_hybrid_window K,
    hBand K, hybridBase_tendsto.eventually_ge_atTop base₀, hBV, eventually_ge_atTop (480 : ℕ),
    hLog.eventually_ge_atTop 1, hLog.eventually_ge_atTop (11 * C / (b * cV))] with
    X hRadii hWindow hBand hBase hBV hX hT hCost n hn
  let y := lowCut X K
  let base := hybridBase X
  let z := base ^ 5
  let D := ⌊(X : ℝ) ^ (9 / 20 : ℝ)⌋₊
  let T := Real.log (X : ℝ)
  let V := density (rightRoots n) y
  let V₀ := Chen39CofactorRoughSupply.unitProduct n y
  let H := rowLength X
  let e := Chen39CofactorP4Rank.lowRankError K
  change 1 ≤ T at hT
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hX₀ : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hBase₂, _, _, hzPow, _, hLevel⟩ := hRadii
  obtain ⟨hy₇, hyz, hzL⟩ := hWindow
  have hyZ : y ≤ z := (show y ≤ z - 1 from hyz).trans (Nat.sub_le ..)
  have hyX : y ≤ X := (hyZ.trans hzL).trans (Nat.div_le_self ..)
  have hzX : z ≤ X := hzL.trans (Nat.div_le_self ..)
  obtain ⟨a, ha, haC, haProp⟩ := companion_crt_class n ({7} : Finset ℕ) (by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    decide)
  have ha' : a < 210 ∧ Nat.Coprime a 210 := by simpa using And.intro ha haC
  have hWheel (u : ℕ) (hu : u ≡ a [MOD 210]) : u % 30 = 11 ∧
      (5 : ZMod 7) * (u : ZMod 7) ∉ companionRoots n 7 := by
    have h := haProp u (by simpa using hu)
    exact ⟨h.1, h.2 7 (mem_singleton_self _)⟩
  have hMass := hFinite base y X n a K D hBase hBase₂ hy₇ hyZ hX ha'.1 ha'.2 hLevel
  have hLen := cofactor_window_length (X := X) (by omega)
  have hH : (X : ℝ) / 11520 ≤ H := by unfold H rowLength; linarith only [hLen]
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ (X : ℝ) / 11520).trans hH
  have hV₀ : 0 ≤ V₀ := Chen39CofactorRoughSupply.unitProduct_nonneg n y
  have hV : 0 ≤ V := (Chen39CofactorCommonDensity.commonDensity_bounds n y).1
  have hLogY : κ * T ≤ Real.log ((y : ℝ) + 1) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hX₀ κ) (Nat.lt_floor_add_one ((X : ℝ) ^ κ)).le
    rwa [Real.log_rpow hX₀] at h
  have hProd : V * (M * κ * T) ≤ V₀ := by
    have h := hEuler y hy₇
    have h' : M * κ * T ≤ M * Chen39CofactorDensityScale.scaleLog y := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hM.le
      unfold Chen39CofactorDensityScale.scaleLog
      linarith only [hLogY]
    rw [show V₀ = V * primeProduct (y.primesLE \ (7 : ℕ).primesLE) from
      Chen39CofactorRoughSupply.unitProduct_eq n y]
    exact mul_le_mul_of_nonneg_left (h'.trans h) hV
  have hBand' : cB * κ ≤ bandDensity y z := hBand
  have hGap : Real.exp e - 1 + e * Real.exp e ≤ cL * cB / 2 * κ := (hRank K le_rfl).2
  have hNet : cL * cB * κ / 2 ≤ cL * bandDensity y z - (Real.exp e - 1 + e * Real.exp e) := by
    linarith only [mul_le_mul_of_nonneg_left hBand' hcL.le, hGap]
  have hMain : 2 * (b * (X : ℝ) * V * T) ≤
      cL * H * V₀ * bandDensity y z - H * V₀ * (Real.exp e - 1 + e * Real.exp e) := by
    calc
      _ = (cL * cB * κ / 2) * (((X : ℝ) / 11520) * (V * (M * κ * T))) := by
        dsimp [b, a₀]; ring
      _ ≤ (cL * cB * κ / 2) * (H * V₀) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hH hProd (by positivity) hH₀
      _ ≤ (cL * bandDensity y z - (Real.exp e - 1 + e * Real.exp e)) * (H * V₀) :=
        mul_le_mul_of_nonneg_right hNet (mul_nonneg hH₀ hV₀)
      _ = _ := by ring
  have hBlock : (FareyBrun.blockCount y : ℝ) ≤ 4 * T :=
    Chen39CofactorRoughSupply.blockCount_le (by omega) hyX hT
  have hBV' : totalError X z D ≤ C * (X : ℝ) / T ^ 10 := hBV z hzX 210 (by decide)
  have hDebit : (3 + 2 * (FareyBrun.blockCount y : ℝ)) * totalError X z D ≤ b * (X : ℝ) * V * T := by
    have hPow : T ≤ T ^ 4 := by
      conv_lhs => rw [← pow_one T]
      exact pow_le_pow_right₀ hT (by decide)
    have hCost' : 11 * C / (b * cV) ≤ T := hCost
    have hBig : 11 * C ≤ (b * cV) * T ^ 4 :=
      ((div_le_iff₀ (mul_pos hb hcV)).mp hCost').trans
        (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hPow (mul_nonneg hb.le hcV.le))
    have hSmall : cV / T ^ 6 ≤ V := hDensity X n y (by omega) hyX hT
    calc
      _ ≤ 11 * T * (C * (X : ℝ) / T ^ 10) := by
        apply mul_le_mul (by linarith only [hBlock, hT]) hBV' _ (by positivity)
        exact sum_nonneg (fun d _ => mul_nonneg (by positivity) (classError_nonneg ..))
      _ = (11 * C) * ((X : ℝ) / T ^ 10) * T := by ring
      _ ≤ ((b * cV) * T ^ 4) * ((X : ℝ) / T ^ 10) * T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBig (by positivity)) hT₀.le
      _ = b * (X : ℝ) * (cV / T ^ 6) * T := by
        rw [show (10 : ℕ) = 4 + 6 by decide, pow_add]
        field_simp [hT₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by positivity)) hT₀.le
  have hLive : b * (X : ℝ) * V * T ≤ cofactorMass X n y base a := by
    change cL * H * V₀ * bandDensity y z - H * V₀ * (Real.exp e - 1 + e * Real.exp e) -
      (3 + 2 * (FareyBrun.blockCount y : ℝ)) * totalError X z D ≤ _ at hMass
    linarith only [hMass, hMain, hDebit]
  have hCount := cofactor_mass_le_card hX hn (by omega : 2 ≤ y) (hyZ.trans hzL) hzPow ha'.1 hWheel
  exact le_of_mul_le_mul_right (hLive.trans hCount) hT₀

#print axioms eventually_p4_cofactor_supply

end
end Chen39CofactorP4Supply
