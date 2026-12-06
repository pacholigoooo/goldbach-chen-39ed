import Chen39ReverseFareyBrun
import Chen39CofactorP3RowContext
import Chen39MarkedBandUpper
import Chen39MixedBV

/-! Unmarked affine BV rows and the full-window small-prime excess. -/

namespace Chen39P2BasicRowBudget

open Finset Filter FareyBrun ErdosStraus.BrunHooley GoldbachRoughFifth
open Chen39CofactorBrunWeights Chen39CofactorBVRows Chen39CofactorBVWeight
open Chen39CofactorMarkedBV Chen39CofactorP4Hybrid Chen39CofactorP4Rank
open Chen39CofactorRoughSupply Chen39CofactorP4Supply Chen39CofactorP3RowContext
open Chen39LinearSieveAudit Chen39ReverseFareyBrun Chen39ReverseBlockWeights
open Chen39TripleSwitch (sevenClass seven_class_units)
open scoped Classical Topology

open private Chen39CofactorP4Supply.accepts Chen39CofactorP4Supply.prime_coprime_wheel
  from Chen39CofactorP4Supply
open private Chen39CofactorRoughSupply.roots Chen39CofactorRoughSupply.roots_card_le
  Chen39CofactorRoughSupply.roots_nonzero Chen39CofactorRoughSupply.good_wheel
  from Chen39CofactorRoughSupply
open private Chen39CofactorP3RowContext.band_divisor_properties
  Chen39CofactorP3RowContext.mem_bvModuli_of_squarefree from Chen39CofactorP3RowContext
open private Chen39ReverseFareyBrun.farey_blocks_subset Chen39ReverseFareyBrun.local_mass_bounds
  Chen39ReverseFareyBrun.block_mass_bound Chen39ReverseFareyBrun.product_blocks_eq_density
  from Chen39ReverseFareyBrun

noncomputable section

def fwdFareyWeight (n K w u : ℕ) : ℝ :=
  FareyBrun.box (fareyBlocks w)
    (fun p => if (u : ZMod p) ∈ Chen39CofactorRoughSupply.roots n p then 1 else 0) (evenRank K w)

set_option maxHeartbeats 900000 in
private theorem finite_basic_rows {X n K w Z cap : ℕ} (_hX : 480 ≤ X) (hw : 7 ≤ w)
    (hwX : w ≤ X) (hZX : Z ≤ X) (hZ : 1 ≤ Z)
    (hCap : 210 * fareyLevel K w * Z ^ 4 ≤ cap) :
    let U := wheelRow 210 (sevenClass n) (X / 6) (7 * X / 40)
    let H := (((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ)) / ((210 : ℕ).totient : ℝ)
    let M := H * forwardFareyModel n K w
    let J := ∑ d ∈ bvModuli X cap 210,
      (5 : ℝ) ^ d.primeFactors.card * classError (X / 6) (7 * X / 40) (210 * d)
    let e := lowRankError K
    Chen39MarkedBandUpper.error w Z (Z ^ 4) U (fun u => bvPrimeWeight u * fwdFareyWeight n K w u) M ≤ J ∧
      smallGap U bvPrimeWeight (fwdFareyWeight n K w) (Chen39CofactorP4Supply.accepts n w) ≤
        H * smallSiftDensity n w * (Real.exp e - 1 + e * Real.exp e) +
          (2 + 2 * (blockCount w : ℝ)) * J := by
  intro A H M J e
  let L := X / 6
  let U := 7 * X / 40
  let a := sevenClass n
  let R := Chen39CofactorRoughSupply.roots n
  let m := blockCount w
  let P := fareyBlocks w
  let k := evenRank K w
  let r := fun j : Fin m => FareyBrun.rank K j.val
  let g := primeLocalMass R
  let hit := fun (p u : ℕ) => (u : ZMod p) ∈ R p
  let S := ((w.primesLE.prod id).divisors).filter (fun d => d ≤ fareyLevel K w)
  let G := bvModuli X cap 210
  let T := (bandProduct w Z).divisors.filter (· < Z ^ 4)
  have ha : a < 210 := by unfold a sevenClass; split <;> decide
  have haC : a.Coprime 210 := (seven_class_units n).1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hLU : L ≤ U := by dsimp [L, U]; omega
  have hH : 0 ≤ H := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hLU)) (by positivity)
  have hw₂ : 2 ≤ w := (by decide : 2 ≤ 7).trans hw
  have hCover : univ.biUnion P = FareyBrun.good 210 w := block_cover 210 w hw₂
  have hSep : Pairwise (fun i j => Disjoint (P i) (P j)) := block_disjoint 210 w hw₂
  have hRoot (p : ℕ) : (R p).card ≤ 5 ∧ ∀ v ∈ R p, v ≠ 0 :=
    ⟨Chen39CofactorRoughSupply.roots_card_le n p, fun _ hv => Chen39CofactorRoughSupply.roots_nonzero hv⟩
  have hP (j : Fin m) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ (210 : ℕ).Coprime p ∧ p ≤ w := by
    obtain ⟨hpP, hp₇, hpw⟩ := mem_smallPrimes.mp (Chen39ReverseFareyBrun.farey_blocks_subset j hp)
    exact ⟨hpP, Chen39CofactorP4Supply.prime_coprime_wheel hpP hp₇, hpw⟩
  have hMassEq (j : Fin m) (p : ℕ) (hp : p ∈ P j) : g p = reverseLocalMass n p := by
    obtain ⟨hpP, hp₇, _⟩ := mem_smallPrimes.mp (Chen39ReverseFareyBrun.farey_blocks_subset j hp)
    exact (same_local_mass n hpP hp₇).symm
  have hMass (j : Fin m) (p : ℕ) (hp : p ∈ P j) : 0 ≤ g p ∧ g p ≤ 4 / 5 := by
    rw [hMassEq j p hp]
    obtain ⟨h₀, h₁, _⟩ := Chen39ReverseFareyBrun.local_mass_bounds (n := n)
      (Chen39ReverseFareyBrun.farey_blocks_subset j hp)
    exact ⟨h₀, h₁⟩
  have hMassSum (j : Fin m) : ∑ p ∈ P j, g p ≤ 24 :=
    (sum_congr rfl (hMassEq j)).trans_le (Chen39ReverseFareyBrun.block_mass_bound n w hw₂ j)
  have hDensity : (∏ j : Fin m, ∏ p ∈ P j, (1 - g p)) = smallSiftDensity n w := by
    rw [← Chen39ReverseFareyBrun.product_blocks_eq_density n w hw₂]
    exact prod_congr rfl fun j _ => prod_congr rfl fun p hp => congrArg (1 - ·) (hMassEq j p hp)
  have hSupp (k' : Fin m → ℕ) (hk' : ∀ j, k' j ≤ 2 * r j + 1) :
      ∀ f ∈ choices P k', selectedProduct f ∈ S := by
    intro f hf
    have hPr : selected f ⊆ w.primesLE := by
      intro p hp
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
      obtain ⟨hpP, _, hpw⟩ := hP j p ((mem_choices.mp hf j).1 hj)
      exact Nat.mem_primesLE.mpr ⟨hpw, hpP⟩
    have hLevel := rank_support K P hSep (z := (w : ℝ))
      (by exact_mod_cast (show 1 ≤ w by omega)) (fun j p hp => (mem_filter.mp hp).2.2) k' hk' hf
    have hBound : selectedProduct f ≤ fareyLevel K w := by exact_mod_cast hLevel
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ id hPr,
      (prod_pos (fun p hp => (Nat.prime_of_mem_primesLE hp).pos)).ne'⟩, hBound⟩
  have hPrimSq : Squarefree (w.primesLE.prod id) := by
    rw [show w.primesLE.prod id = ∏ p ∈ w.primesLE, p from rfl, ← primorial_eq_prod_primesLE]
    exact squarefree_primorial w
  have hSmallPos (d : ℕ) (hd : d ∈ S) : 0 < d := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have hSmallPF (d : ℕ) (hd : d ∈ S) (p : ℕ) (hp : p ∈ d.primeFactors) : p ≤ w := by
    have hp' := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hPrimSq.ne_zero hp
    have hFactors : (w.primesLE.prod id).primeFactors = w.primesLE :=
      Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primesLE hp)
    rw [hFactors] at hp'
    exact Nat.le_of_mem_primesLE hp'
  have hJoin (d : ℕ) (hd : d ∈ S) (t : ℕ) (ht : Squarefree t)
      (hPt : ∀ p ∈ t.primeFactors, w < p ∧ p ≤ X) (htLevel : t ≤ Z ^ 4) : d * t ∈ G := by
    have hdSq := hPrimSq.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
    have hC : d.Coprime t := by
      by_contra hn
      obtain ⟨p, hp, hpd, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact ((hPt p (hp.mem_primeFactors hpt ht.ne_zero)).1).not_ge
        (hSmallPF d hd p (hp.mem_primeFactors hpd hdSq.ne_zero))
    apply Chen39CofactorP3RowContext.mem_bvModuli_of_squarefree ((Nat.squarefree_mul hC).mpr ⟨hdSq, ht⟩)
    · intro p hp
      rw [Nat.primeFactors_mul hdSq.ne_zero ht.ne_zero] at hp
      rcases mem_union.mp hp with hp | hp
      · exact (hSmallPF d hd p hp).trans hwX
      · exact (hPt p hp).2
    · rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left 210 (mem_filter.mp hd).2) htLevel).trans hCap
  have hT (t : ℕ) (ht : t ∈ T) : Squarefree t ∧ ∀ p ∈ t.primeFactors, w < p ∧ (210 : ℕ).Coprime p := by
    obtain ⟨hSq, hPF⟩ := Chen39CofactorP3RowContext.band_divisor_properties (mem_filter.mp ht).1
    refine ⟨hSq, fun p hp => ?_⟩
    obtain ⟨hpP, hpw, _⟩ := hPF p hp
    exact ⟨hpw, Chen39CofactorP4Supply.prime_coprime_wheel hpP (hw.trans_lt hpw)⟩
  have hTJoin (d : ℕ) (hd : d ∈ S) (t : ℕ) (ht : t ∈ T) : d * t ∈ G := by
    obtain ⟨hSq, hPF⟩ := Chen39CofactorP3RowContext.band_divisor_properties (mem_filter.mp ht).1
    exact hJoin d hd t hSq (fun p hp => ⟨(hPF p hp).2.1, (hPF p hp).2.2.le.trans hZX⟩)
      (mem_filter.mp ht).2.le
  have hAP (j : Fin m) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ (210 : ℕ).Coprime p :=
    ⟨(hP j p hp).1, (hP j p hp).2.1⟩
  have hUpperEq (u : ℕ) :
      (fun p => @ite ℝ (hit p u) (Classical.propDecidable (hit p u)) 1 0) =
        (fun p => if (u : ZMod p) ∈ R p then 1 else 0) := by
    funext p
    by_cases hp : hit p u
    · have hh : (u : ZMod p) ∈ R p := hp
      simp only [ite_eq_left hp, ite_eq_left hh]
    · have hh : (u : ZMod p) ∉ R p := hp
      simp only [ite_eq_right hp, ite_eq_right hh]
  have hBoxRound (k' : Fin m → ℕ) (hk' : ∀ j, k' j ≤ 2 * r j + 1) :
      |(∑ u ∈ A, bvPrimeWeight u * FareyBrun.box P
        (fun p => @ite ℝ (hit p u) (Classical.propDecidable (hit p u)) 1 0) k') -
        H * FareyBrun.box P g k'| ≤ J := by
    have hOne : 1 ≤ Z ^ 4 := one_le_pow₀ hZ
    have hh := Chen39CofactorJointBV.joint_box_remainders ha haC hLU P k' S {1} G R hRoot
      hAP hSep (hSupp k' hk')
      (fun d _ t ht => by obtain rfl := mem_singleton.mp ht; exact Nat.coprime_one_right d)
      hSmallPos (fun t ht => by obtain rfl := mem_singleton.mp ht; norm_num)
      (fun d hd t ht => by obtain rfl := mem_singleton.mp ht; exact hJoin d hd 1 squarefree_one (by simp) hOne)
    simpa only [sum_singleton, Nat.primeFactors_one, Finset.notMem_empty, false_implies,
      forall_true_iff, Finset.filter_true, prod_empty, mul_one, L, U, a, H, hit, g, A, J, G] using hh
  have hGap : smallGap A bvPrimeWeight (fwdFareyWeight n K w) (Chen39CofactorP4Supply.accepts n w) ≤
      H * smallSiftDensity n w * (Real.exp e - 1 + e * Real.exp e) + (2 + 2 * (m : ℝ)) * J := by
    have hLocal (j : Fin m) (p : ℕ) (hp : p ∈ P j) : 0 ≤ g p ∧ g p < 1 :=
      ⟨(hMass j p hp).1, (hMass j p hp).2.trans_lt (by norm_num)⟩
    have hTail := farey_rank_tail K P g hMass hMassSum
    have hPrimeWeight (u : ℕ) : 0 ≤ bvPrimeWeight u := by unfold bvPrimeWeight; split_ifs <;> positivity
    have hh := Chen39CofactorBrunGap.observed_box_gap A bvPrimeWeight (fun u _ => hPrimeWeight u)
      P hit r g hH hLocal hTail hBoxRound
    dsimp only at hh
    rw [hDensity, hCover] at hh
    have hObs : (∑ u ∈ A, bvPrimeWeight u *
        (FareyBrun.box P (fun p => @ite ℝ (hit p u) (Classical.propDecidable (hit p u)) 1 0) k -
          @ite ℝ (∀ p ∈ FareyBrun.good 210 w, ¬ hit p u)
            (Classical.propDecidable (∀ p ∈ FareyBrun.good 210 w, ¬ hit p u)) 1 0)) =
        smallGap A bvPrimeWeight (fwdFareyWeight n K w) (Chen39CofactorP4Supply.accepts n w) := by
      unfold smallGap
      apply sum_congr rfl
      intro u _
      rw [hUpperEq u]
      have hBox : FareyBrun.box P (fun p => if (u : ZMod p) ∈ R p then 1 else 0) k =
          fwdFareyWeight n K w u := rfl
      rw [hBox]
      have hAccept : (∀ p ∈ FareyBrun.good 210 w, ¬ hit p u) ↔ Chen39CofactorP4Supply.accepts n w u := Iff.rfl
      by_cases hu : Chen39CofactorP4Supply.accepts n w u
      · simp only [smallIndicator, ite_eq_left hu, ite_eq_left (hAccept.mpr hu)]
      · have h := fun h => hu (hAccept.mp h)
        simp only [smallIndicator, ite_eq_right hu, ite_eq_right h]
    rw [← hObs]
    exact hh
  have hError : Chen39MarkedBandUpper.error w Z (Z ^ 4) A
      (fun u => bvPrimeWeight u * fwdFareyWeight n K w u) M ≤ J := by
    have hh := @affine_divisor_box_remainders m 210 a L U w ha haC hLU hL hw P k S T G R
      hRoot hP hSep (hSupp k (fun _ => Nat.le_succ _)) hSmallPos hSmallPF hT hTJoin
    simpa only [Chen39MarkedBandUpper.error, ← sum_filter, T, L, U, a, H, M, A, J, G,
      fwdFareyWeight, forwardFareyModel, P, R, k] using hh
  exact ⟨hError, hGap⟩

set_option maxHeartbeats 1200000 in
/-- The exact positive rows and all the box comparisons for the low-prime
excess are covered by the same arbitrary-log-power BV budget. -/
theorem basic_row_budget (K B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      let w := sharedCut K X
      let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
      let U := wheelRow 210 (sevenClass n) (X / 6) (7 * X / 40)
      let H := (((7 * X / 40 : ℕ) : ℝ) - ((X / 6 : ℕ) : ℝ)) / ((210 : ℕ).totient : ℝ)
      let M := H * forwardFareyModel n K w
      let E := C * (X : ℝ) / Real.log (X : ℝ) ^ B
      let e := lowRankError K
      Chen39MarkedBandUpper.error w Z (Z ^ 4) U (fun u => bvPrimeWeight u * fwdFareyWeight n K w u) M ≤ E ∧
        smallGap U bvPrimeWeight (fwdFareyWeight n K w) (Chen39CofactorP4Supply.accepts n w) ≤
          H * smallSiftDensity n w * (Real.exp e - 1 + e * Real.exp e) +
            (2 + 2 * (blockCount w : ℝ)) * E := by
  obtain ⟨C, hC, hBV⟩ := Chen39MixedBV.weighted_class_error (θ := 999 / 2000)
    (by norm_num) (by norm_num) 5 B
  refine ⟨C, hC, ?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hGap₁ := ((tendsto_rpow_atTop (show (0 : ℝ) < 9 / 1000 by norm_num)).comp hNat).eventually_ge_atTop 2
  have hGap₂ := ((tendsto_rpow_atTop (show (0 : ℝ) < 99 / 1000 by norm_num)).comp hNat).eventually_ge_atTop 210
  filter_upwards [hBV, shared_cut_eventually K, hGap₁, hGap₂, eventually_ge_atTop (480 : ℕ)]
    with X hBV_X hw hGap₁X hGap₂X hX n
  dsimp only
  let w := sharedCut K X
  let Z := ⌈(X : ℝ) ^ (91 / 1000 : ℝ)⌉₊
  let cap := ⌊(X : ℝ) ^ (999 / 2000 : ℝ)⌋₊
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hX₀ : 0 < (X : ℝ) := zero_lt_one.trans_le hX₁
  have hwX : w ≤ X := hw.2.1.le.trans (Nat.ceil_le.mpr (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX₁ (show (1 / 11 : ℝ) ≤ 1 by norm_num)))
  have hZX : Z ≤ X := Nat.ceil_le.mpr (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX₁ (show (91 / 1000 : ℝ) ≤ 1 by norm_num))
  have hpow : 1 ≤ (X : ℝ) ^ (91 / 1000 : ℝ) := Real.one_le_rpow hX₁ (by norm_num)
  have hZ₁ : 1 ≤ Z := by exact_mod_cast hpow.trans (Nat.le_ceil _)
  have hZcap : (Z : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
    change 2 ≤ (X : ℝ) ^ (9 / 1000 : ℝ) at hGap₁X
    calc
      _ ≤ (X : ℝ) ^ (91 / 1000 : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 2 * (X : ℝ) ^ (91 / 1000 : ℝ) := by linarith only [hpow]
      _ ≤ (X : ℝ) ^ (9 / 1000 : ℝ) * (X : ℝ) ^ (91 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right hGap₁X (by positivity)
      _ = _ := by rw [← Real.rpow_add hX₀]; norm_num
  have hZLevel : (Z : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) := by
    calc
      _ ≤ ((X : ℝ) ^ (1 / 10 : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hZcap _
      _ = _ := by rw [← Real.rpow_mul_natCast hX₀.le]; norm_num
  have hCap : 210 * fareyLevel K w * Z ^ 4 ≤ cap := by
    apply Nat.le_floor
    push_cast
    change 210 ≤ (X : ℝ) ^ (99 / 1000 : ℝ) at hGap₂X
    calc
      _ ≤ ((X : ℝ) ^ (99 / 1000 : ℝ) * (X : ℝ) ^ (1 / 2000 : ℝ)) * (X : ℝ) ^ (2 / 5 : ℝ) :=
        mul_le_mul (mul_le_mul hGap₂X (shared_cut_level K X) (Nat.cast_nonneg _) (by positivity))
          hZLevel (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hX₀, ← Real.rpow_add hX₀,
          show (99 / 1000 : ℝ) + 1 / 2000 + 2 / 5 = 999 / 2000 by norm_num]
  have h := finite_basic_rows (n := n) hX hw.1 hwX hZX hZ₁ hCap
  have hJ := hBV_X X le_rfl 210 (by decide)
  exact ⟨h.1.trans hJ, h.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJ (by positivity)))⟩

#print axioms basic_row_budget

end
end Chen39P2BasicRowBudget
