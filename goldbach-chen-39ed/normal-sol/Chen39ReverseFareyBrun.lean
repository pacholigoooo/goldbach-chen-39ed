import Chen39ReverseBlockWeights
import Chen39CofactorP4Rank
import Chen39CofactorRoughSupply

/-! The same even Farey--Brun small block in both coordinates of the switch. -/

namespace Chen39ReverseFareyBrun

open Finset Filter FareyBrun ErdosStraus.BrunHooley
open Chen39ReverseBlockWeights Chen39TripleBVCompression Chen39TripleSwitch
open Chen39TripleBVAssembly Chen39TripleBVStockChange
open scoped Classical Topology

open private Chen39CofactorRoughSupply.good_wheel Chen39CofactorRoughSupply.roots
  from Chen39CofactorRoughSupply

noncomputable def fareyBlocks (w : ℕ) (j : Fin (blockCount w)) : Finset ℕ := blocks 210 w j.val

def evenRank (K w : ℕ) (j : Fin (blockCount w)) : ℕ := 2 * FareyBrun.rank K j.val

def fareyLevel (K w : ℕ) : ℕ := w ^ (8 * (K + 2))

private theorem farey_blocks_cover {w : ℕ} (hw : 2 ≤ w) :
    univ.biUnion (fareyBlocks w) = smallPrimes w := by
  exact (block_cover 210 w hw).trans (Chen39CofactorRoughSupply.good_wheel w)

private theorem farey_blocks_subset {w : ℕ} (j : Fin (blockCount w)) : fareyBlocks w j ⊆ smallPrimes w := by
  intro p hp
  have h : p ∈ FareyBrun.good 210 w := (mem_filter.mp hp).1
  rwa [Chen39CofactorRoughSupply.good_wheel] at h

private theorem farey_blocks_disjoint {w : ℕ} (hw : 2 ≤ w) :
    Pairwise (fun j k => Disjoint (fareyBlocks w j) (fareyBlocks w k)) := block_disjoint 210 w hw

private theorem farey_selected_subset {K w : ℕ} {f : Fin (blockCount w) → Finset ℕ}
    (hf : f ∈ choices (fareyBlocks w) (evenRank K w)) : selected f ⊆ smallPrimes w := by
  intro p hp
  obtain ⟨j, _, hp⟩ := mem_biUnion.mp hp
  exact farey_blocks_subset j ((mem_choices.mp hf j).1 hp)

private theorem farey_selected_level {K w : ℕ} (hw : 2 ≤ w) {f : Fin (blockCount w) → Finset ℕ}
    (hf : f ∈ choices (fareyBlocks w) (evenRank K w)) : blockModulus (selected f) ≤ fareyLevel K w := by
  have h := rank_support K (fareyBlocks w) (farey_blocks_disjoint hw)
    (z := (w : ℝ)) (by exact_mod_cast (show 1 ≤ w by omega))
    (fun _ _ hp => (mem_filter.mp hp).2.2) (evenRank K w) (fun _ => Nat.le_succ _) hf
  have h' : ((blockModulus (selected f) : ℕ) : ℝ) ≤ ((fareyLevel K w : ℕ) : ℝ) := by
    simpa only [blockModulus, selectedProduct, fareyLevel, Nat.cast_pow] using h
  exact_mod_cast h'

/-- A selected set contributes only its single inclusion-exclusion sign. -/
noncomputable def fareyUpper (K w : ℕ) (hw : 2 ≤ w) : BlockWeight (smallPrimes w) (fareyLevel K w) where
  terms := (choices (fareyBlocks w) (evenRank K w)).image selected
  coeff Q := (-1 : ℝ) ^ Q.card
  subsets _ hQ := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hQ
    exact farey_selected_subset hf
  level_bound _ hQ := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hQ
    exact farey_selected_level hw hf
  abs_le_one Q _ := by simp [abs_pow]

private theorem selected_blocks_disjoint {K w : ℕ} (hw : 2 ≤ w)
    {f : Fin (blockCount w) → Finset ℕ} (hf : f ∈ choices (fareyBlocks w) (evenRank K w)) :
    Pairwise (fun i j => Disjoint (f i) (f j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  exact disjoint_left.mp (farey_blocks_disjoint hw hij)
    ((mem_choices.mp hf i).1 hi) ((mem_choices.mp hf j).1 hj)

private theorem selected_sign {K w : ℕ} (hw : 2 ≤ w)
    {f : Fin (blockCount w) → Finset ℕ} (hf : f ∈ choices (fareyBlocks w) (evenRank K w)) :
    (-1 : ℝ) ^ (selected f).card = sign f := by
  rw [selected, card_biUnion ((selected_blocks_disjoint hw hf).set_pairwise _), sign,
    prod_pow_eq_pow_sum]

theorem farey_row_polynomial_eq_box (K w : ℕ) (hw : 2 ≤ w) (g : ℕ → ℝ) :
    (∑ Q ∈ (fareyUpper K w hw).terms, (fareyUpper K w hw).coeff Q * ∏ p ∈ Q, g p) =
      FareyBrun.box (fareyBlocks w) g (evenRank K w) := by
  rw [FareyBrun.box, prod_truncation_eq_sum_choices]
  change (∑ Q ∈ (choices (fareyBlocks w) (evenRank K w)).image selected,
    (-1 : ℝ) ^ Q.card * ∏ p ∈ Q, g p) = _
  rw [sum_image (choices_selected_injOn (fareyBlocks w) (farey_blocks_disjoint hw) (evenRank K w))]
  apply sum_congr rfl
  intro f hf
  rw [selected_sign hw hf]
  congr 1
  exact prod_biUnion ((selected_blocks_disjoint hw hf).set_pairwise _)

theorem farey_eval_eq_box (K w : ℕ) (hw : 2 ≤ w) (bad : Finset ℕ) :
    blockEval (fareyUpper K w hw) bad = FareyBrun.box (fareyBlocks w)
      (fun p => @ite ℝ (p ∈ bad) (Classical.propDecidable (p ∈ bad)) 1 0) (evenRank K w) := by
  rw [← farey_row_polynomial_eq_box K w hw]
  unfold blockEval
  rw [sum_filter]
  apply sum_congr rfl
  intro Q _
  by_cases h : Q ⊆ bad
  · have he : (∏ p ∈ Q, @ite ℝ (p ∈ bad) (Classical.propDecidable (p ∈ bad)) 1 0) = 1 :=
      prod_eq_one (fun p hp => ite_eq_left (h hp))
    rw [ite_eq_left h, he, mul_one]
  · have hx : ∃ p ∈ Q, p ∉ bad := by
      by_contra! hx
      exact h hx
    obtain ⟨p, hp, hp'⟩ := hx
    rw [ite_eq_right h, prod_eq_zero hp (ite_eq_right hp'), mul_zero]

theorem fareyUpper_is_upper (K w : ℕ) (hw : 2 ≤ w) : UpperBlock (fareyUpper K w hw) := by
  intro bad hBad
  have hCover := farey_blocks_cover hw
  have he : (∀ j p, p ∈ fareyBlocks w j → p ∉ bad) ↔ bad = ∅ := by
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hU : p ∈ univ.biUnion (fareyBlocks w) := hCover.symm ▸ hBad hp
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hU
      exact h j p hj hp
    · rintro rfl j p _
      exact notMem_empty p
  rw [farey_eval_eq_box]
  simpa only [FareyBrun.box, evenRank, he] using
    sift_indicator_le_weight (fareyBlocks w) (· ∈ bad) (fun j => FareyBrun.rank K j.val)

noncomputable def reverseLocalMass (n p : ℕ) : ℝ := ((smallResidues n p).card : ℝ) / ((p : ℝ) - 1)

/-- This is the existing forward `FareyBrun.box` model, before multiplication by the window mass. -/
noncomputable def forwardFareyModel (n K w : ℕ) : ℝ :=
  FareyBrun.box (fareyBlocks w)
    (Chen39CofactorBVRows.primeLocalMass (Chen39CofactorRoughSupply.roots n)) (evenRank K w)

private theorem right_root_count_shift {n p : ℕ} (h₇ : 7 < p) :
    (QuantRowsToJoint39FourMoment.rightRoots n p).card = (sixRoots n p).card := by
  rw [QuantRowsToJoint39FourMoment.rightRoots, ite_eq_left h₇]
  let e : ZMod p ≃ ZMod p := Equiv.addRight (6 : ZMod p)
  have hMap : (ChenSixRoughWindow.rawRoots n p).map e.toEmbedding = sixRoots n p := by
    ext x
    rw [mem_map_equiv]
    have he : e.symm x = x - 6 := by
      apply e.injective
      rw [e.apply_symm_apply]
      change x = x - 6 + 6
      exact (sub_add_cancel x 6).symm
    rw [he]
    simp only [ChenSixRoughWindow.rawRoots, sixRoots, mem_insert, mem_singleton,
      sub_eq_iff_eq_add, zero_add]
    rw [show (-2 : ZMod p) + 6 = 4 by ring,
      show (-6 : ZMod p) + 6 = 0 by ring,
      show (-8 : ZMod p) + 6 = -2 by ring,
      show (n : ZMod p) + 2 + 6 = (n : ZMod p) + 8 by ring]
    tauto
  rw [← hMap, card_map]

theorem same_local_mass (n : ℕ) {p : ℕ} (hp : p.Prime) (h₇ : 7 < p) :
    reverseLocalMass n p =
      Chen39CofactorBVRows.primeLocalMass (Chen39CofactorRoughSupply.roots n) p := by
  let : Fact p.Prime := ⟨hp⟩
  have hFront : (Chen39CofactorRoughSupply.roots n p).card + 1 = (sixRoots n p).card := by
    rw [Chen39CofactorRoughSupply.roots, dite_eq_left ⟨hp, h₇⟩, ← right_root_count_shift h₇]
    exact Chen39CofactorLeftModel.forbidden_units_card_add_one (T := n) h₇
  have hBack := smallResidues_card (n := n) hp
  have he : (smallResidues n p).card = (Chen39CofactorRoughSupply.roots n p).card := by omega
  rw [reverseLocalMass, Chen39CofactorBVRows.primeLocalMass, he]

theorem small_model_eq_reverse_box (n K w : ℕ) (hw : 2 ≤ w) :
    smallModel n (fareyUpper K w hw) = FareyBrun.box (fareyBlocks w) (reverseLocalMass n) (evenRank K w) := by
  rw [← farey_row_polynomial_eq_box K w hw]
  unfold smallModel
  apply sum_congr rfl
  intro Q hQ
  have hP : ∀ p ∈ Q, p.Prime :=
    fun p hp => (mem_smallPrimes.mp ((fareyUpper K w hw).subsets Q hQ hp)).1
  rw [small_local_mass_eq_product hP]
  rfl

theorem small_model_eq_forward (n K w : ℕ) (hw : 2 ≤ w) :
    smallModel n (fareyUpper K w hw) = forwardFareyModel n K w := by
  rw [small_model_eq_reverse_box n K w hw, forwardFareyModel,
    ← farey_row_polynomial_eq_box K w hw (reverseLocalMass n),
    ← farey_row_polynomial_eq_box K w hw (Chen39CofactorBVRows.primeLocalMass (Chen39CofactorRoughSupply.roots n))]
  apply sum_congr rfl
  intro Q hQ
  congr 1
  apply prod_congr rfl
  intro p hp
  obtain ⟨hP, h₇, _⟩ := mem_smallPrimes.mp ((fareyUpper K w hw).subsets Q hQ hp)
  exact same_local_mass n hP h₇

theorem reverse_full_main_with_forward_farey {w S E : ℕ} (K : ℕ) (hw : 2 ≤ w)
    (T : BlockWeight (largePrimes w S) E) (n : ℕ) (C : ℝ) :
    (∑ R ∈ blockRows (fareyUpper K w hw) T,
      blockCoeff (fareyUpper K w hw) T R * ((rowResidues n R).card * (C / (rowModulus R).totient))) =
      C / (1050 : ℕ).totient * forwardFareyModel n K w * largeModel T := by
  rw [full_main_term_eq_product, small_model_eq_forward]

open private Chen39TripleBVCompression.smallResidues_card_le from Chen39TripleBVCompression

private theorem local_mass_bounds {n w p : ℕ} (hp : p ∈ smallPrimes w) :
    0 ≤ reverseLocalMass n p ∧ reverseLocalMass n p ≤ 4 / 5 ∧ reverseLocalMass n p ≤ 6 / (p : ℝ) := by
  obtain ⟨hPrime, h₇, _⟩ := mem_smallPrimes.mp hp
  have h11n : 11 ≤ p := by
    by_contra! h
    interval_cases p <;> norm_num at hPrime
  have h11 : (11 : ℝ) ≤ p := by exact_mod_cast h11n
  have hDenom : 0 < (p : ℝ) - 1 := by linarith
  have hPos : 0 < (p : ℝ) := by linarith
  have hCard : ((smallResidues n p).card : ℝ) ≤ 5 := by
    exact_mod_cast Chen39TripleBVCompression.smallResidues_card_le (n := n) hPrime
  unfold reverseLocalMass
  refine ⟨div_nonneg (Nat.cast_nonneg _) hDenom.le, (div_le_iff₀ hDenom).mpr ?_, ?_⟩
  · linarith only [h11, hCard]
  · exact (div_le_div_of_nonneg_right hCard hDenom.le).trans
      ((div_le_div_iff₀ hDenom hPos).mpr (by linarith only [h11]))

private theorem block_mass_bound (n w : ℕ) (hw : 2 ≤ w) (j : Fin (blockCount w)) :
    ∑ p ∈ fareyBlocks w j, reverseLocalMass n p ≤ 24 := by
  calc
    _ ≤ ∑ p ∈ fareyBlocks w j, 3 * (2 / (p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      exact (local_mass_bounds (n := n) (farey_blocks_subset j hp)).2.2.trans_eq (by ring)
    _ = 3 * ∑ p ∈ fareyBlocks w j, 2 / (p : ℝ) := (mul_sum ..).symm
    _ ≤ _ := by
      change 3 * (∑ p ∈ blocks 210 w j.val, 2 / (p : ℝ)) ≤ 24
      linarith only [block_mass 210 w j.val hw]

private theorem product_blocks_eq_density (n w : ℕ) (hw : 2 ≤ w) :
    (∏ j : Fin (blockCount w), ∏ p ∈ fareyBlocks w j, (1 - reverseLocalMass n p)) = smallSiftDensity n w := by
  change _ = ∏ p ∈ smallPrimes w, (1 - reverseLocalMass n p)
  rw [← farey_blocks_cover hw, prod_biUnion ((farey_blocks_disjoint hw).set_pairwise _)]

theorem small_density_nonneg (n w : ℕ) : 0 ≤ smallSiftDensity n w := by
  unfold smallSiftDensity
  apply prod_nonneg
  intro p hp
  have h := (local_mass_bounds (n := n) hp).2.1
  change 0 ≤ 1 - reverseLocalMass n p
  linarith only [h]

/-- The existing dimension-free block comparison, with the actual five-root local masses. -/
theorem common_farey_model_bounds (n K w : ℕ) (hw : 2 ≤ w) :
    smallSiftDensity n w ≤ forwardFareyModel n K w ∧
      forwardFareyModel n K w ≤ smallSiftDensity n w * Real.exp (Chen39CofactorP4Rank.lowRankError K) := by
  rw [← small_model_eq_forward n K w hw, small_model_eq_reverse_box]
  unfold FareyBrun.box evenRank
  have hLocal (j : Fin (blockCount w)) (p : ℕ) (hp : p ∈ fareyBlocks w j) :
      0 ≤ reverseLocalMass n p ∧ reverseLocalMass n p ≤ 4 / 5 :=
    ⟨(local_mass_bounds (farey_blocks_subset j hp)).1, (local_mass_bounds (farey_blocks_subset j hp)).2.1⟩
  have hTail := Chen39CofactorP4Rank.farey_rank_tail K (fareyBlocks w) (reverseLocalMass n) hLocal
    (block_mass_bound n w hw)
  have hLower := product_even_truncations_ge_product (fareyBlocks w) (reverseLocalMass n)
    (fun j p hp => ⟨(hLocal j p hp).1, (hLocal j p hp).2.trans (by norm_num)⟩)
    (fun j => FareyBrun.rank K j.val)
  have hUpper := product_truncation_upper (fareyBlocks w) (reverseLocalMass n)
    (fun j p hp => ⟨(hLocal j p hp).1, (hLocal j p hp).2.trans_lt (by norm_num)⟩)
    (fun j => FareyBrun.rank K j.val)
  rw [product_blocks_eq_density n w hw] at hLower hUpper
  exact ⟨hLower, hUpper.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hTail) (small_density_nonneg n w))⟩

theorem common_farey_model_nonneg (n K w : ℕ) (hw : 2 ≤ w) : 0 ≤ forwardFareyModel n K w :=
  (small_density_nonneg n w).trans (common_farey_model_bounds n K w hw).1

/-- Putting the exact same forward small-block model into the actual reverse depth-two sieve. -/
theorem actual_reverse_stock_upper_same_farey (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let S := ⌊(X : ℝ) ^ (249 / 1000 : ℝ)⌋₊
      ∀ n K w : ℕ, 2 ≤ w → w < S → (fareyLevel K w : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      (∑ t ∈ Ioc (lowerShift X) (upperShift X) with literalReverseKeep n w S t,
        switchStockWeight X Z Y t) ≤
        fullStock X Z Y / (1050 : ℕ).totient * forwardFareyModel n K w *
          ((Real.exp Real.eulerMascheroniConstant + η) * largeSiftDensity w S) +
          ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) := by
  filter_upwards [actual_reverse_stock_upper_rosser_two ε η hε hη] with X hX
  dsimp only
  intro n K w hw hwS hLevel
  have hModel : 0 ≤ smallModel n (fareyUpper K w hw) := by
    rw [small_model_eq_forward]
    exact common_farey_model_nonneg n K w hw
  have h := hX n w (fareyLevel K w) hwS hLevel (fareyUpper K w hw) (fareyUpper_is_upper K w hw) hModel
  rw [small_model_eq_forward] at h
  exact h

noncomputable def sharedCut (K X : ℕ) : ℕ :=
  ⌊(X : ℝ) ^ (Chen39CofactorP4Hybrid.lowExponent K / 5)⌋₊

theorem shared_cut_level (K X : ℕ) :
    (fareyLevel K (sharedCut K X) : ℝ) ≤ (X : ℝ) ^ (1 / 2000 : ℝ) := by
  let β := Chen39CofactorP4Hybrid.lowExponent K / 5
  have hX₀ : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hFloor : (sharedCut K X : ℝ) ≤ (X : ℝ) ^ β := Nat.floor_le (Real.rpow_nonneg hX₀ _)
  have hExp : β * ((8 * (K + 2) : ℕ) : ℝ) = 1 / 2000 := by
    dsimp only [β]
    calc
      _ = (((8 * (K + 2) : ℕ) : ℝ) * Chen39CofactorP4Hybrid.lowExponent K) / 5 := by ring
      _ = _ := by rw [Chen39CofactorP4Hybrid.lowExponent_budget]; norm_num
  calc
    _ = ((sharedCut K X : ℕ) : ℝ) ^ (8 * (K + 2)) := by rw [fareyLevel, Nat.cast_pow]
    _ ≤ ((X : ℝ) ^ β) ^ (8 * (K + 2)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hFloor _
    _ = _ := by rw [← Real.rpow_mul_natCast hX₀, hExp]

theorem shared_cut_eventually (K : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      7 ≤ sharedCut K X ∧ sharedCut K X < ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊ ∧
      sharedCut K X < ⌊(X : ℝ) ^ (249 / 1000 : ℝ)⌋₊ ∧
      (fareyLevel K (sharedCut K X) : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := by
  let β := Chen39CofactorP4Hybrid.lowExponent K / 5
  have hβ : 0 < β := div_pos (Chen39CofactorP4Hybrid.lowExponent_pos K) (by norm_num)
  have hβBound : β ≤ (1 / 2000 : ℝ) := by
    have hN : (1 : ℝ) ≤ ((8 * (K + 2) : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 8 * (K + 2) by omega)
    have hE := Chen39CofactorP4Hybrid.lowExponent_budget K
    have hMul := mul_le_mul_of_nonneg_right hN (Chen39CofactorP4Hybrid.lowExponent_pos K).le
    dsimp only [β]
    linarith only [hMul, hE, (show (1 : ℝ) * Chen39CofactorP4Hybrid.lowExponent K = _ from one_mul _)]
  have hδ : 0 < (249 / 1000 : ℝ) - β := by linarith
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hGrow := (tendsto_rpow_atTop hβ).comp hNat
  have hGap := (tendsto_rpow_atTop hδ).comp hNat
  filter_upwards [hGrow.eventually_ge_atTop (7 : ℝ), hGap.eventually_ge_atTop (2 : ℝ),
    eventually_gt_atTop (1 : ℕ)] with X hW hGapX hX
  change (7 : ℝ) ≤ (X : ℝ) ^ β at hW
  change (2 : ℝ) ≤ (X : ℝ) ^ ((249 / 1000 : ℝ) - β) at hGapX
  have hX₁ : (1 : ℝ) < X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := zero_lt_one.trans hX₁
  have hRpos : 0 ≤ (X : ℝ) ^ β := Real.rpow_nonneg hXpos.le _
  have hFloor : (sharedCut K X : ℝ) ≤ (X : ℝ) ^ β := Nat.floor_le hRpos
  refine ⟨Nat.le_floor (by exact hW), ?_, ?_, ?_⟩
  · have hUp : (X : ℝ) ^ β < (X : ℝ) ^ (1 / 11 : ℝ) :=
      (Real.rpow_lt_rpow_left_iff hX₁).mpr (by linarith)
    exact_mod_cast (hFloor.trans_lt (hUp.trans_le (Nat.le_ceil _)))
  · apply Nat.succ_le_iff.mp
    apply Nat.le_floor
    rw [Nat.cast_succ]
    calc
      _ ≤ (X : ℝ) ^ β + (X : ℝ) ^ β := add_le_add hFloor (by linarith only [hW])
      _ = 2 * (X : ℝ) ^ β := by ring
      _ ≤ (X : ℝ) ^ ((249 / 1000 : ℝ) - β) * (X : ℝ) ^ β :=
        mul_le_mul_of_nonneg_right hGapX hRpos
      _ = _ := by rw [← Real.rpow_add hXpos, sub_add_cancel]
  · exact (shared_cut_level K X).trans (Real.rpow_le_rpow_of_exponent_le hX₁.le (by norm_num))

theorem actual_reverse_stock_upper_shared_cut (K : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let w := sharedCut K X
      let S := ⌊(X : ℝ) ^ (249 / 1000 : ℝ)⌋₊
      ∀ n : ℕ,
      (∑ t ∈ Ioc (lowerShift X) (upperShift X) with literalReverseKeep n w S t,
        switchStockWeight X Z Y t) ≤
        fullStock X Z Y / (1050 : ℕ).totient * forwardFareyModel n K w *
          ((Real.exp Real.eulerMascheroniConstant + η) * largeSiftDensity w S) +
          ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) := by
  filter_upwards [actual_reverse_stock_upper_same_farey ε η hε hη, shared_cut_eventually K] with X hX hK
  dsimp only
  intro n
  obtain ⟨hw, _, hS, hD⟩ := hK
  exact hX n K (sharedCut K X) (by omega) hS hD

#print axioms farey_row_polynomial_eq_box
#print axioms farey_eval_eq_box
#print axioms fareyUpper_is_upper
#print axioms same_local_mass
#print axioms small_model_eq_forward
#print axioms reverse_full_main_with_forward_farey
#print axioms common_farey_model_bounds
#print axioms actual_reverse_stock_upper_same_farey
#print axioms shared_cut_level
#print axioms shared_cut_eventually
#print axioms actual_reverse_stock_upper_shared_cut

end Chen39ReverseFareyBrun
