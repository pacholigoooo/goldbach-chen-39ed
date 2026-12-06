import ChenSixRoughWindow

/-!
The upper truncation uses the same finite-block estimate as
`Conjectures.Goldbach.FareyInitialSieveUpper`, with the six-root tail and
the interval intersection estimate used in `ChenSixRoughWindow`.
The progression form retains the exact Euler product after omitting
primes dividing the progression modulus.
-/

namespace ChenSixUpper39

open Finset ChenSquareSample ChenSquareSample.RoughModel FareyBrun
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
open scoped BigOperators Classical

open private ChenSixRoughWindow.six_rank_tail from ChenSixRoughWindow
open private ChenSquareSample.RoughModel.intersection_budget ChenSquareSample.RoughModel.primes_eq
  ChenSquareSample.RoughModel.affine_card ChenSquareSample.RoughModel.affine_density
  ChenSquareSample.RoughModel.zero_small_primes from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

private theorem finite_block_upper {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [DecidableEq β] (A : Finset β) (P : ι → Finset α) (hit : α → β → Prop)
    (r : ι → ℕ) (w : α → ℝ) (X D e : ℝ) (hX : 0 ≤ X)
    (hw : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p < 1)
    (htail : (∑ j, ((∑ p ∈ P j, w p) ^ (2 * r j + 1) /
      ((2 * r j + 1).factorial : ℝ)) / (∏ p ∈ P j, (1 - w p))) ≤ e)
    (hround : ∀ k : ι → ℕ, (∀ j, k j ≤ 2 * r j + 1) →
      ∃ E : ℝ, (choices P k).card * E ≤ D ∧ ∀ f ∈ choices P k,
        |intersectionCount A hit (selected f) - X * ∏ j, ∏ p ∈ f j, w p| ≤ E) :
    ((A.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card : ℝ) ≤
      X * ((∏ j, ∏ p ∈ P j, (1 - w p)) * Real.exp e) + D := by
  let k := fun j => 2 * r j
  have hpoint : ((A.filter (fun u => ∀ j p, p ∈ P j → ¬ hit p u)).card : ℝ) ≤
      ∑ u ∈ A, box P (fun p => if hit p u then 1 else 0) k := by
    rw [Finset.card_filter]
    push_cast
    exact sum_le_sum (fun u _ => sift_indicator_le_weight P (fun p => hit p u) r)
  obtain ⟨E, hE, hf⟩ := hround k (fun j => Nat.le_succ _)
  have hround' := (abs_le.mp ((box_mean A P hit k w X E hf).trans hE)).2
  have hprod := product_truncation_upper P w hw r
  have hnonneg : 0 ≤ ∏ j, ∏ p ∈ P j, (1 - w p) :=
    prod_nonneg (fun j _ => prod_nonneg (fun p hp => sub_nonneg.mpr (hw j p hp).2.le))
  have hmain : box P w k ≤ (∏ j, ∏ p ∈ P j, (1 - w p)) * Real.exp e :=
    hprod.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htail) hnonneg)
  linarith only [hpoint, hround', mul_le_mul_of_nonneg_left hmain hX]

/-- A uniform interval upper bound with six forbidden residues per prime. -/
theorem interval_upper_six (R : (p : ℕ) → Finset (ZMod p)) {z lo hi : ℕ}
    (hz : 2 ≤ z) (hI : lo ≤ hi)
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) :
    ((sifted R z lo hi).card : ℝ) ≤
      4 * ((hi - lo + 1 : ℕ) : ℝ) * density R z + ((z ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 := by
  let m := FareyBrun.blockCount z
  let P := fun j : Fin m => FareyBrun.blocks 1 z j.val
  let w := localMass R
  let r := fun j : Fin m => FareyBrun.rank 256 j.val
  let W := z ^ (8 * (256 + 2))
  have hprime (j : Fin m) (p : ℕ) (h : p ∈ P j) : p.Prime :=
    FareyBrun.blocks_prime 1 z j p h
  have hdisj : Pairwise (fun i j => Disjoint (P i) (P j)) :=
    FareyBrun.block_disjoint 1 z hz
  have hc1 : FareyBrun.good 1 z = FareyBrun.primes z := by
    unfold FareyBrun.good
    apply filter_true_of_mem
    intro p hp
    exact (mem_filter.mp hp).2.not_dvd_one
  have hcover : univ.biUnion P = FareyBrun.primes z := (FareyBrun.block_cover 1 z hz).trans hc1
  have hw (j : Fin m) (p : ℕ) (hp : p ∈ P j) : 0 ≤ w p ∧ w p ≤ 4 / 5 :=
    ⟨by dsimp [w, localMass]; positivity, (hlocal p (hprime j p hp)).2⟩
  have hm (j : Fin m) : (∑ p ∈ P j, w p) ≤ 24 := by
    calc
      _ ≤ ∑ p ∈ P j, 3 * (2 / (p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hc : ((R p).card : ℝ) ≤ 6 := by exact_mod_cast (hlocal p (hprime j p hp)).1
        calc
          w p ≤ 6 / (p : ℝ) := div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
          _ = _ := by ring
      _ ≤ 24 := by
        rw [← mul_sum]
        linarith only [FareyBrun.block_mass 1 z j.val hz]
  have hround (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2 * r j + 1) :=
    ChenSquareSample.RoughModel.intersection_budget R P hprime hdisj k W (fun f hf => by
      have hh := FareyBrun.rank_support 256 P hdisj (z := (z : ℝ))
        (by exact_mod_cast (by omega : 1 ≤ z)) (fun j p hp => (mem_filter.mp hp).2.2) k hk hf
      exact_mod_cast hh) hI
  have hh := finite_block_upper (Icc lo hi) P (fun p u => (u : ZMod p) ∈ R p)
    r w ((hi - lo + 1 : ℕ) : ℝ) ((W : ℝ) ^ 2) (1 / 16) (by positivity)
    (fun j p hp => ⟨(hw j p hp).1, by linarith only [(hw j p hp).2]⟩)
    (ChenSixRoughWindow.six_rank_tail P w hw hm) hround
  have hV : ∏ j, ∏ p ∈ P j, (1 - w p) = density R z := by
    rw [density, ← ChenSquareSample.RoughModel.primes_eq, ← hcover, prod_biUnion]
    exact hdisj.set_pairwise _
  rw [hV] at hh
  have hsift : ((sifted R z lo hi).card : ℝ) ≤
      ((hi - lo + 1 : ℕ) : ℝ) * (density R z * Real.exp (1 / 16)) + (W : ℝ) ^ 2 := by
    convert hh using 1
    apply congrArg (fun B : Finset ℕ => (B.card : ℝ))
    ext u
    simp only [sifted, mem_filter, ← hcover, mem_biUnion, mem_univ, true_and]
    grind
  have hnonneg : 0 ≤ density R z := by
    unfold density
    apply prod_nonneg
    intro p hp
    linarith only [(hlocal p (Nat.prime_of_mem_primesLE hp)).2]
  have hexp : Real.exp (1 / 16) ≤ 4 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) / 16 ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  have hmain := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hnonneg)
    (Nat.cast_nonneg (α := ℝ) (hi - lo + 1))
  refine hsift.trans ?_
  calc
    _ ≤ ((hi - lo + 1 : ℕ) : ℝ) * (density R z * 4) + (W : ℝ) ^ 2 := add_le_add hmain le_rfl
    _ = _ := by dsimp only [W]; ring

/-- The interval `[0,X]` version, including the case of an empty prime cutoff. -/
theorem interval_upper_zero_six (R : (p : ℕ) → Finset (ZMod p)) (y X : ℕ)
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) :
    ((sifted R y 0 X).card : ℝ) ≤
      4 * ((X : ℝ) + 1) * density R y + ((y ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 := by
  by_cases hy : 2 ≤ y
  · simpa only [Nat.sub_zero, Nat.cast_add_one] using interval_upper_six R hy (Nat.zero_le X) hlocal
  · rw [density, ChenSquareSample.RoughModel.zero_small_primes (by omega : y < 2), prod_empty, mul_one]
    have h := card_le_card (show sifted R y 0 X ⊆ Icc 0 X from filter_subset ..)
    simp only [Nat.card_Icc, Nat.sub_zero] at h
    have h' : ((sifted R y 0 X).card : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast h
    linarith only [h', Nat.cast_nonneg (α := ℝ) X, sq_nonneg (((y ^ (8 * (256 + 2)) : ℕ) : ℝ))]

/-- The local Euler factors away from the modulus are preserved exactly. -/
theorem sifted_progression_six (R : (p : ℕ) → Finset (ZMod p)) (y X a d : ℕ)
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) :
    (((sifted R y 0 X).filter (fun n => Nat.ModEq d n a)).card : ℝ) ≤
      4 * (((X / d : ℕ) : ℝ) + 1) *
        (∏ p ∈ y.primesLE.filter (fun p => ¬ p ∣ d), (1 - localMass R p)) +
      ((y ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 := by
  let S := (sifted R y 0 X).filter (fun n => Nat.ModEq d n a)
  let A := Nat.mod a d
  let R' := affineForbidden R A d
  have hn {n : ℕ} (h : Nat.ModEq d n a) : A + d * (n / d) = n := by
    have h' : Nat.mod n d = A := h
    rw [← h']
    exact Nat.mod_add_div n d
  have hinj : Set.InjOn (fun n => n / d) S := by
    intro n hns j hjs hnj
    exact (hn (mem_filter.mp hns).2).symm.trans
      ((congrArg (fun k => A + d * k) hnj).trans (hn (mem_filter.mp hjs).2))
  have hsub : S.image (fun n => n / d) ⊆ sifted R' y 0 (X / d) := by
    intro k hk
    obtain ⟨n, hnS, rfl⟩ := mem_image.mp hk
    obtain ⟨hs, he⟩ := mem_filter.mp hnS
    obtain ⟨hI, hgood⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (mem_Icc.mp hI).2⟩, ?_⟩
    intro p hp hbad
    have hprime := (mem_filter.mp hp).2
    let _ : Fact p.Prime := ⟨hprime⟩
    simp only [R', affineForbidden, dite_eq_left hprime] at hbad
    by_cases hpd : p ∣ d
    · simp only [ite_eq_left hpd, notMem_empty] at hbad
    rw [ite_eq_right hpd] at hbad
    obtain ⟨v, hv, hv'⟩ := mem_image.mp hbad
    apply hgood p hp
    have hd0 : (d : ZMod p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)
    have hmul := (div_eq_iff hd0).mp hv'
    have hcast := congrArg (fun k : ℕ => (k : ZMod p)) (hn he)
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    have heq : (n : ZMod p) = v := by linear_combination -hmul - hcast
    rwa [heq]
  have hlocal' (p : ℕ) (hp : p.Prime) : (R' p).card ≤ 6 ∧ localMass R' p ≤ 4 / 5 := by
    have hc := ChenSquareSample.RoughModel.affine_card R A d hp
    change (R' p).card = _ at hc
    by_cases hpd : p ∣ d
    · rw [ite_eq_left hpd] at hc
      norm_num [localMass, hc]
    · rw [ite_eq_right hpd] at hc
      simpa only [localMass, hc] using hlocal p hp
  have hu := interval_upper_zero_six R' y (X / d) hlocal'
  rw [show density R' y = _ from ChenSquareSample.RoughModel.affine_density R A d y] at hu
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcard
  exact (Nat.cast_le.mpr hcard).trans hu

/-- If the modulus is coprime to the cutoff primes, the original density is retained. -/
theorem sifted_progression_coprime_six (R : (p : ℕ) → Finset (ZMod p)) (y X a d : ℕ)
    (hcop : d.Coprime (primorial y))
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) :
    (((sifted R y 0 X).filter (fun n => Nat.ModEq d n a)).card : ℝ) ≤
      4 * (((X / d : ℕ) : ℝ) + 1) * density R y + ((y ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 := by
  have hkeep : y.primesLE.filter (fun p => ¬ p ∣ d) = y.primesLE := by
    apply filter_true_of_mem
    intro p hp hd
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    have hg := Nat.dvd_gcd hd (hprime.dvd_primorial_iff.mpr hle)
    exact hprime.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ hg))
  simpa only [hkeep, density] using sifted_progression_six R y X a d hlocal

#print axioms ChenSixUpper39.interval_upper_six
#print axioms ChenSixUpper39.interval_upper_zero_six
#print axioms ChenSixUpper39.sifted_progression_six
#print axioms ChenSixUpper39.sifted_progression_coprime_six

end ChenSixUpper39

