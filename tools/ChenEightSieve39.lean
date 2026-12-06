import ChenSixUpper39

/-! The eight-root interval bounds use the same rank and interval
    intersection estimate as the six-root bounds. -/
namespace ChenEightSieve39

open Finset ChenSquareSample ChenSquareSample.RoughModel FareyBrun
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
open scoped BigOperators Classical

open private ChenSixUpper39.finite_block_upper from ChenSixUpper39
open private ChenSquareSample.RoughModel.euler_from_mass
  ChenSquareSample.RoughModel.intersection_budget ChenSquareSample.RoughModel.primes_eq
  ChenSquareSample.RoughModel.affine_card ChenSquareSample.RoughModel.affine_density
  ChenSquareSample.RoughModel.zero_small_primes from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

private theorem eight_rank_tail {m : ℕ} (P : Fin m → Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p ≤ 4 / 5)
    (hm : ∀ j, (∑ p ∈ P j, w p) ≤ 32) :
    (∑ j : Fin m, ((∑ p ∈ P j, w p) ^ (2 * FareyBrun.rank 256 j.val + 1) /
        ((2 * FareyBrun.rank 256 j.val + 1).factorial : ℝ)) /
        (∏ p ∈ P j, (1 - w p))) ≤ 1 / 16 := by
  let d (j : ℕ) := 2 * FareyBrun.rank 256 j + 1
  let t (i : ℕ) := (64 : ℝ) ^ i / i.factorial
  have hRow (j : Fin m) : ((∑ p ∈ P j, w p) ^ (d j.val) /
      ((d j.val).factorial : ℝ)) / (∏ p ∈ P j, (1 - w p)) ≤
      (Real.exp 160 / 2 ^ 512) * t (d j.val) := by
    have hV : Real.exp (-160) ≤ ∏ p ∈ P j, (1 - w p) :=
      (Real.exp_le_exp.mpr (by linarith only [hm j])).trans
        (ChenSquareSample.RoughModel.euler_from_mass _ _ (hw j))
    have hS := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun p hp => (hw j p hp).1)) (hm j) (d j.val))
      (by positivity : (0 : ℝ) ≤ (d j.val).factorial)
    apply (div_le_div₀ (by positivity : (0 : ℝ) ≤ 32 ^ (d j.val) / ((d j.val).factorial : ℝ))
      hS (Real.exp_pos (-160)) hV).trans
    have hd : 512 ≤ d j.val := by dsimp [d, FareyBrun.rank]; omega
    have hPower : (2 : ℝ) ^ 512 ≤ 2 ^ (d j.val) := pow_le_pow_right₀ (by norm_num) hd
    dsimp only [t]
    rw [show (64 : ℝ) = 2 * 32 by norm_num, mul_pow, Real.exp_neg, div_inv_eq_mul]
    have hf : (0 : ℝ) < (d j.val).factorial := by positivity
    have hc : (0 : ℝ) < 2 ^ 512 := by positivity
    field_simp [hf.ne', hc.ne']
    exact hPower
  have hSum : ∑ j : Fin m, t (d j.val) ≤ Real.exp 64 := by
    let g (i : ℕ) := t (2 * i + 3)
    have total := factorial_odd_tail_sum_le_exp (256 + m) 64 (by norm_num)
    change ∑ j : Fin (256 + m), g j.val ≤ Real.exp 64 at total
    rw [Fin.sum_univ_eq_sum_range g (256 + m), sum_range_add] at total
    have hn : 0 ≤ ∑ i ∈ range 256, g i := sum_nonneg fun i _ => by dsimp [g, t]; positivity
    have he (j : ℕ) : t (d j) = g (256 + j) := by rfl
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => g (256 + j)) m]
    linarith only [hn, total]
  apply (sum_le_sum (s := univ) (fun j _ => hRow j)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ Real.exp 160 / 2 ^ 512)).trans
  have h224 : Real.exp 224 ≤ (4 : ℝ) ^ 224 := by
    rw [show (224 : ℝ) = (224 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    linarith [Real.exp_one_lt_d9]
  calc
    _ = Real.exp 224 / 2 ^ 512 := by
      rw [show (224 : ℝ) = 160 + 64 by norm_num, Real.exp_add]
      ring
    _ ≤ (4 : ℝ) ^ 224 / 2 ^ 512 := div_le_div_of_nonneg_right h224 (by positivity)
    _ ≤ 1 / 16 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)).mpr
      rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
        ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by decide : 2 * 224 + 4 ≤ 512)


/-- The interval lower bound uses rank 256 and a local mass strictly below one. -/
theorem interval_lower_eight (R : (p : ℕ) → Finset (ZMod p)) {z lo hi : ℕ}
    (hz : 2 ≤ z) (hI : lo ≤ hi)
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4 / 5) :
    ((hi - lo + 1 : ℕ) : ℝ) * (∏ p ∈ FareyBrun.primes z, (1 - localMass R p)) / 2 -
      (1 + 2 * (FareyBrun.blockCount z : ℝ)) * ((z ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 ≤
      ((sifted R z lo hi).card : ℝ) := by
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
  have hm (j : Fin m) : (∑ p ∈ P j, w p) ≤ 32 := by
    calc
      _ ≤ ∑ p ∈ P j, 4 * (2 / (p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hc : ((R p).card : ℝ) ≤ 8 := by exact_mod_cast (hlocal p (hprime j p hp)).1
        calc
          w p ≤ 8 / (p : ℝ) := div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
          _ = _ := by ring
      _ ≤ 32 := by
        rw [← mul_sum]
        linarith only [FareyBrun.block_mass 1 z j.val hz]
  have hround (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2 * r j + 1) :=
    ChenSquareSample.RoughModel.intersection_budget R P hprime hdisj k W (fun f hf => by
      have hh := FareyBrun.rank_support 256 P hdisj (z := (z : ℝ))
        (by exact_mod_cast (by omega : 1 ≤ z)) (fun j p hp => (mem_filter.mp hp).2.2) k hk hf
      exact_mod_cast hh) hI
  have hh := FareyBrun.finite_block_lower (Icc lo hi) P (fun p u => (u : ZMod p) ∈ R p)
    r w ((hi - lo + 1 : ℕ) : ℝ) ((W : ℝ) ^ 2) (1 / 16) (by positivity)
    (fun j p hp => ⟨(hw j p hp).1, by linarith [(hw j p hp).2]⟩)
    (eight_rank_tail P w hw hm) hround
  have hV : ∏ j, ∏ p ∈ P j, (1 - w p) = ∏ p ∈ FareyBrun.primes z, (1 - w p) := by
    rw [← hcover, prod_biUnion]
    exact hdisj.set_pairwise _
  rw [hV, Fintype.card_fin] at hh
  have hpos : 0 ≤ ∏ p ∈ FareyBrun.primes z, (1 - w p) := by
    apply prod_nonneg
    intro p hp
    linarith [(hlocal p (mem_filter.mp hp).2).2]
  have hsmall : Real.exp (1 / 16) ≤ 4 := (Real.exp_le_exp.mpr
    (by norm_num : (1 : ℝ) / 16 ≤ 1)).trans (by linarith [Real.exp_one_lt_d9])
  refine le_trans ?_ (hh.trans_eq ?_)
  · apply sub_le_sub_right
    have hhalf : (1 : ℝ) / 2 ≤ 1 - (1 / 16) * Real.exp (1 / 16) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hhalf
      (mul_nonneg (Nat.cast_nonneg (hi - lo + 1)) hpos)
    dsimp [w] at hmul ⊢
    linarith only [hmul]
  · apply congrArg (fun B : Finset ℕ => (B.card : ℝ))
    ext u
    simp only [sifted, mem_filter, ← hcover, mem_biUnion, mem_univ, true_and]
    grind

/-- A uniform interval upper bound with eight forbidden residues per prime. -/
theorem interval_upper_eight (R : (p : ℕ) → Finset (ZMod p)) {z lo hi : ℕ}
    (hz : 2 ≤ z) (hI : lo ≤ hi)
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4 / 5) :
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
  have hm (j : Fin m) : (∑ p ∈ P j, w p) ≤ 32 := by
    calc
      _ ≤ ∑ p ∈ P j, 4 * (2 / (p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hc : ((R p).card : ℝ) ≤ 8 := by exact_mod_cast (hlocal p (hprime j p hp)).1
        calc
          w p ≤ 8 / (p : ℝ) := div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
          _ = _ := by ring
      _ ≤ 32 := by
        rw [← mul_sum]
        linarith only [FareyBrun.block_mass 1 z j.val hz]
  have hround (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2 * r j + 1) :=
    ChenSquareSample.RoughModel.intersection_budget R P hprime hdisj k W (fun f hf => by
      have hh := FareyBrun.rank_support 256 P hdisj (z := (z : ℝ))
        (by exact_mod_cast (by omega : 1 ≤ z)) (fun j p hp => (mem_filter.mp hp).2.2) k hk hf
      exact_mod_cast hh) hI
  have hh := ChenSixUpper39.finite_block_upper (Icc lo hi) P (fun p u => (u : ZMod p) ∈ R p)
    r w ((hi - lo + 1 : ℕ) : ℝ) ((W : ℝ) ^ 2) (1 / 16) (by positivity)
    (fun j p hp => ⟨(hw j p hp).1, by linarith only [(hw j p hp).2]⟩)
    (eight_rank_tail P w hw hm) hround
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
theorem interval_upper_zero_eight (R : (p : ℕ) → Finset (ZMod p)) (y X : ℕ)
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4 / 5) :
    ((sifted R y 0 X).card : ℝ) ≤
      4 * ((X : ℝ) + 1) * density R y + ((y ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 := by
  by_cases hy : 2 ≤ y
  · simpa only [Nat.sub_zero, Nat.cast_add_one] using interval_upper_eight R hy (Nat.zero_le X) hlocal
  · rw [density, ChenSquareSample.RoughModel.zero_small_primes (by omega : y < 2), prod_empty, mul_one]
    have h := card_le_card (show sifted R y 0 X ⊆ Icc 0 X from filter_subset ..)
    simp only [Nat.card_Icc, Nat.sub_zero] at h
    have h' : ((sifted R y 0 X).card : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast h
    linarith only [h', Nat.cast_nonneg (α := ℝ) X, sq_nonneg (((y ^ (8 * (256 + 2)) : ℕ) : ℝ))]

private theorem affine_local_eight (R : (p : ℕ) → Finset (ZMod p)) (a d : ℕ)
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4 / 5) (p : ℕ) (hp : p.Prime) :
    (affineForbidden R a d p).card ≤ 8 ∧ localMass (affineForbidden R a d) p ≤ 4 / 5 := by
  have hc := ChenSquareSample.RoughModel.affine_card R a d hp
  by_cases hpd : p ∣ d
  · rw [ite_eq_left hpd] at hc
    norm_num [localMass, hc]
  · rw [ite_eq_right hpd] at hc
    simpa only [localMass, hc] using hlocal p hp

/-- The affine row starts at `a` and takes `m+1` steps of length `d`.
The primes dividing the modulus must already be admissible on that row. -/
theorem sifted_affine_lower_eight (R : (p : ℕ) → Finset (ZMod p)) (z a d m : ℕ)
    (hz : 2 ≤ z) (hd : 0 < d)
    (hskip : ∀ p ∈ z.primesLE, p ∣ d → (a : ZMod p) ∉ R p)
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4 / 5) :
    ((m : ℝ)+1) * (∏ p ∈ z.primesLE.filter (fun p => ¬ p ∣ d), (1-localMass R p))/2 -
      (1+2*(FareyBrun.blockCount z : ℝ))*((z^(8*(256+2)) : ℕ) : ℝ)^2 ≤
    (((sifted R z a (a+d*m)).filter (fun n => n ≡ a [MOD d])).card : ℝ) := by
  let R' := affineForbidden R a d
  let f (k : ℕ) := a + d*k
  have hinj : Function.Injective f := fun i j h => (Nat.eq_of_mul_eq_mul_left hd) (Nat.add_left_cancel h)
  have hsub : (sifted R' z 0 m).image f ⊆ (sifted R z a (a+d*m)).filter (fun n => n ≡ a [MOD d]) := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨hkI,hkR⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_right ..,
      Nat.add_le_add_left (Nat.mul_le_mul_left d (mem_Icc.mp hkI).2) a⟩,?_⟩,?_⟩
    · intro p hp hbad
      have hpLE : p ∈ z.primesLE := by rwa [← ChenSquareSample.RoughModel.primes_eq]
      by_cases hpd : p ∣ d
      · have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
        exact hskip p hpLE hpd (by simpa only [f,Nat.cast_add,Nat.cast_mul,hd0,zero_mul,add_zero] using hbad)
      · have hp' := Nat.prime_of_mem_primesLE hpLE
        let _ : Fact p.Prime := ⟨hp'⟩
        have hd0 : (d : ZMod p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)
        have heq : ((f k : ℕ) : ZMod p) - (a : ZMod p) = (k : ZMod p)*(d : ZMod p) := by
          dsimp only [f]
          push_cast
          ring
        apply hkR p hp
        simp only [R',affineForbidden,dite_eq_left hp',ite_eq_right hpd]
        exact mem_image.mpr ⟨_,hbad,(div_eq_iff hd0).mpr heq⟩
    · simpa only [f,add_zero] using (dvd_mul_right d k).modEq_zero_nat.add_left a
  have hCount : (((sifted R' z 0 m).image f).card : ℝ) ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
  rw [card_image_of_injective _ hinj] at hCount
  have hLower := interval_lower_eight R' hz (Nat.zero_le m) (affine_local_eight R a d hlocal)
  rw [ChenSquareSample.RoughModel.primes_eq, show (∏ p ∈ z.primesLE, (1-localMass R' p)) = density R' z from rfl,
    show density R' z = _ from ChenSquareSample.RoughModel.affine_density R a d z] at hLower
  apply le_trans _ hCount
  simpa only [Nat.sub_zero,Nat.cast_add_one] using hLower

/-- The local Euler factors away from the modulus are preserved exactly. -/
theorem sifted_progression_eight (R : (p : ℕ) → Finset (ZMod p)) (y X a d : ℕ)
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4 / 5) :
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
  have hu := interval_upper_zero_eight R' y (X / d) (affine_local_eight R A d hlocal)
  rw [show density R' y = _ from ChenSquareSample.RoughModel.affine_density R A d y] at hu
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcard
  exact (Nat.cast_le.mpr hcard).trans hu

/-- If the modulus is coprime to the cutoff primes, the original density is retained. -/
theorem sifted_progression_coprime_eight (R : (p : ℕ) → Finset (ZMod p)) (y X a d : ℕ)
    (hcop : d.Coprime (primorial y))
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4 / 5) :
    (((sifted R y 0 X).filter (fun n => Nat.ModEq d n a)).card : ℝ) ≤
      4 * (((X / d : ℕ) : ℝ) + 1) * density R y + ((y ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 := by
  have hkeep : y.primesLE.filter (fun p => ¬ p ∣ d) = y.primesLE := by
    apply filter_true_of_mem
    intro p hp hd
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    have hg := Nat.dvd_gcd hd (hprime.dvd_primorial_iff.mpr hle)
    exact hprime.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ hg))
  simpa only [hkeep, density] using sifted_progression_eight R y X a d hlocal


#print axioms interval_lower_eight
#print axioms interval_upper_eight
#print axioms sifted_affine_lower_eight
#print axioms sifted_progression_coprime_eight

end ChenEightSieve39
