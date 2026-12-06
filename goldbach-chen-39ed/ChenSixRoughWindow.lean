import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
import Conjectures.Goldbach.ChenPrescribedProgressions
import ChenAllResidueRows
import ChenSixLocalDensity
import ChenRightWindowLogTwo

/-!
The finite proof uses the block sieve and interval remainder from
`Taskbce67d4a088a33fc40a0cd0d`. Its block mass is increased from 16 to
24 and the initial rank from 128 to 256.
-/

namespace ChenSixRoughWindow

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel
open ChenAllResidueRows
open ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
open scoped BigOperators Classical Topology

open private ChenSquareSample.RoughModel.euler_from_mass
  ChenSquareSample.RoughModel.intersection_budget ChenSquareSample.RoughModel.primes_eq
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.affine_card from Conjectures.Goldbach.ChenPrescribedProgressions
open private ChenAllResidueRows.strip_dvd from ChenAllResidueRows

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

private theorem six_rank_tail {m : ℕ} (P : Fin m → Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ j p, p ∈ P j → 0 ≤ w p ∧ w p ≤ 4 / 5)
    (hm : ∀ j, (∑ p ∈ P j, w p) ≤ 24) :
    (∑ j : Fin m, ((∑ p ∈ P j, w p) ^ (2 * FareyBrun.rank 256 j.val + 1) /
        ((2 * FareyBrun.rank 256 j.val + 1).factorial : ℝ)) /
        (∏ p ∈ P j, (1 - w p))) ≤ 1 / 16 := by
  let d (j : ℕ) := 2 * FareyBrun.rank 256 j + 1
  let t (i : ℕ) := (48 : ℝ) ^ i / i.factorial
  have hRow (j : Fin m) : ((∑ p ∈ P j, w p) ^ (d j.val) /
      ((d j.val).factorial : ℝ)) / (∏ p ∈ P j, (1 - w p)) ≤
      (Real.exp 120 / 2 ^ 512) * t (d j.val) := by
    have hV : Real.exp (-120) ≤ ∏ p ∈ P j, (1 - w p) :=
      (Real.exp_le_exp.mpr (by linarith only [hm j])).trans
        (ChenSquareSample.RoughModel.euler_from_mass _ _ (hw j))
    have hS := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun p hp => (hw j p hp).1)) (hm j) (d j.val))
      (by positivity : (0 : ℝ) ≤ (d j.val).factorial)
    apply (div_le_div₀ (by positivity : (0 : ℝ) ≤ 24 ^ (d j.val) / ((d j.val).factorial : ℝ))
      hS (Real.exp_pos (-120)) hV).trans
    have hd : 512 ≤ d j.val := by dsimp [d, FareyBrun.rank]; omega
    have hPower : (2 : ℝ) ^ 512 ≤ 2 ^ (d j.val) := pow_le_pow_right₀ (by norm_num) hd
    dsimp only [t]
    rw [show (48 : ℝ) = 2 * 24 by norm_num, mul_pow, Real.exp_neg, div_inv_eq_mul]
    have hf : (0 : ℝ) < (d j.val).factorial := by positivity
    have hc : (0 : ℝ) < 2 ^ 512 := by positivity
    field_simp [hf.ne', hc.ne']
    exact hPower
  have hSum : ∑ j : Fin m, t (d j.val) ≤ Real.exp 48 := by
    let g (i : ℕ) := t (2 * i + 3)
    have total := factorial_odd_tail_sum_le_exp (256 + m) 48 (by norm_num)
    change ∑ j : Fin (256 + m), g j.val ≤ Real.exp 48 at total
    rw [Fin.sum_univ_eq_sum_range g (256 + m), sum_range_add] at total
    have hn : 0 ≤ ∑ i ∈ range 256, g i := sum_nonneg fun i _ => by dsimp [g, t]; positivity
    have he (j : ℕ) : t (d j) = g (256 + j) := by rfl
    simp_rw [he]
    rw [Fin.sum_univ_eq_sum_range (fun j => g (256 + j)) m]
    linarith only [hn, total]
  apply (sum_le_sum (s := univ) (fun j _ => hRow j)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ Real.exp 120 / 2 ^ 512)).trans
  have h168 : Real.exp 168 ≤ (4 : ℝ) ^ 168 := by
    rw [show (168 : ℝ) = (168 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    linarith [Real.exp_one_lt_d9]
  calc
    _ = Real.exp 168 / 2 ^ 512 := by
      rw [show (168 : ℝ) = 120 + 48 by norm_num, Real.exp_add]
      ring
    _ ≤ (4 : ℝ) ^ 168 / 2 ^ 512 := div_le_div_of_nonneg_right h168 (by positivity)
    _ ≤ 1 / 16 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 16)).mpr
      rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
        ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by decide : 2 * 168 + 4 ≤ 512)

/-- Six forbidden residues per prime are allowed by increasing the rank.
The local mass condition still keeps the Euler prediction positive. -/
theorem interval_lower_six (R : (p : ℕ) → Finset (ZMod p)) {z lo hi : ℕ}
    (hz : 2 ≤ z) (hI : lo ≤ hi)
    (hlocal : ∀ p, p.Prime → (R p).card ≤ 6 ∧ localMass R p ≤ 4 / 5) :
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
  have hh := FareyBrun.finite_block_lower (Icc lo hi) P (fun p u => (u : ZMod p) ∈ R p)
    r w ((hi - lo + 1 : ℕ) : ℝ) ((W : ℝ) ^ 2) (1 / 16) (by positivity)
    (fun j p hp => ⟨(hw j p hp).1, by linarith [(hw j p hp).2]⟩)
    (six_rank_tail P w hw hm) hround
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

/-- Zeros of the six unstripped forms in the right endpoint variable. -/
noncomputable def rawRoots (n p : ℕ) : Finset (ZMod p) :=
  {0, -2, -6, -8, (n : ZMod p), (n : ZMod p) + 2}

private theorem rawRoots_card (n p : ℕ) : (rawRoots n p).card ≤ 6 := by
  have h₀ := card_insert_le (0 : ZMod p) ({-2, -6, -8, (n : ZMod p), (n : ZMod p) + 2} : Finset _)
  have h₂ := card_insert_le (-2 : ZMod p) ({-6, -8, (n : ZMod p), (n : ZMod p) + 2} : Finset _)
  have h₆ := card_insert_le (-6 : ZMod p) ({-8, (n : ZMod p), (n : ZMod p) + 2} : Finset _)
  have h₈ := card_insert_le (-8 : ZMod p) ({(n : ZMod p), (n : ZMod p) + 2} : Finset _)
  have hn := card_insert_le (n : ZMod p) ({(n : ZMod p) + 2} : Finset _)
  simp only [card_singleton] at hn
  unfold rawRoots
  omega

/-- The permitted progression is parametrized as q = 1050 i + a.
Primes dividing 1050 have been handled by the given local row. -/
noncomputable def wheelRoots (n a p : ℕ) : Finset (ZMod p) :=
  affineForbidden (rawRoots n) a 1050 p

private theorem wheelRoots_card (n a p : ℕ) (hp : p.Prime) :
    (wheelRoots n a p).card = if p ∣ 1050 then 0 else (rawRoots n p).card :=
  ChenPrescribedProgressions.affine_card (rawRoots n) a 1050 hp

private theorem wheelRoots_small (n a p : ℕ) (hp : p.Prime) (hsmall : p ≤ 6) :
    (wheelRoots n a p).card = 0 := by
  have h2 := hp.two_le
  have hd : p ∣ 1050 := by
    interval_cases p <;> first | decide | norm_num at hp
  rw [wheelRoots_card n a p hp, ite_eq_left hd]

private theorem wheelRoots_local (n a p : ℕ) (hp : p.Prime) :
    (wheelRoots n a p).card ≤ 6 ∧ localMass (wheelRoots n a) p ≤ 4 / 5 := by
  have hc := wheelRoots_card n a p hp
  by_cases hd : p ∣ 1050
  · simp only [ite_eq_left hd] at hc
    norm_num [localMass, hc]
  rw [ite_eq_right hd] at hc
  have h11 : 11 ≤ p := by
    by_contra! h
    have hp₂ := hp.two_le
    interval_cases p <;> first | exact hd (by decide) | norm_num at hp
  have hcR : ((wheelRoots n a p).card : ℝ) ≤ 6 := by
    exact_mod_cast hc.trans_le (rawRoots_card n p)
  have hpR : (11 : ℝ) ≤ p := by exact_mod_cast h11
  refine ⟨hc.trans_le (rawRoots_card n p), ?_⟩
  change ((wheelRoots n a p).card : ℝ) / (p : ℝ) ≤ 4 / 5
  apply (div_le_iff₀ (by linarith : 0 < (p : ℝ))).mpr
  linarith only [hcR, hpR]

private theorem wheel_avoids_raw {n a p i : ℕ} (hp : p.Prime) (hd : ¬ p ∣ 1050)
    (h : (i : ZMod p) ∉ wheelRoots n a p) :
    ((1050 * i + a : ℕ) : ZMod p) ∉ rawRoots n p := by
  intro hBad
  apply h
  let : Fact p.Prime := ⟨hp⟩
  simp only [wheelRoots, affineForbidden, dite_eq_left hp, ite_eq_right hd, mem_image]
  refine ⟨_, hBad, ?_⟩
  have hD : (1050 : ZMod p) ≠ 0 :=
    fun hzero => hd ((ZMod.natCast_eq_zero_iff 1050 p).mp hzero)
  push_cast
  field_simp [hD]
  ring

private theorem raw_avoid_divisors {n q p : ℕ} (hqn : q ≤ n)
    (h : (q : ZMod p) ∉ rawRoots n p) :
    ¬ p ∣ n - q ∧ ¬ p ∣ q ∧ ¬ p ∣ q + 6 ∧
      ¬ p ∣ stripFive (n - q + 2) ∧ ¬ p ∣ stripFive (q + 2) ∧ ¬ p ∣ stripFive (q + 8) := by
  have avoidShift (k : ℕ) (hn : (q : ZMod p) ≠ -(k : ZMod p)) : ¬ p ∣ q + k := by
    intro hd
    have hzero := (ZMod.natCast_eq_zero_iff (q + k) p).mpr hd
    rw [Nat.cast_add] at hzero
    exact hn (by linear_combination hzero)
  have avoidLeft (k : ℕ) (hn : (q : ZMod p) ≠ (n : ZMod p) + (k : ZMod p)) :
      ¬ p ∣ n - q + k := by
    intro hd
    have hzero := (ZMod.natCast_eq_zero_iff (n - q + k) p).mpr hd
    rw [Nat.cast_add, Nat.cast_sub hqn] at hzero
    exact hn (by linear_combination -hzero)
  have h₀ : (q : ZMod p) ≠ -((0 : ℕ) : ZMod p) := fun he => h (by simp [rawRoots, he])
  have h₂ : (q : ZMod p) ≠ -((2 : ℕ) : ZMod p) := fun he => h (by simp [rawRoots, he])
  have h₆ : (q : ZMod p) ≠ -((6 : ℕ) : ZMod p) := fun he => h (by simp [rawRoots, he])
  have h₈ : (q : ZMod p) ≠ -((8 : ℕ) : ZMod p) := fun he => h (by simp [rawRoots, he])
  have hn₀ : (q : ZMod p) ≠ (n : ZMod p) + ((0 : ℕ) : ZMod p) := fun he => h (by simp [rawRoots, he])
  have hn₂ : (q : ZMod p) ≠ (n : ZMod p) + ((2 : ℕ) : ZMod p) := fun he => h (by simp [rawRoots, he])
  exact ⟨by simpa only [Nat.add_zero] using avoidLeft 0 hn₀,
    by simpa only [Nat.add_zero] using avoidShift 0 h₀, avoidShift 6 h₆,
    fun hd => avoidLeft 2 hn₂ (hd.trans (ChenAllResidueRows.strip_dvd _)),
    fun hd => avoidShift 2 h₂ (hd.trans (ChenAllResidueRows.strip_dvd _)),
    fun hd => avoidShift 8 h₈ (hd.trans (ChenAllResidueRows.strip_dvd _))⟩

private theorem wheel_sifted_values {n a z lo hi i : ℕ}
    (hq : 1050 * i + a ≤ n) (hsmall : LocalValues 210 n (1050 * i + a))
    (hiS : i ∈ sifted (wheelRoots n a) z lo hi) :
    LocalValues (primorial z) n (1050 * i + a) := by
  let q := 1050 * i + a
  have large (p : ℕ) (hp : p.Prime) (hpz : p ≤ z) (hd : ¬ p ∣ 1050) :
      ¬ p ∣ n - q ∧ ¬ p ∣ q ∧ ¬ p ∣ q + 6 ∧
      ¬ p ∣ stripFive (n - q + 2) ∧ ¬ p ∣ stripFive (q + 2) ∧ ¬ p ∣ stripFive (q + 8) := by
    have hpF : p ∈ FareyBrun.primes z := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hpz⟩, hp⟩
    exact raw_avoid_divisors hq (wheel_avoids_raw hp hd ((mem_filter.mp hiS).2 p hpF))
  have lift {t : ℕ} (hsmallT : t.Coprime 210)
      (hlarge : ∀ p : ℕ, p.Prime → p ≤ z → ¬ p ∣ 1050 → ¬ p ∣ t) :
      t.Coprime (primorial z) := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpP
    by_cases hpD : p ∣ 1050
    · have hpd : p ∣ 210 := by
        change p ∣ 210 * 5 at hpD
        exact (hp.dvd_mul.mp hpD).elim id (fun h => h.trans (by decide))
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpt, hpd⟩) hsmallT
    · exact hlarge p hp (hp.dvd_primorial_iff.mp hpP) hpD hpt
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hsmall
  exact ⟨lift h₁ (fun p hp hpz hd => (large p hp hpz hd).1),
    lift h₂ (fun p hp hpz hd => (large p hp hpz hd).2.1),
    lift h₃ (fun p hp hpz hd => (large p hp hpz hd).2.2.1),
    lift h₄ (fun p hp hpz hd => (large p hp hpz hd).2.2.2.1),
    lift h₅ (fun p hp hpz hd => (large p hp hpz hd).2.2.2.2.1),
    lift h₆ (fun p hp hpz hd => (large p hp hpz hd).2.2.2.2.2)⟩

/-- A finite lower bound on the actual balanced reflected line, using one
row selected by the checked modulus-1050 local theorem. -/
theorem balanced_six_finite {n z : ℕ} (hn : 20000 ≤ n) (hMod : n % 6 = 4) (hz : 2 ≤ z) :
    ∃ a < 1050, (n : ℝ) / 12600 * density (wheelRoots n a) z -
      (1 + 2 * (FareyBrun.blockCount z : ℝ)) * ((z ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2 ≤
        ((balancedCandidates (primorial z) n).card : ℝ) := by
  obtain ⟨a, ha, hrow⟩ := local_progression 7 n (by decide) (by decide) hMod
  let lo := n / 3150 + 1
  let hi := 2 * n / 3150 - 1
  let R := wheelRoots n a
  have hI : lo ≤ hi := by dsimp [lo, hi]; omega
  have hLength : n ≤ 6300 * (hi - lo + 1) := by dsimp [lo, hi]; omega
  let addr (i : ℕ) := 1050 * i + a
  have hMap : Set.MapsTo addr (↑(sifted R z lo hi) : Set ℕ)
      (↑(balancedCandidates (primorial z) n) : Set ℕ) := by
    intro i hiS
    have hInt := mem_Icc.mp (mem_filter.mp hiS).1
    have hBalance : addr i ∈ Icc (n / 3) (2 * n / 3) := by
      apply mem_Icc.mpr
      dsimp [addr, lo, hi] at hInt ⊢
      omega
    have hqn : addr i ≤ n := (mem_Icc.mp hBalance).2.trans (by omega)
    have haa : addr i ≡ a [MOD 150 * 7] := Nat.ModEq.modulus_mul_add
    exact mem_filter.mpr ⟨hBalance, wheel_sifted_values hqn (hrow _ hqn haa) hiS⟩
  have hInj : StrictMono addr := fun i j hij =>
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hij (by decide)) a
  have hImage : ((sifted R z lo hi).card : ℝ) ≤ ((balancedCandidates (primorial z) n).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card_of_injOn addr hMap hInj.injective.injOn)
  have hFin := interval_lower_six R hz hI (wheelRoots_local n a)
  rw [ChenSquareSample.RoughModel.primes_eq] at hFin
  change ((hi - lo + 1 : ℕ) : ℝ) * density R z / 2 - _ ≤ _ at hFin
  have hV : 0 ≤ density R z := by
    unfold density
    apply prod_nonneg
    intro p hp
    linarith only [(wheelRoots_local n a p (Nat.prime_of_mem_primesLE hp)).2]
  have hL : (n : ℝ) ≤ 6300 * ((hi - lo + 1 : ℕ) : ℝ) := by exact_mod_cast hLength
  have hMain : (n : ℝ) / 12600 * density R z ≤ ((hi - lo + 1 : ℕ) : ℝ) * density R z / 2 := by
    linarith only [mul_le_mul_of_nonneg_right hL hV]
  exact ⟨a, ha, (sub_le_sub_right hMain _).trans (hFin.trans hImage)⟩

/-- For every eligible target at scale at least X, the same power cutoff
gives balanced candidates avoiding all six local obstructions. -/
theorem balanced_six_rough_count :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ n ≥ X, n % 6 = 4 →
      let z := FareyBrun.cut X 262144
      c * (X : ℝ) / (1 + Real.log ((X : ℝ) + 1)) ^ 6 ≤
        ((balancedCandidates (primorial z) n).card : ℝ) := by
  obtain ⟨C, hC, hDensity⟩ := ChenSixLocalDensity.six_root_density
  let c := C / 25200
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, eventually_atTop.mp ?_⟩
  filter_upwards [FareyBrun.rounding_eventually 262144 (by decide),
    ChenRightWindowLogTwo.eventually_scale_log_pow_le 6 (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hc),
    eventually_ge_atTop (20000 : ℕ)] with X hRound hScale hX
  intro n hn hMod
  dsimp only
  let z := FareyBrun.cut X 262144
  let B := 1 + Real.log ((X : ℝ) + 1)
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos
    (Real.log_nonneg (by linarith only [hx.le]))
  have hz : 2 ≤ z := hRound.1
  have hzX : z ≤ X := (FareyBrun.cut_le_sqrt X 262144 (by omega) (by decide)).trans (Nat.sqrt_le_self _)
  obtain ⟨a, _, hFin⟩ := balanced_six_finite (hX.trans hn) hMod hz
  let V := density (wheelRoots n a) z
  let err : ℝ := (1 + 2 * (FareyBrun.blockCount z : ℝ)) * ((z ^ (8 * (256 + 2)) : ℕ) : ℝ) ^ 2
  have hBase := hDensity (wheelRoots n a) z (wheelRoots_small n a)
    (fun p hp => (wheelRoots_local n a p hp).1)
  have hDen := Real.log_le_log (by positivity : 0 < (z : ℝ) + 1)
    (by exact_mod_cast (Nat.add_le_add_right hzX 1) : (z : ℝ) + 1 ≤ (X : ℝ) + 1)
  have hBz : 0 < 1 + Real.log ((z : ℝ) + 1) :=
    add_pos_of_pos_of_nonneg one_pos
      (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) z]))
  have hPred : C / B ^ 6 ≤ V := (div_le_div_of_nonneg_left hC.le (pow_pos hBz _)
    (pow_le_pow_left₀ hBz.le (by dsimp [B]; linarith only [hDen]) 6)).trans hBase
  have hV : 0 ≤ V := (by positivity : 0 ≤ C / B ^ 6).trans hPred
  have hN : (X : ℝ) ≤ n := by exact_mod_cast hn
  have hMain : 2 * (c * (X : ℝ) / B ^ 6) ≤ (n : ℝ) / 12600 * V := by
    calc
      _ = ((X : ℝ) / 12600) * (C / B ^ 6) := by dsimp only [c]; ring
      _ ≤ ((X : ℝ) / 12600) * V := mul_le_mul_of_nonneg_left hPred (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hN (by norm_num)) hV
  have hD : (1 : ℝ) ≤ X.divisors.card := by
    exact_mod_cast (card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩ : 0 < X.divisors.card)
  have hErr : err ≤ 2 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp only [err]
    have hEsc := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (sq_nonneg (((z ^ (8 * (256 + 2)) : ℕ) : ℝ))) hD)
      (by positivity : 0 ≤ (1 + 2 * (FareyBrun.blockCount z : ℝ)))
    exact hEsc.trans hRound.2
  have hBS : B ≤ ChenRightWindowLogTwo.scaleLog X := by
    unfold B ChenRightWindowLogTwo.scaleLog
    push_cast
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith only [hx]))
  have hSmall := (pow_le_pow_left₀ hB.le hBS 6).trans hScale
  have hAbsorb : 2 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ c * (X : ℝ) / B ^ 6 := by
    apply (le_div_iff₀ (pow_pos hB _)).mpr
    calc
      _ ≤ (2 * (X : ℝ) ^ (3 / 4 : ℝ)) * (c / 2 * (X : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = c * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hx]; norm_num
  change (n : ℝ) / 12600 * V - err ≤
      ((balancedCandidates (primorial z) n).card : ℝ) at hFin
  change c * (X : ℝ) / B ^ 6 ≤ ((balancedCandidates (primorial z) n).card : ℝ)
  linarith only [hMain, hErr.trans hAbsorb, hFin]

/-- Every prime factor of a positive primorial-coprime value exceeds the cutoff. -/
theorem rough_factor_product_bound {t z : ℕ} (ht : 0 < t) (hc : t.Coprime (primorial z)) :
    (z + 1) ^ t.primeFactorsList.length ≤ t := by
  have hPr (p : ℕ) (hp : p ∈ t.primeFactorsList) : z + 1 ≤ p := by
    by_contra! h
    have hpP := Nat.prime_of_mem_primeFactorsList hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hpP, Nat.dvd_of_mem_primeFactorsList hp, hpP.dvd_primorial_iff.mpr (by omega)⟩) hc
  have hLower (l : List ℕ) (h : ∀ p ∈ l, z + 1 ≤ p) : (z + 1) ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h p (by simp)) (ih (fun r hr => h r (by simp [hr])))
  exact (hLower _ hPr).trans_eq (Nat.prod_primeFactorsList ht.ne')

theorem rough_factor_count_lt {t z k : ℕ} (ht : 0 < t) (hc : t.Coprime (primorial z))
    (hSize : t < (z + 1) ^ k) : t.primeFactorsList.length < k := by
  by_contra! h
  exact (not_le_of_gt hSize)
    ((pow_le_pow_right₀ (by omega : 1 ≤ z + 1) h).trans (rough_factor_product_bound ht hc))

/-- The square-root extraction threshold for a genuine prime. -/
theorem prime_of_rough_below_square {t z : ℕ} (ht : 1 < t) (hc : t.Coprime (primorial z))
    (hSize : t < (z + 1) ^ 2) : t.Prime := by
  have hlen := rough_factor_count_lt (by omega : 0 < t) hc hSize
  have hp := Nat.prod_primeFactorsList (n := t) (by omega)
  cases hList : t.primeFactorsList with
  | nil =>
    simp [hList] at hp
    omega
  | cons p l =>
    have hPrime : p.Prime := Nat.prime_of_mem_primeFactorsList (n := t) (by simp [hList])
    have hl : l = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [hList, List.length_cons] at hlen
      omega
    have he : p = t := by simpa [hList, hl] using hp
    exact he ▸ hPrime

/-- The cube-root extraction threshold for at most two prime factors. -/
theorem two_factors_of_rough_below_cube {t z : ℕ} (ht : 0 < t) (hc : t.Coprime (primorial z))
    (hSize : t < (z + 1) ^ 3) : t.primeFactorsList.length ≤ 2 := by
  have h := rough_factor_count_lt ht hc hSize
  omega

end ChenSixRoughWindow
