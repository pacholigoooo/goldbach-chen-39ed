import Chen39LocalResidueMass

/-!
The affine progression sieve in Chen39LocalResidueMass can keep its exact
omitted Euler factors. This uses the affine roots and upper interval sieve
from the Apache-2.0 proof of the corresponding progression bound.
-/

namespace Chen39ExactOmittedMass

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor Chen39NextPositive
open scoped Classical Topology

open private Chen39NextPositive.twinRoots Chen39NextPositive.twin_roots_admissible
  Chen39NextPositive.twin_density_le Chen39NextPositive.primes_eq
  Chen39NextPositive.scale_log_le_twice_long_log from Chen39NextPositiveSieve
open private ChenSquareSample.RoughModel.affine_card ChenSquareSample.RoughModel.affine_density
  ChenSquareSample.RoughModel.interval_upper_zero from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

noncomputable def loss (d w : ℕ) : ℝ :=
  ∏ p ∈ w.primesLE.filter (fun p => p ∣ d), (1 - localMass Chen39NextPositive.twinRoots p)⁻¹

private theorem twin_factor_pos {p : ℕ} (hp : p.Prime) :
    0 < 1 - localMass Chen39NextPositive.twinRoots p := by
  linarith only [(Chen39NextPositive.twin_roots_admissible p hp).2]

theorem one_le_loss (d w : ℕ) : 1 ≤ loss d w := by
  unfold loss
  apply one_le_prod₀
  intro p hp
  have hprime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  apply (one_le_inv₀ (twin_factor_pos hprime)).2
  exact sub_le_self _ (by unfold localMass; positivity)

theorem density_omit_eq_loss (d w : ℕ) :
    (∏ p ∈ w.primesLE.filter (fun p => ¬ p ∣ d),
      (1 - localMass Chen39NextPositive.twinRoots p)) =
        loss d w * density Chen39NextPositive.twinRoots w := by
  let f (p : ℕ) := 1 - localMass Chen39NextPositive.twinRoots p
  let omitted := w.primesLE.filter (fun p => p ∣ d)
  let kept := w.primesLE.filter (fun p => ¬ p ∣ d)
  have hpart : (∏ p ∈ omitted, f p) * (∏ p ∈ kept, f p) =
      density Chen39NextPositive.twinRoots w :=
    prod_filter_mul_prod_filter_not ..
  have hcancel : (∏ p ∈ omitted, (f p)⁻¹ * f p) = 1 := by
    apply prod_eq_one
    intro p hp
    exact inv_mul_cancel₀ (twin_factor_pos (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).ne'
  change (∏ p ∈ kept, f p) = loss d w * density Chen39NextPositive.twinRoots w
  calc
    _ = (∏ p ∈ omitted, (f p)⁻¹ * f p) * (∏ p ∈ kept, f p) := by rw [hcancel, one_mul]
    _ = _ := by rw [prod_mul_distrib, mul_assoc, hpart, loss]

private theorem sifted_progression_exact (R : (p : ℕ) → Finset (ZMod p)) (w X a d : ℕ)
    (hr : ∀ p, p.Prime → (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5) :
    (((sifted R w 0 X).filter (fun n => Nat.ModEq d n a)).card : ℝ) ≤
      4 * ((X : ℝ) / d + 1) * (∏ p ∈ w.primesLE.filter (fun p => ¬ p ∣ d),
        (1 - localMass R p)) + ((w : ℝ) ^ 1040) ^ 2 := by
  let S := (sifted R w 0 X).filter (fun n => Nat.ModEq d n a)
  let A := a % d
  let R' := affineForbidden R A d
  have hn {n : ℕ} (h : Nat.ModEq d n a) : A + d * (n / d) = n := by
    have h' : n % d = A := h
    rw [← h']
    exact Nat.mod_add_div n d
  have hinj : Set.InjOn (fun n => n / d) S := by
    intro n hm j hj he
    exact (hn (mem_filter.mp hm).2).symm.trans
      ((congrArg (fun t => A + d * t) he).trans (hn (mem_filter.mp hj).2))
  have hsub : S.image (fun n => n / d) ⊆ sifted R' w 0 (X / d) := by
    intro t ht
    obtain ⟨n, hnS, rfl⟩ := mem_image.mp ht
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
    have h₀ : (d : ZMod p) ≠ 0 := fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)
    have h₁ := (div_eq_iff h₀).mp hv'
    have h₂ := congrArg (fun t : ℕ => (t : ZMod p)) (hn he)
    simp only [Nat.cast_add, Nat.cast_mul] at h₂
    have heq : (n : ZMod p) = v := by linear_combination -h₁ - h₂
    rwa [heq]
  have hlocal (p : ℕ) (hp : p.Prime) : (R' p).card ≤ 4 ∧ localMass R' p ≤ 4 / 5 := by
    have hh := ChenSquareSample.RoughModel.affine_card R A d hp
    by_cases hpd : p ∣ d
    · simp only [ite_eq_left hpd] at hh
      norm_num [localMass, R', hh]
    · rw [ite_eq_right hpd] at hh
      simpa only [localMass, R', hh] using hr p hp
  have hu := ChenSquareSample.RoughModel.interval_upper_zero R' w (X / d) hlocal
  rw [show density R' w = _ from ChenSquareSample.RoughModel.affine_density R A d w] at hu
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj] at hcard
  refine (Nat.cast_le.mpr hcard).trans (hu.trans ?_)
  rw [show 8 * (128 + 2) = 1040 by decide, Nat.cast_pow]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ ?_) le_rfl
  · exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl) (by norm_num)
  · exact prod_nonneg fun p hp => by
      linarith only [(hr p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)).2]

private theorem clean_pair_card_le (N w d a : ℕ) (ha : a < d) :
    (((Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2) ∧ n % d = a)).card : ℝ) ≤
      4 * ((2 * (N : ℝ)) / d + 1) * (loss d w * density Chen39NextPositive.twinRoots w) +
        ((w : ℝ) ^ 1040) ^ 2 := by
  let S := (Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2) ∧ n % d = a)
  have hS : S ⊆ (sifted Chen39NextPositive.twinRoots w 0 (2 * N)).filter
      (fun n => Nat.ModEq d n a) := by
    intro n hn
    obtain ⟨hI, hFirst, hSecond, hResidue⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (mem_Ioc.mp hI).2⟩, ?_⟩, ?_⟩
    · intro p hp hBad
      rw [Chen39NextPositive.primes_eq] at hp
      simp only [Chen39NextPositive.twinRoots, mem_insert, mem_singleton] at hBad
      rcases hBad with h | h
      · exact hFirst p hp ((ZMod.natCast_eq_zero_iff n p).mp h)
      · have hz : ((n + 2 : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; ring
        exact hSecond p hp ((ZMod.natCast_eq_zero_iff _ p).mp hz)
    · change n % d = a % d
      exact hResidue.trans (Nat.mod_eq_of_lt ha).symm
  refine (Nat.cast_le.mpr (card_le_card hS)).trans ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat, density_omit_eq_loss] using
    sifted_progression_exact Chen39NextPositive.twinRoots w (2 * N) a d
      Chen39NextPositive.twin_roots_admissible

/-- The mass in a single progression retains only the exact local loss.
The implied constant depends on the fixed roughness exponent. -/
theorem genuine_residue_mass_exact {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ N : ℕ in atTop, ∀ w d a : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (2 * N) 131072 →
      ρ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (w : ℝ) →
      0 < d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) → a < d →
      (∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % d = a), genuine (3 * N) w n) ≤
        loss d w * (G * (N : ℝ) / ((d : ℝ) * scaleLog N)) := by
  let G : ℝ := 96 / ρ ^ 2 + 1
  refine ⟨G, by dsimp [G]; positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with N hN hLogN hPower w d a hw hCut hRough hd hdN ha
  let D := scaleLog N
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hD : 0 < D := scale_log_pos N
  have hdp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hLoss : 1 ≤ loss d w := one_le_loss d w
  have hLoss₀ : 0 ≤ loss d w := zero_le_one.trans hLoss
  have hBLog : 1 ≤ Real.log ((3 * N : ℕ) : ℝ) :=
    (show 1 ≤ Real.log (N : ℝ) from hLogN).trans (Real.log_le_log hx (Nat.cast_le.mpr (by omega)))
  have hCutR : (w : ℝ) ≤ (((2 * N : ℕ) : ℝ)) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hCut).trans (Nat.floor_le (by positivity))
  have hErr₁ : ((w : ℝ) ^ 1040) ^ 2 ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hBase : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hBasePos := zero_lt_one.trans_le hBase
    calc
      _ ≤ (((2 * N : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← pow_mul]
        refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hCutR _).trans ?_
        rw [← Real.rpow_mul_natCast hBasePos.le]
        exact Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
      _ ≤ _ := by
        push_cast
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hErr : ((w : ℝ) ^ 1040) ^ 2 ≤ (N : ℝ) / ((d : ℝ) * D ^ 2) := by
    apply (le_div_iff₀ (show 0 < (d : ℝ) * D ^ 2 by positivity)).mpr
    have hHalf : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx]
      norm_num
    have hFull : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = N := by
      rw [← Real.rpow_add hx]
      norm_num
    calc
      _ ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) *
          ((N : ℝ) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))) := by
        exact mul_le_mul hErr₁ (mul_le_mul hdN hPower (sq_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by rw [hHalf, hFull]
  have hShort : (ρ / 2) * D ≤ Real.log ((w : ℝ) + 1) := by
    have hW : (w : ℝ) ≤ (w : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    have hGrow := hRough.trans (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < w)) hW)
    have hLong := mul_le_mul_of_nonneg_left
      (Chen39NextPositive.scale_log_le_twice_long_log hBLog) (half_pos hρ).le
    linarith only [hGrow, hLong]
  have hDensity : density Chen39NextPositive.twinRoots w ≤ 2 / ((ρ / 2) * D) ^ 2 := by
    refine (Chen39NextPositive.twin_density_le w hw).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by positivity))
      (pow_le_pow_left₀ (by positivity) hShort _)
  have hDensity₀ : 0 ≤ density Chen39NextPositive.twinRoots w :=
    prod_nonneg fun p hp => (twin_factor_pos (Nat.prime_of_mem_primesLE hp)).le
  have hOne : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ) := (le_div_iff₀ hdp).mpr (by
    rw [one_mul]
    exact hdN.trans ((Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)))
  have hSize : 4 * (2 * (N : ℝ) / (d : ℝ) + 1) ≤ 12 * ((N : ℝ) / (d : ℝ)) := by
    rw [mul_div_assoc]
    linarith only [hOne]
  let A := (Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2) ∧ n % d = a)
  have hCard : (A.card : ℝ) ≤ loss d w * (G * (N : ℝ) / ((d : ℝ) * D ^ 2)) := by
    calc
      _ ≤ 4 * (2 * (N : ℝ) / d + 1) * (loss d w * density Chen39NextPositive.twinRoots w) +
            ((w : ℝ) ^ 1040) ^ 2 := clean_pair_card_le N w d a ha
      _ ≤ 12 * ((N : ℝ) / d) * (loss d w * (2 / ((ρ / 2) * D) ^ 2)) +
            loss d w * ((N : ℝ) / ((d : ℝ) * D ^ 2)) := by
        refine add_le_add ?_ (hErr.trans ?_)
        · exact mul_le_mul hSize (mul_le_mul_of_nonneg_left hDensity hLoss₀)
            (mul_nonneg hLoss₀ hDensity₀) (by positivity)
        · simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hLoss (show 0 ≤ (N : ℝ) / ((d : ℝ) * D ^ 2) by positivity)
      _ = _ := by
        dsimp [G]
        field_simp [hdp.ne', hρ.ne', hD.ne']
        ring
  let U := (Ioc N (2 * N)).filter (fun n => n % d = a)
  have hRestrict : (∑ n ∈ A, genuine (3 * N) w n) = ∑ n ∈ U, genuine (3 * N) w n := by
    apply sum_subset
    · intro n hn
      obtain ⟨hnI, _, _, hnD⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnI, hnD⟩
    · intro n hn hNo
      by_contra hNonzero
      obtain ⟨_, _, hR₁, hR₂⟩ := genuine_support hNonzero
      obtain ⟨hI, hDa⟩ := mem_filter.mp hn
      exact hNo (mem_filter.mpr ⟨hI, hR₁, hR₂, hDa⟩)
  change (∑ n ∈ U, genuine (3 * N) w n) ≤ _
  rw [← hRestrict]
  have hL : 0 ≤ Real.log ((3 * N : ℕ) : ℝ) := Real.log_natCast_nonneg _
  calc
    _ ≤ ∑ _n ∈ A, Real.log ((3 * N : ℕ) : ℝ) := sum_le_sum fun n _ => (genuine_bounds hL w n).2
    _ = Real.log ((3 * N : ℕ) : ℝ) * (A.card : ℝ) := by simp [mul_comm]
    _ ≤ D * (loss d w * (G * (N : ℝ) / ((d : ℝ) * D ^ 2))) :=
      mul_le_mul (scale_log_ge_block_log N) hCard (Nat.cast_nonneg _) hD.le
    _ = _ := by
      change D * (loss d w * (G * (N : ℝ) / ((d : ℝ) * D ^ 2))) =
        loss d w * (G * (N : ℝ) / ((d : ℝ) * D))
      field_simp [hdp.ne', hD.ne']

#print axioms one_le_loss
#print axioms density_omit_eq_loss
#print axioms genuine_residue_mass_exact

end Chen39ExactOmittedMass
