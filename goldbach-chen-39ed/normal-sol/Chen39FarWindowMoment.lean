import Chen39FourRootUpper
import Chen39TargetDispersion

/-! The common left sieve for two actual Chen translates in the target window. -/

namespace Chen39FarWindowMoment

open Finset Chen39FourRootUpper Sol39ChenObstruction
open ChenSquareSample.RoughModel
open scoped Classical

open private ChenSquareSample.RoughModel.affine_card
  ChenSquareSample.RoughModel.affine_density ChenSquareSample.RoughModel.primes_eq
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private Chen39FourRootUpper.chosen_dvd from Chen39FourRootUpper

/-- Four roots of the two left Chen conditions, with their actual collisions. -/
noncomputable def commonRoots (h p : ℕ) : Finset (ZMod p) :=
  if p ≤ 5 then ∅ else {0, -2, -(h : ZMod p), -(h : ZMod p) - 2}

theorem commonRoots_local (h p : ℕ) :
    (commonRoots h p).card ≤ 4 ∧ localMass (commonRoots h) p ≤ 4 / 5 := by
  by_cases hp : p ≤ 5
  · norm_num [localMass, commonRoots, hp]
  have hp' : (6 : ℝ) ≤ p := by exact_mod_cast (show 6 ≤ p by omega)
  have hC : (commonRoots h p).card ≤ 4 := by
    rw [commonRoots, ite_eq_right hp]
    have h₁ := card_insert_le (0 : ZMod p) ({-2, -(h : ZMod p), -(h : ZMod p) - 2} : Finset _)
    have h₂ := card_insert_le (-2 : ZMod p) ({-(h : ZMod p), -(h : ZMod p) - 2} : Finset _)
    have h₃ := card_insert_le (-(h : ZMod p)) ({-(h : ZMod p) - 2} : Finset _)
    rw [card_singleton] at h₃
    omega
  refine ⟨hC, ?_⟩
  have hCr : ((commonRoots h p).card : ℝ) ≤ 4 := by exact_mod_cast hC
  unfold localMass
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr
  linarith

/-- Every missing root comes from one of the three left-shift collisions. -/
theorem commonRoots_card_add_collision (h p : ℕ) (hp : 7 ≤ p) :
    (commonRoots h p).card + (if (h : ZMod p) = 0 then 2 else 0) +
      (if (h : ZMod p) = 2 then 1 else 0) + (if (h : ZMod p) = -2 then 1 else 0) = 4 := by
  let A : Finset (ZMod p) := {0, -2}
  let B : Finset (ZMod p) := {-(h : ZMod p), -(h : ZMod p) - 2}
  have hTwo : (2 : ZMod p) ≠ 0 := by
    intro hZero
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hZero
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hNeg : (0 : ZMod p) ≠ -2 := (neg_ne_zero.mpr hTwo).symm
  have hDistinct : -(h : ZMod p) ≠ -(h : ZMod p) - 2 := by
    intro he
    apply hTwo
    linear_combination he
  have hA : A.card = 2 := by
    dsimp only [A]
    rw [card_insert_of_notMem (by simpa only [mem_singleton] using hNeg), card_singleton]
  have hB : B.card = 2 := by
    dsimp only [B]
    rw [card_insert_of_notMem (by simpa only [mem_singleton] using hDistinct), card_singleton]
  have hUnion : A ∪ B = commonRoots h p := by
    ext x
    simp only [A, B, commonRoots, ite_eq_right (show ¬ p ≤ 5 by omega),
      mem_union, mem_insert, mem_singleton]
    tauto
  have hZero : (0 : ZMod p) ∈ B ↔ (h : ZMod p) = 0 ∨ (h : ZMod p) = -2 := by
    simp only [B, mem_insert, mem_singleton]
    constructor
    · rintro (he | he)
      · exact Or.inl (by linear_combination he)
      · exact Or.inr (by linear_combination he)
    · rintro (he | he)
      · exact Or.inl (by linear_combination he)
      · exact Or.inr (by linear_combination he)
  have hMinus : (-2 : ZMod p) ∈ B ↔ (h : ZMod p) = 0 ∨ (h : ZMod p) = 2 := by
    simp only [B, mem_insert, mem_singleton]
    constructor
    · rintro (he | he)
      · exact Or.inr (by linear_combination he)
      · exact Or.inl (by linear_combination he)
    · rintro (he | he)
      · exact Or.inr (by linear_combination he)
      · exact Or.inl (by linear_combination he)
  have hInter : (A ∩ B).card =
      (if (h : ZMod p) = 0 ∨ (h : ZMod p) = -2 then 1 else 0) +
        (if (h : ZMod p) = 0 ∨ (h : ZMod p) = 2 then 1 else 0) := by
    calc
      _ = ∑ y ∈ A, if y ∈ B then (1 : ℕ) else 0 := by
        rw [← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
      _ = _ := by
        dsimp only [A]
        rw [sum_insert (by simpa only [mem_singleton] using hNeg), sum_singleton]
        simp only [hZero, hMinus]
  have hCard := card_union_add_card_inter A B
  rw [hUnion, hA, hB, hInter] at hCard
  by_cases hz : (h : ZMod p) = 0
  · simpa [hz, hTwo.symm, hNeg, Nat.add_assoc] using hCard
  · simpa [hz, Nat.add_assoc, Nat.add_comm] using hCard

noncomputable def leftPairRow (w h L U a u v : ℕ) : Finset ℕ :=
  (Icc L U).filter fun x => (x ≡ a [MOD 30]) ∧ w ^ 2 < x ∧
    LeftEndpoint x ∧ LeftEndpoint (x + h) ∧
    chosenFactor w (x + 2) = u ∧ chosenFactor w (x + h + 2) = v

private theorem row_divisibility {w h L U a u v x : ℕ}
    (hx : x ∈ leftPairRow w h L U a u v) :
    u ∣ x + 2 ∧ v ∣ x + h + 2 := by
  obtain ⟨_, _, _, _, _, hu, hv⟩ := mem_filter.mp hx
  exact ⟨hu ▸ Chen39FourRootUpper.chosen_dvd w (x + 2),
    hv ▸ Chen39FourRootUpper.chosen_dvd w (x + h + 2)⟩

theorem row_empty_of_incompatible (w h L U a u v : ℕ) (hh : ¬u.gcd v ∣ h) :
    leftPairRow w h L U a u v = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hu, hv⟩ := row_divisibility hx
  have hSub := Nat.dvd_sub ((Nat.gcd_dvd_right u v).trans hv) ((Nat.gcd_dvd_left u v).trans hu)
  have hEq : (x + h + 2) - (x + 2) = h := by omega
  exact hh (hEq ▸ hSub)

private theorem row_congruent {w h L U a u v x y : ℕ}
    (hx : x ∈ leftPairRow w h L U a u v) (hy : y ∈ leftPairRow w h L U a u v) :
    x ≡ y [MOD (30 : ℕ).lcm (u.lcm v)] := by
  have h₀ := (mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm
  obtain ⟨hxu, hxv⟩ := row_divisibility hx
  obtain ⟨hyu, hyv⟩ := row_divisibility hy
  have hDiv {d x y j : ℕ} (hx : d ∣ x + j) (hy : d ∣ y + j) : x ≡ y [MOD d] :=
    Nat.ModEq.add_right_cancel' j
      ((Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm)
  have hEq (x : ℕ) : x + h + 2 = x + (h + 2) := by omega
  rw [hEq x] at hxv
  rw [hEq y] at hyv
  exact Nat.mod_lcm h₀ (Nat.mod_lcm (hDiv hxu hyu) (hDiv hxv hyv))

private theorem row_avoids {w h L U a u v x p : ℕ} (hw : 2 ≤ w)
    (hx : x ∈ leftPairRow w h L U a u v) (hp : p.Prime) (hpw : p ≤ w)
    (hpd : ¬p ∣ (30 : ℕ).lcm (u.lcm v)) : (x : ZMod p) ∉ commonRoots h p := by
  obtain ⟨_, _, hxw, hxC, hxhC, hu, hv⟩ := mem_filter.mp hx
  have hwSq : w ≤ w ^ 2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left w (show 1 ≤ w by omega)
  have hLarge : w < x := hwSq.trans_lt hxw
  have hNoDvd {t : ℕ} (ht : t.Prime) (hLt : w < t) : ¬p ∣ t :=
    fun hd => (hpw.trans_lt hLt).ne ((Nat.prime_dvd_prime_iff_eq hp ht).mp hd)
  have hCastZero {t : ℕ} (ht : (t : ZMod p) = 0) : p ∣ t :=
    (ZMod.natCast_eq_zero_iff t p).mp ht
  have hNoFirst (hd : p ∣ x + 2) : False := by
    have hTag := (small_prime_eq_chosen (by omega) (by omega) hxC.2 hp hpw hd).trans hu
    exact hpd (hTag ▸ (Nat.dvd_lcm_left u v).trans (Nat.dvd_lcm_right 30 (u.lcm v)))
  have hNoSecond (hd : p ∣ x + h + 2) : False := by
    have hTag := (small_prime_eq_chosen (by omega) (by omega) hxhC.2 hp hpw hd).trans hv
    exact hpd (hTag ▸ (Nat.dvd_lcm_right u v).trans (Nat.dvd_lcm_right 30 (u.lcm v)))
  intro hRoot
  by_cases hp₅ : p ≤ 5
  · simp [commonRoots, hp₅] at hRoot
  rw [commonRoots, ite_eq_right hp₅] at hRoot
  simp only [mem_insert, mem_singleton] at hRoot
  rcases hRoot with h | h | h | h
  · exact hNoDvd hxC.1 hLarge (hCastZero h)
  · exact hNoFirst (hCastZero (by push_cast; rw [h]; ring))
  · exact hNoDvd hxhC.1 (by omega) (hCastZero (by push_cast; rw [h]; ring))
  · exact hNoSecond (hCastZero (by push_cast; rw [h]; ring))

/-- One genuine pair row. The quotient interval retains the common sieve factors
away from exactly the primes in the progression modulus. -/
theorem left_pair_row_upper (w h L U a u v : ℕ) (hw : 2 ≤ w) (hLU : L ≤ U) :
    let D := (30 : ℕ).lcm (u.lcm v)
    ((leftPairRow w h L U a u v).card : ℝ) ≤
      4 * ((U / D - L / D + 1 : ℕ) : ℝ) *
        (∏ p ∈ w.primesLE.filter (fun p => ¬p ∣ D), (1 - localMass (commonRoots h) p)) +
      (w : ℝ) ^ 2080 := by
  dsimp only
  let D := (30 : ℕ).lcm (u.lcm v)
  let A := leftPairRow w h L U a u v
  change (A.card : ℝ) ≤ 4 * ((U / D - L / D + 1 : ℕ) : ℝ) *
    (∏ p ∈ w.primesLE.filter (fun p => ¬p ∣ D), (1 - localMass (commonRoots h) p)) +
    (w : ℝ) ^ 2080
  by_cases hNon : A.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hNon
    let a₀ := x₀ % D
    let R := affineForbidden (commonRoots h) a₀ D
    have hRep {x : ℕ} (hx : x ∈ A) : a₀ + D * (x / D) = x := by
      have hMod : x % D = a₀ := row_congruent hx hx₀
      rw [← hMod, Nat.mod_add_div]
    have hInj : Set.InjOn (fun x : ℕ => x / D) A := by
      intro x hx y hy he
      exact (hRep hx).symm.trans ((congrArg (fun k => a₀ + D * k) he).trans (hRep hy))
    have hSub : A.image (fun x : ℕ => x / D) ⊆ sifted R w (L / D) (U / D) := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      have hI := mem_Icc.mp (mem_filter.mp hx).1
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_le_div_right hI.1, Nat.div_le_div_right hI.2⟩, ?_⟩
      intro p hp hbad
      rw [ChenSquareSample.RoughModel.primes_eq] at hp
      obtain ⟨hpw, hpP⟩ := Nat.mem_primesLE.mp hp
      let _ : Fact p.Prime := ⟨hpP⟩
      simp only [R, affineForbidden, dite_eq_left hpP] at hbad
      by_cases hpd : p ∣ D
      · simp [hpd] at hbad
      rw [ite_eq_right hpd] at hbad
      obtain ⟨v₀, hv₀, he⟩ := mem_image.mp hbad
      have hDn : (D : ZMod p) ≠ 0 := fun hh => hpd ((ZMod.natCast_eq_zero_iff D p).mp hh)
      have h₁ := (div_eq_iff hDn).mp he
      have h₂ := congrArg (fun x : ℕ => (x : ZMod p)) (hRep hx)
      simp only [Nat.cast_add, Nat.cast_mul] at h₂
      have heq : (x : ZMod p) = v₀ := by linear_combination -h₁ - h₂
      exact row_avoids hw hx hpP hpw hpd (heq.symm ▸ hv₀)
    have hLocal (p : ℕ) (hp : p.Prime) : (R p).card ≤ 4 ∧ localMass R p ≤ 4 / 5 := by
      have hh := ChenSquareSample.RoughModel.affine_card (commonRoots h) a₀ D hp
      by_cases hpd : p ∣ D
      · simp only [ite_eq_left hpd] at hh
        norm_num [localMass, R, hh]
      · rw [ite_eq_right hpd] at hh
        simpa only [localMass, R, hh] using commonRoots_local h p
    have hBound := interval_upper R hw (Nat.div_le_div_right hLU : L / D ≤ U / D) hLocal
    have hDensity : (∏ p ∈ w.primesLE, (1 - localMass R p)) =
        ∏ p ∈ w.primesLE.filter (fun p => ¬p ∣ D), (1 - localMass (commonRoots h) p) :=
      ChenSquareSample.RoughModel.affine_density (commonRoots h) a₀ D w
    rw [ChenSquareSample.RoughModel.primes_eq, hDensity,
      show 8 * (128 + 2) = 1040 by decide, Nat.cast_pow, ← pow_mul,
      show 1040 * 2 = 2080 by decide] at hBound
    exact (Nat.cast_le.mpr ((card_image_of_injOn hInj).symm.trans_le (card_le_card hSub))).trans hBound
  · have hEmpty : A = ∅ := not_nonempty_iff_eq_empty.mp hNon
    rw [hEmpty, card_empty, Nat.cast_zero]
    have hProd : 0 ≤ ∏ p ∈ w.primesLE.filter (fun p => ¬p ∣ D),
        (1 - localMass (commonRoots h) p) := prod_nonneg fun p _ => by
      linarith only [(commonRoots_local h p).2]
    positivity

/-- Hard Chen left translate for one summand of the target moment. -/
noncomputable def simultaneousTargets (W : Finset ℕ) (q r : ℕ) : Finset ℕ :=
  W.filter fun n => q ≤ n ∧ r ≤ n ∧ LeftEndpoint (n - q) ∧ LeftEndpoint (n - r)

noncomputable def targetWindow (L U s : ℕ) : Finset ℕ :=
  (Icc L U).filter fun n => n % 30 = s

/-- The row bound uses exactly the cleaned target pairs, after translating by the larger right end. -/
theorem clean_targets_row_card_eq (w L U s q r u v : ℕ) (hqr : q ≤ r) (hs : s < 30) :
    ((simultaneousTargets (targetWindow L U s) q r).filter (fun n =>
      w ^ 2 < n - r ∧ chosenFactor w (n - r + 2) = u ∧
        chosenFactor w (n - q + 2) = v)).card =
      (leftPairRow w (r - q) (L - r) (U - r) (s + 30 - r % 30) u v).card := by
  refine card_bij' (fun n _ => n - r) (fun x _ => r + x) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [simultaneousTargets, targetWindow, leftPairRow, mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨⟨⟨hnL, hnU⟩, hnS⟩, hnq, hnr, hnLeft, hnRight⟩, hnCut, hnu, hnv⟩ := hn
    have hDiff : n - r + (r - q) = n - q := by omega
    refine ⟨⟨by omega, by omega⟩, ?_, hnCut, hnRight, ?_, hnu, ?_⟩
    · change (n - r) % 30 = (s + 30 - r % 30) % 30
      omega
    · simpa only [hDiff] using hnLeft
    · simpa only [hDiff] using hnv
  · intro x hx
    simp only [simultaneousTargets, targetWindow, leftPairRow, mem_filter, mem_Icc] at hx ⊢
    obtain ⟨⟨hxL, hxU⟩, hxMod, hxCut, hxLeft, hxRight, hxu, hxv⟩ := hx
    have hDiff : r + x - q = x + (r - q) := by omega
    have hCancel : r + x - r = x := by omega
    change x % 30 = (s + 30 - r % 30) % 30 at hxMod
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simpa only [hDiff] using hxRight
    · simpa only [hCancel] using hxLeft
    · simpa only [hCancel] using hxCut
    · simpa only [hCancel] using hxu
    · simpa only [hDiff] using hxv
  · intro n hn
    have hnr := (mem_filter.mp (mem_filter.mp hn).1).2.2.1
    omega
  · intro x _
    omega

theorem small_targets_card_le (W : Finset ℕ) (w q r : ℕ) :
    ((simultaneousTargets W q r).filter (fun n => n - r ≤ w ^ 2)).card ≤ w ^ 2 + 1 := by
  let S := (simultaneousTargets W q r).filter (fun n => n - r ≤ w ^ 2)
  have hInj : Set.InjOn (fun n : ℕ => n - r) S := by
    intro a ha b hb h
    have ha' := (mem_filter.mp (mem_filter.mp ha).1).2.2.1
    have hb' := (mem_filter.mp (mem_filter.mp hb).1).2.2.1
    change a - r = b - r at h
    omega
  have hSub : S.image (fun n => n - r) ⊆ range (w ^ 2 + 1) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_filter.mp hn).2))
  exact (card_image_of_injOn hInj).symm.trans_le ((card_le_card hSub).trans_eq (card_range _))

theorem self_swap_mem {W : Finset ℕ} {q r : ℕ}
    (hq : LeftEndpoint q) (hr : LeftEndpoint r) (hW : q + r ∈ W) :
    q + r ∈ simultaneousTargets W q r := by
  rw [simultaneousTargets, mem_filter]
  exact ⟨hW, by omega, by omega, by simpa using hr, by simpa using hq⟩

theorem simultaneousTargets_card_eq {W : Finset ℕ} {q r : ℕ}
    (hq : LeftEndpoint q) (hr : LeftEndpoint r) :
    (simultaneousTargets W q r).card =
      (if q + r ∈ W then 1 else 0) + ((simultaneousTargets W q r).erase (q + r)).card := by
  by_cases hW : q + r ∈ W
  · have hm := self_swap_mem hq hr hW
    rw [ite_eq_left hW, add_comm, card_erase_add_one hm]
  · have hm : q + r ∉ simultaneousTargets W q r := fun h => hW (mem_filter.mp h).1
    rw [ite_eq_right hW, erase_eq_of_notMem hm, zero_add]

theorem fixed_five_swap_residue {q r : ℕ} (hq : q % 30 = 17) (hr : r % 30 = 17) :
    (q + r) % 30 = 4 := by omega

theorem fixed_five_right_residue {q b : ℕ} (hq : q % 6 = 5) (hb : q + 8 = 5 * b) :
    q % 30 = 17 := by omega

theorem fixed_five_left_residue {n q : ℕ} (hq : q ≤ n) (hm : q % 30 = 17) :
    (n % 30 = 4 → (n - q) % 30 = 17) ∧ (n % 30 = 16 → (n - q) % 30 = 29) := by
  omega

/-- For an opposite sign, the certified lower overlap is the usable direction. -/
theorem signed_kernel_upper {W : Finset ℕ} {q r : ℕ} (hq : LeftEndpoint q) (hr : LeftEndpoint r)
    (z B : ℝ) (hB : ((simultaneousTargets W q r).card : ℝ) ≤ B) :
    z * ((simultaneousTargets W q r).card : ℝ) ≤
      if 0 ≤ z then z * B else z * (if q + r ∈ W then 1 else 0) := by
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz]
    exact mul_le_mul_of_nonneg_left hB hz
  · rw [ite_eq_right hz]
    apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hz)
    by_cases hW : q + r ∈ W
    · rw [ite_eq_left hW]
      exact_mod_cast (card_pos.mpr ⟨_, self_swap_mem hq hr hW⟩)
    · simp [hW]

noncomputable def fixedFiveBand (X : ℕ) : Finset ℕ :=
  (Ioc (3 * X / 4) X).filter fun q => q % 30 = 17

noncomputable def frozenWindowClass (X s : ℕ) : Finset ℕ :=
  targetWindow (X + X / 2 + 1) (2 * X) s

theorem fixedFive_sum_in_window {X q r : ℕ}
    (hq : q ∈ fixedFiveBand X) (hr : r ∈ fixedFiveBand X) :
    q + r ∈ frozenWindowClass X 4 := by
  obtain ⟨⟨hql, hqu⟩, hqm⟩ := (show (_ ∧ _) ∧ _ from by
    simpa only [fixedFiveBand, mem_filter, mem_Ioc] using hq)
  obtain ⟨⟨hrl, hru⟩, hrm⟩ := (show (_ ∧ _) ∧ _ from by
    simpa only [fixedFiveBand, mem_filter, mem_Ioc] using hr)
  simp only [frozenWindowClass, targetWindow, mem_filter, mem_Icc]
  exact ⟨⟨by omega, by omega⟩, fixed_five_swap_residue hqm hrm⟩

noncomputable def farSwap (W Q : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ) : ℝ :=
  ∑ q ∈ Q, ∑ r ∈ Q.filter (fun r => ¬Chen39TargetDispersion.near Y q r),
    if q + r ∈ W then f q * f r else 0

noncomputable def nearSwap (Q : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ) : ℝ :=
  ∑ q ∈ Q, ∑ r ∈ Q.filter (Chen39TargetDispersion.near Y q), f q * f r

/-- Extract the certified swap contribution from the exact hard Chen kernel. -/
theorem far_kernel_eq_swap_add_erase (W Q : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ)
    (hQ : ∀ q ∈ Q, LeftEndpoint q) :
    (∑ q ∈ Q, ∑ r ∈ Q.filter (fun r => ¬Chen39TargetDispersion.near Y q r),
      f q * f r * ((simultaneousTargets W q r).card : ℝ)) =
    farSwap W Q f Y +
      ∑ q ∈ Q, ∑ r ∈ Q.filter (fun r => ¬Chen39TargetDispersion.near Y q r),
        f q * f r * (((simultaneousTargets W q r).erase (q + r)).card : ℝ) := by
  unfold farSwap
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r hr
  have hCard : ((simultaneousTargets W q r).card : ℝ) =
      ((if q + r ∈ W then 1 else 0 : ℕ) : ℝ) +
        (((simultaneousTargets W q r).erase (q + r)).card : ℝ) := by
    exact_mod_cast simultaneousTargets_card_eq (W := W) (hQ q hq) (hQ r (mem_filter.mp hr).1)
  rw [hCard]
  by_cases hW : q + r ∈ W <;> simp [hW, mul_add]

theorem fixedFive_farSwap_eq (X : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ fixedFiveBand X)
    (f : ℕ → ℝ) (Y : ℕ) :
    farSwap (frozenWindowClass X 4) Q f Y = (∑ q ∈ Q, f q) ^ 2 - nearSwap Q f Y := by
  apply eq_sub_of_add_eq
  rw [add_comm, nearSwap, farSwap, pow_two, sum_mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have hFar : (∑ r ∈ Q.filter (fun r => ¬Chen39TargetDispersion.near Y q r),
      if q + r ∈ frozenWindowClass X 4 then f q * f r else 0) =
      ∑ r ∈ Q.filter (fun r => ¬Chen39TargetDispersion.near Y q r), f q * f r := by
    apply sum_congr rfl
    intro r hr
    rw [ite_eq_left (fixedFive_sum_in_window (hQ hq) (hQ (mem_filter.mp hr).1))]
  rw [hFar, sum_filter_add_sum_filter_not _ (Chen39TargetDispersion.near Y q)]

theorem nearSwap_abs_le (Q : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ) :
    |nearSwap Q f Y| ≤ (2 * (Y : ℝ) + 1) * ∑ q ∈ Q, (f q) ^ 2 := by
  have h := Chen39TargetDispersion.near_energy_abs_le
    (W := ({0} : Finset ℕ)) (Q := Q) (A := fun _ _ => 1) (by simp) f Y
  simpa [nearSwap, Chen39TargetDispersion.kernel] using h

theorem fixedFive_farSwap_balanced_le (X : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ fixedFiveBand X) (f : ℕ → ℝ) (Y : ℕ) (hF : ∑ q ∈ Q, f q = 0) :
    farSwap (frozenWindowClass X 4) Q f Y ≤
      (2 * (Y : ℝ) + 1) * ∑ q ∈ Q, (f q) ^ 2 := by
  rw [fixedFive_farSwap_eq X Q hQ, hF, zero_pow (by decide), zero_sub]
  exact (neg_le_abs _).trans (nearSwap_abs_le Q f Y)

theorem fixedFive_farSwap_balanced_zero_cutoff (X : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ fixedFiveBand X) (f : ℕ → ℝ) (hF : ∑ q ∈ Q, f q = 0) :
    farSwap (frozenWindowClass X 4) Q f 0 = -(∑ q ∈ Q, (f q) ^ 2) := by
  rw [fixedFive_farSwap_eq X Q hQ, hF, zero_pow (by decide), zero_sub]
  congr 1
  unfold nearSwap
  apply sum_congr rfl
  intro q hq
  have hEq : Q.filter (Chen39TargetDispersion.near 0 q) = {q} := by
    ext r
    simp only [mem_filter, mem_singleton, Chen39TargetDispersion.near, add_zero]
    exact ⟨fun h => h.2.1.antisymm h.2.2, by rintro rfl; exact ⟨hq, le_rfl, le_rfl⟩⟩
  rw [hEq, sum_singleton, pow_two]

theorem fixedFive_farSwap_eq_zero_at_sixteen (X : ℕ) (Q : Finset ℕ)
    (hQ : Q ⊆ fixedFiveBand X) (f : ℕ → ℝ) (Y : ℕ) :
    farSwap (frozenWindowClass X 16) Q f Y = 0 := by
  unfold farSwap
  apply sum_eq_zero
  intro q hq
  apply sum_eq_zero
  intro r hr
  apply ite_eq_right
  intro h
  have hFour := (mem_filter.mp (fixedFive_sum_in_window
    (hQ hq) (hQ (mem_filter.mp hr).1))).2
  have hSixteen := (mem_filter.mp h).2
  omega

def triangleCount (Y q r : ℕ) : ℕ := Y + 1 - (max q r - min q r)

private noncomputable def slideMark (Y t q : ℕ) : ℝ :=
  if q ≤ t ∧ t ≤ q + Y then 1 else 0

private theorem slide_kernel (M Y q r : ℕ) (hq : q ≤ M) :
    Chen39TargetDispersion.kernel (range (M + Y + 1)) (slideMark Y) q r =
      (triangleCount Y q r : ℝ) := by
  unfold Chen39TargetDispersion.kernel
  have hCount :
      (range (M + Y + 1)).filter (fun t => (q ≤ t ∧ t ≤ q + Y) ∧ (r ≤ t ∧ t ≤ r + Y)) =
      Icc (max q r) (min q r + Y) := by
    ext t
    simp only [mem_filter, mem_range, mem_Icc]
    omega
  calc
    _ = ∑ t ∈ range (M + Y + 1), if (q ≤ t ∧ t ≤ q + Y) ∧ (r ≤ t ∧ t ≤ r + Y) then
          (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro t _
      by_cases h₁ : q ≤ t ∧ t ≤ q + Y <;> by_cases h₂ : r ≤ t ∧ t ≤ r + Y <;>
        simp [slideMark, h₁, h₂]
    _ = _ := by
      rw [← sum_filter, hCount, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, triangleCount]
      congr 1
      omega

noncomputable def triangleNear (Q : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ) : ℝ :=
  (∑ q ∈ Q, ∑ r ∈ Q, f q * f r * (triangleCount Y q r : ℝ)) / ((Y : ℝ) + 1)

/-- The triangular near quadratic form is an average of squares of sliding sums. -/
theorem triangleNear_nonneg (Q : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ) :
    0 ≤ triangleNear Q f Y := by
  let M := Q.sup id
  have hM {q : ℕ} (hq : q ∈ Q) : q ≤ M := Finset.le_sup (f := id) hq
  have hE :
      (∑ t ∈ range (M + Y + 1), (Chen39TargetDispersion.response Q (slideMark Y) f t) ^ 2) =
      ∑ q ∈ Q, ∑ r ∈ Q, f q * f r * (triangleCount Y q r : ℝ) := by
    rw [Chen39TargetDispersion.energy_eq]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro r _
    rw [slide_kernel M Y q r (hM hq)]
  rw [triangleNear, ← hE]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

noncomputable def triangleFarSwap (W Q : Finset ℕ) (f : ℕ → ℝ) (Y : ℕ) : ℝ :=
  ∑ q ∈ Q, ∑ r ∈ Q, if q + r ∈ W then
    f q * f r * (1 - (triangleCount Y q r : ℝ) / ((Y : ℝ) + 1)) else 0

theorem fixedFive_triangleFarSwap_eq (X : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ fixedFiveBand X)
    (f : ℕ → ℝ) (Y : ℕ) :
    triangleFarSwap (frozenWindowClass X 4) Q f Y =
      (∑ q ∈ Q, f q) ^ 2 - triangleNear Q f Y := by
  rw [triangleFarSwap, triangleNear, pow_two, sum_mul_sum]
  simp_rw [sum_div]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  rw [ite_eq_left (fixedFive_sum_in_window (hQ hq) (hQ hr))]
  ring

theorem fixedFive_triangleFarSwap_nonpos (X : ℕ) (Q : Finset ℕ) (hQ : Q ⊆ fixedFiveBand X)
    (f : ℕ → ℝ) (Y : ℕ) (hF : ∑ q ∈ Q, f q = 0) :
    triangleFarSwap (frozenWindowClass X 4) Q f Y ≤ 0 := by
  rw [fixedFive_triangleFarSwap_eq X Q hQ, hF, zero_pow (by decide), zero_sub]
  exact neg_nonpos.mpr (triangleNear_nonneg Q f Y)

#print axioms left_pair_row_upper
#print axioms clean_targets_row_card_eq
#print axioms fixedFive_farSwap_balanced_zero_cutoff

end Chen39FarWindowMoment
