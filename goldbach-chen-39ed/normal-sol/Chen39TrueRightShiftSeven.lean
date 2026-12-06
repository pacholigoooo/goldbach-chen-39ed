import Chen39FixedCofactor

/-! Modulo seven on the genuine two-factor right marks in the 23 mod 30 row. -/

namespace Chen39TrueRightShiftSeven

open Finset Chen39FixedCofactor
open scoped Classical

private theorem prime_not_zero_mod_seven {p : ℕ} (hp : p.Prime) (hlarge : 7 < p) :
    p % 7 ≠ 0 := by
  intro hzero
  have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp
    (Nat.dvd_of_mod_eq_zero hzero)
  omega

theorem right_factor_seven_iff {a b d : ℕ} (h : RightQuotientMark23 a b d) :
    a = 7 ↔ d % 7 = 3 := by
  obtain ⟨hd, _, _, _, ha, hb, hab, hmul⟩ := h
  constructor
  · rintro rfl
    have hzero : (7 * b) % 7 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_right 7 b)
    omega
  · intro hmod
    have hdiv : 7 ∣ a * b := Nat.dvd_of_mod_eq_zero (by rw [hmul]; omega)
    have h₇ : Nat.Prime 7 := by decide
    rcases h₇.dvd_mul.mp hdiv with hA | hB
    · exact ((Nat.prime_dvd_prime_iff_eq h₇ ha).mp hA).symm
    · have heq := (Nat.prime_dvd_prime_iff_eq h₇ hb).mp hB
      have hcop : a.Coprime 30 := Nat.coprime_of_mul_modEq_one b (by
        change (a * b) % 30 = 1
        rw [hmul]
        omega)
      have ha₇ : 7 ≤ a := by
        by_contra! hsmall
        interval_cases a <;> norm_num at *
      omega

theorem right_residues_seven {a b d : ℕ} (h : RightQuotientMark23 a b d) (hd₇ : 7 < d) :
    d % 7 = 1 ∨ d % 7 = 3 ∨ d % 7 = 4 ∨ d % 7 = 5 := by
  have hf₀ := prime_not_zero_mod_seven h.2.1 hd₇
  have hf₁ := prime_not_zero_mod_seven h.2.2.1 (by omega)
  have hf₂ := prime_not_zero_mod_seven h.2.2.2.1 (by omega)
  omega

theorem right_residues_away_from_factor_seven {a b d : ℕ} (h : RightQuotientMark23 a b d)
    (hd₇ : 7 < d) (ha₇ : a ≠ 7) :
    d % 7 = 1 ∨ d % 7 = 4 ∨ d % 7 = 5 := by
  have hres := right_residues_seven h hd₇
  have hnot : d % 7 ≠ 3 := fun hh => ha₇ ((right_factor_seven_iff h).mpr hh)
  omega

/-- For these shifts, only pairs with exactly one smaller factor seven can remain. -/
theorem right_shift_requires_one_seven {a b a' b' d h : ℕ}
    (h₀ : RightQuotientMark23 a b d) (h₁ : RightQuotientMark23 a' b' (d + h))
    (hd₇ : 7 < d) (hh : h % 7 = 2 ∨ h % 7 = 5) :
    (a = 7 ∨ a' = 7) ∧ ¬ (a = 7 ∧ a' = 7) := by
  have hr₀ := right_residues_seven h₀ hd₇
  have hr₁ := right_residues_seven h₁ (by omega)
  rw [right_factor_seven_iff h₀, right_factor_seven_iff h₁]
  omega

theorem shift_two_residue_pairs {a b a' b' d h : ℕ} (h₀ : RightQuotientMark23 a b d)
    (h₁ : RightQuotientMark23 a' b' (d + h)) (hd₇ : 7 < d) (hh : h % 7 = 2) :
    (d % 7 = 1 ∧ (d + h) % 7 = 3) ∨ (d % 7 = 3 ∧ (d + h) % 7 = 5) := by
  have hr₀ := right_residues_seven h₀ hd₇
  have hr₁ := right_residues_seven h₁ (by omega)
  omega

theorem same_factor_shift_excludes_two_residues {a b b' d h : ℕ}
    (h₀ : RightQuotientMark23 a b d) (h₁ : RightQuotientMark23 a b' (d + h))
    (hd₇ : 7 < d) :
    (a * (b' - b)) % 7 ≠ 3 ∧ (a * (b' - b)) % 7 ≠ 4 := by
  have hfix : ¬ (h % 7 = 2 ∨ h % 7 = 5) := by
    intro hh
    obtain ⟨hyes, hno⟩ := right_shift_requires_one_seven h₀ h₁ hd₇ hh
    rcases hyes with hs | hs
    all_goals exact hno ⟨hs, hs⟩
  obtain ⟨_, _, _, _, _, _, _, hmul⟩ := h₀
  obtain ⟨_, _, _, _, _, _, _, hmul'⟩ := h₁
  have hstep : a * (b' - b) = 5 * h := by rw [Nat.mul_sub_left_distrib, hmul', hmul]; omega
  rw [hstep]
  omega

theorem same_factor_progression_step {a b b' d d' j : ℕ}
    (h₀ : RightQuotientMark23 a b d) (h₁ : RightQuotientMark23 a b' d')
    (hd₇ : 7 < d) (hstep : b' = b + 30 * j) :
    (a * j) % 7 ≠ 2 ∧ (a * j) % 7 ≠ 5 := by
  have hmul : a * b = 5 * d + 6 := h₀.2.2.2.2.2.2.2
  have hmul' : a * b' = 5 * d' + 6 := h₁.2.2.2.2.2.2.2
  have hprod : a * b' = a * b + 30 * (a * j) := by rw [hstep]; ring
  have hd' : d' = d + (6 * (a * j)) := by omega
  rw [hd'] at h₁
  have he := same_factor_shift_excludes_two_residues h₀ h₁ hd₇
  have hactual : a * (b' - b) = 30 * (a * j) := by
    rw [hstep, Nat.add_sub_cancel_left]
    ring
  rw [hactual] at he
  omega

def LargeWitness (m a b d : ℕ) : Prop :=
  d ≤ m ∧ 7 < d ∧ 7 < m - d ∧
    LeftQuotientMark23 (m - d) ∧ RightQuotientMark23 a b d

/-- Two genuine shifted left weights at a common target preserve the factor gap. -/
theorem genuine_left_difference_same_factor {m a b b' d h : ℕ}
    (h₀ : LargeWitness m a b d) (h₁ : LargeWitness m a b' (d + h)) :
    ((5 * (m - d) - 2) - (5 * (m - (d + h)) - 2)) = a * (b' - b) ∧
      (a * (b' - b)) % 7 ≠ 3 ∧ (a * (b' - b)) % 7 ≠ 4 := by
  obtain ⟨_, hd, _, _, hr⟩ := h₀
  obtain ⟨hdh, _, hc', _, hr'⟩ := h₁
  have hmul : a * b = 5 * d + 6 := hr.2.2.2.2.2.2.2
  have hmul' : a * b' = 5 * (d + h) + 6 := hr'.2.2.2.2.2.2.2
  have hstep : a * (b' - b) = 5 * h := by rw [Nat.mul_sub_left_distrib, hmul', hmul]; omega
  refine ⟨?_, same_factor_shift_excludes_two_residues hr hr' hd⟩
  rw [hstep]
  omega

private theorem left_residues {c : ℕ} (h : LeftQuotientMark23 c) (hc : 7 < c) :
    c % 7 ≠ 0 ∧ c % 7 ≠ 6 := by
  have hprime := prime_not_zero_mod_seven h.2.1 hc
  have hshift := prime_not_zero_mod_seven h.2.2 (by omega)
  omega

theorem witness_slot_four {m a b d : ℕ} (hm : m % 7 = 4) (h : LargeWitness m a b d)
    (ha : a ≠ 7) : d % 7 = 1 ∧ (m - d) % 7 = 3 := by
  obtain ⟨hmd, hd, hc, hleft, hright⟩ := h
  have hr := right_residues_away_from_factor_seven hright hd ha
  have hl := left_residues hleft hc
  omega

theorem witness_slot_zero_or_one {m a b d : ℕ} (hm : m % 7 = 0 ∨ m % 7 = 1)
    (h : LargeWitness m a b d) (ha : a ≠ 7) : d % 7 = 4 ∨ d % 7 = 5 := by
  obtain ⟨hmd, hd, hc, hleft, hright⟩ := h
  have hr := right_residues_away_from_factor_seven hright hd ha
  have hl := left_residues hleft hc
  omega

theorem no_shared_right_across_slots {m m' a b a' b' d : ℕ} (hm : m % 7 = 4)
    (hm' : m' % 7 = 0 ∨ m' % 7 = 1) (h : LargeWitness m a b d)
    (h' : LargeWitness m' a' b' d) (ha : a ≠ 7) (ha' : a' ≠ 7) : False := by
  have he := (witness_slot_four hm h ha).1
  have he' := witness_slot_zero_or_one hm' h' ha'
  omega

theorem both_endpoints_distinct_in_slots {m m' a b a' b' d d' : ℕ} (hm : m % 7 = 4)
    (hpick : (m' % 7 = 0 ∧ d' % 7 = 5) ∨ (m' % 7 = 1 ∧ d' % 7 = 4))
    (h : LargeWitness m a b d) (h' : LargeWitness m' a' b' d') (ha : a ≠ 7) :
    d ≠ d' ∧ m - d ≠ m' - d' := by
  have he := witness_slot_four hm h ha
  have hle := h'.1
  omega

theorem same_factor_modEq_step {a b b' d d' : ℕ} (h : RightQuotientMark23 a b d)
    (h' : RightQuotientMark23 a b' d') : d ≡ d' [MOD 6 * a] := by
  have hab : a * b = 5 * d + 6 := h.2.2.2.2.2.2.2
  have hab' : a * b' = 5 * d' + 6 := h'.2.2.2.2.2.2.2
  have hcop : a.Coprime 30 := Nat.coprime_of_mul_modEq_one b (by
    change (a * b) % 30 = 1
    rw [hab]
    have hd := h.1
    omega)
  have hp : a * b ≡ a * b' [MOD a] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a b)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a b')).symm
  rw [hab, hab'] at hp
  have ha₅ : a.Coprime 5 := hcop.of_dvd_right (by decide)
  have hdA := Nat.ModEq.cancel_left_of_coprime ha₅ (Nat.ModEq.add_right_cancel' 6 hp)
  have hd₆ : d ≡ d' [MOD 6] := by
    change d % 6 = d' % 6
    rw [h.1, h'.1]
  have hcop₆ : a.Coprime 6 := hcop.of_dvd_right (by decide)
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop₆.symm).mp ⟨hd₆, hdA⟩

private theorem card_le_of_modEq_interval {Q : Finset ℕ} {L U P : ℕ}
    (hQ : Q ⊆ Icc L U) (hmod : ∀ d ∈ Q, ∀ d' ∈ Q, d ≡ d' [MOD P]) :
    Q.card ≤ (U - L) / P + 1 := by
  rw [← card_range ((U - L) / P + 1)]
  apply card_le_card_of_injOn (fun d : ℕ => (d - L) / P)
  · intro d hd
    have hhi := (mem_Icc.mp (hQ hd)).2
    have hdi : (d - L) / P ≤ (U - L) / P := Nat.div_le_div_right (Nat.sub_le_sub_right hhi L)
    exact mem_range.mpr (Nat.lt_succ_of_le hdi)
  · intro d hd d' hd' heq
    have hLo := (mem_Icc.mp (hQ hd)).1
    have hLo' := (mem_Icc.mp (hQ hd')).1
    have hsub := Nat.ModEq.sub_right hLo hLo' (hmod d hd d' hd')
    have hEq := (Nat.ext_div_modEq_iff P (d - L) (d' - L)).mpr ⟨heq, hsub⟩
    omega

noncomputable def trueRightRow (a L U : ℕ) : Finset ℕ :=
  (Icc L U).filter (fun d => 7 < d ∧ ∃ b : ℕ, RightQuotientMark23 a b d)

theorem true_right_row_card_le (a L U : ℕ) :
    (trueRightRow a L U).card ≤ (U - L) / (6 * a) + 1 := by
  refine card_le_of_modEq_interval (filter_subset _ _) ?_
  intro d hd d' hd'
  obtain ⟨_, _, b, hrow⟩ := mem_filter.mp hd
  obtain ⟨_, _, b', hrow'⟩ := mem_filter.mp hd'
  exact same_factor_modEq_step hrow hrow'

theorem true_right_row_residue_card_le {a : ℕ} (ha : a ≠ 7) (L U r : ℕ) :
    ((trueRightRow a L U).filter (fun d => d % 7 = r)).card ≤ (U - L) / (42 * a) + 1 := by
  refine card_le_of_modEq_interval ((filter_subset _ _).trans (filter_subset _ _)) ?_
  intro d hd d' hd'
  obtain ⟨hD, hr⟩ := mem_filter.mp hd
  obtain ⟨hD', hr'⟩ := mem_filter.mp hd'
  obtain ⟨_, _, b, hrow⟩ := mem_filter.mp hD
  obtain ⟨_, _, b', hrow'⟩ := mem_filter.mp hD'
  have hA : a.Prime := hrow.2.2.2.2.1
  have hcopA : a.Coprime 7 := (Nat.coprime_primes hA (by decide)).mpr ha
  have hcop : (6 * a).Coprime 7 := Nat.coprime_mul_iff_left.mpr ⟨by decide, hcopA⟩
  have hmod₇ : d ≡ d' [MOD 7] := hr.trans hr'.symm
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨same_factor_modEq_step hrow hrow', hmod₇⟩
  have hEq : 6 * a * 7 = 42 * a := by ring
  rwa [hEq] at hmod

theorem true_right_row_card_le_away_from_seven {a : ℕ} (ha : a ≠ 7) (L U : ℕ) :
    (trueRightRow a L U).card ≤ 3 * ((U - L) / (42 * a) + 1) := by
  let S := trueRightRow a L U
  let C (r : ℕ) := S.filter fun d => d % 7 = r
  have hSub : S ⊆ C 1 ∪ C 4 ∪ C 5 := by
    intro d hd
    obtain ⟨_, hd₇, b, hmark⟩ := mem_filter.mp hd
    have hres := right_residues_away_from_factor_seven hmark hd₇ ha
    simp only [C, mem_union, mem_filter, hd, true_and]
    omega
  have hC (r : ℕ) : (C r).card ≤ (U - L) / (42 * a) + 1 :=
    true_right_row_residue_card_le ha L U r
  calc
    S.card ≤ (C 1 ∪ C 4 ∪ C 5).card := card_le_card hSub
    _ ≤ (C 1).card + (C 4).card + (C 5).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ 3 * ((U - L) / (42 * a) + 1) := by
      have h₁ := hC 1
      have h₄ := hC 4
      have h₅ := hC 5
      omega

noncomputable def markedRightSum (A : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ z ∈ A, if 7 < d ∧ RightQuotientMark23 z.1 z.2 d then w z d else 0

private theorem right_pair_unique {a b a' b' d : ℕ} (h : RightQuotientMark23 a b d)
    (h' : RightQuotientMark23 a' b' d) : (a, b) = (a', b') := by
  obtain ⟨_, _, _, _, ha, hb, hab, hmul⟩ := h
  obtain ⟨_, _, _, _, ha', hb', hab', hmul'⟩ := h'
  have hm := minFac_of_sorted_primes ha hb hab
  have hm' := minFac_of_sorted_primes ha' hb' hab'
  rw [hmul] at hm
  rw [hmul'] at hm'
  have haEq := hm.symm.trans hm'
  apply Prod.ext
  · exact haEq
  · change b = b'
    apply Nat.eq_of_mul_eq_mul_left ha.pos
    calc
      a * b = 5 * d + 6 := hmul
      _ = a' * b' := hmul'.symm
      _ = a * b' := by rw [haEq]

/-- One genuine sorted factorization per right input makes the row energies add exactly. -/
theorem marked_right_square_eq (A : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℕ → ℝ) (d : ℕ) :
    (markedRightSum A w d) ^ 2 =
      ∑ z ∈ A, if 7 < d ∧ RightQuotientMark23 z.1 z.2 d then (w z d) ^ 2 else 0 := by
  by_cases h : ∃ z ∈ A, 7 < d ∧ RightQuotientMark23 z.1 z.2 d
  · obtain ⟨z, hz, ht⟩ := h
    have hSingle (f : (ℕ × ℕ) → ℝ) :
        (∑ y ∈ A, if 7 < d ∧ RightQuotientMark23 y.1 y.2 d then f y else 0) = f z := by
      rw [sum_eq_single_of_mem z hz, ite_eq_left ht]
      intro y _ hyz
      have hnot : ¬ (7 < d ∧ RightQuotientMark23 y.1 y.2 d) := by
        intro hy
        exact hyz (right_pair_unique hy.2 ht.2)
      exact ite_eq_right hnot
    rw [markedRightSum, hSingle (fun y => w y d), hSingle (fun y => (w y d) ^ 2)]
  · have hZero (f : (ℕ × ℕ) → ℝ) :
        (∑ y ∈ A, if 7 < d ∧ RightQuotientMark23 y.1 y.2 d then f y else 0) = 0 := by
      apply sum_eq_zero
      intro y hy
      exact ite_eq_right (fun ht => h ⟨y, hy, ht⟩)
    rw [markedRightSum, hZero (fun y => w y d), hZero (fun y => (w y d) ^ 2)]
    norm_num

theorem aggregated_rows_energy (I : Finset ℕ) (A : Finset (ℕ × ℕ))
    (w : (ℕ × ℕ) → ℕ → ℝ) :
    (∑ d ∈ I, (markedRightSum A w d) ^ 2) =
      ∑ z ∈ A, ∑ d ∈ I,
        if 7 < d ∧ RightQuotientMark23 z.1 z.2 d then (w z d) ^ 2 else 0 := by
  rw [sum_comm (s := A) (t := I)]
  exact sum_congr rfl fun d _ => marked_right_square_eq A w d

private theorem markedRightSum_ne_zero_exists {A : Finset (ℕ × ℕ)}
    {w : (ℕ × ℕ) → ℕ → ℝ} {d : ℕ} (h : markedRightSum A w d ≠ 0) :
    ∃ z ∈ A, 7 < d ∧ RightQuotientMark23 z.1 z.2 d := by
  by_contra hEmpty
  apply h
  unfold markedRightSum
  apply sum_eq_zero
  intro z hz
  have hnot : ¬ (7 < d ∧ RightQuotientMark23 z.1 z.2 d) :=
    fun ht => hEmpty ⟨z, hz, ht⟩
  rw [ite_eq_right hnot]

private theorem product_zero_at_forbidden_shift {A A' : Finset (ℕ × ℕ)}
    {w w' : (ℕ × ℕ) → ℕ → ℝ} {d h : ℕ} (hh : h % 7 = 2 ∨ h % 7 = 5)
    (hclass : ∀ z ∈ A, ∀ z' ∈ A', z.1 = 7 ↔ z'.1 = 7) :
    markedRightSum A w d * markedRightSum A' w' (d + h) = 0 := by
  by_contra hprod
  obtain ⟨z, hz, hd, hright⟩ := markedRightSum_ne_zero_exists (left_ne_zero_of_mul hprod)
  obtain ⟨z', hz', _, hright'⟩ := markedRightSum_ne_zero_exists (right_ne_zero_of_mul hprod)
  obtain ⟨hone, hnot⟩ := right_shift_requires_one_seven hright hright' hd hh
  have hsame := hclass z hz z' hz'
  rcases hone with hs | hs
  · exact hnot ⟨hs, hsame.mp hs⟩
  · exact hnot ⟨hsame.mpr hs, hs⟩

private theorem markedRightSum_split (A : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℕ → ℝ) (d : ℕ) :
    markedRightSum A w d =
      markedRightSum (A.filter fun z => z.1 = 7) w d +
        markedRightSum (A.filter fun z => z.1 ≠ 7) w d := by
  unfold markedRightSum
  exact (sum_filter_add_sum_filter_not A (fun z => z.1 = 7) _).symm

/-- The residual uses exactly one factor-seven row, entry by entry, with arbitrary signs. -/
theorem forbidden_shift_cross_only (A A' : Finset (ℕ × ℕ)) (w w' : (ℕ × ℕ) → ℕ → ℝ)
    (d : ℕ) {h : ℕ} (hh : h % 7 = 2 ∨ h % 7 = 5) :
    markedRightSum A w d * markedRightSum A' w' (d + h) =
      markedRightSum (A.filter fun z => z.1 = 7) w d *
        markedRightSum (A'.filter fun z => z.1 ≠ 7) w' (d + h) +
      markedRightSum (A.filter fun z => z.1 ≠ 7) w d *
        markedRightSum (A'.filter fun z => z.1 = 7) w' (d + h) := by
  have hseven : markedRightSum (A.filter fun z => z.1 = 7) w d *
      markedRightSum (A'.filter fun z => z.1 = 7) w' (d + h) = 0 := by
    apply product_zero_at_forbidden_shift hh
    intro z hz z' hz'
    exact iff_of_true (mem_filter.mp hz).2 (mem_filter.mp hz').2
  have hother : markedRightSum (A.filter fun z => z.1 ≠ 7) w d *
      markedRightSum (A'.filter fun z => z.1 ≠ 7) w' (d + h) = 0 := by
    apply product_zero_at_forbidden_shift hh
    intro z hz z' hz'
    exact iff_of_false (mem_filter.mp hz).2 (mem_filter.mp hz').2
  rw [markedRightSum_split A w d, markedRightSum_split A' w' (d + h)]
  rw [add_mul, mul_add, mul_add, hseven, hother, zero_add, add_zero]

theorem forbidden_shift_correlation_zero (I : Finset ℕ) (A A' : Finset (ℕ × ℕ))
    (w w' : (ℕ × ℕ) → ℕ → ℝ) (g : ℕ → ℝ) {h : ℕ} (hh : h % 7 = 2 ∨ h % 7 = 5)
    (hA : ∀ z ∈ A, z.1 ≠ 7) (hA' : ∀ z ∈ A', z.1 ≠ 7) :
    (∑ d ∈ I, g d * (markedRightSum A w d * markedRightSum A' w' (d + h))) = 0 := by
  apply sum_eq_zero
  intro d _
  rw [product_zero_at_forbidden_shift hh (fun z hz z' hz' =>
    iff_of_false (hA z hz) (hA' z' hz')), mul_zero]

#print axioms right_shift_requires_one_seven
#print axioms same_factor_shift_excludes_two_residues
#print axioms same_factor_progression_step
#print axioms genuine_left_difference_same_factor
#print axioms no_shared_right_across_slots
#print axioms both_endpoints_distinct_in_slots
#print axioms true_right_row_card_le_away_from_seven
#print axioms marked_right_square_eq
#print axioms aggregated_rows_energy
#print axioms forbidden_shift_cross_only
#print axioms forbidden_shift_correlation_zero

end Chen39TrueRightShiftSeven
