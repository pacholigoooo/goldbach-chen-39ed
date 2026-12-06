import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic

open scoped BigOperators

namespace Chen39ThreeMarkSigned

def pos (t : ℝ) : ℝ := max 0 t

def profile : List ℝ → ℝ → ℝ
  | [], t => pos t
  | a :: tail, t => profile tail t - profile tail (t - a)

def cap (c d t : ℝ) : ℝ := pos t - pos (t - c) - pos (t - d) + pos (t - c - d)

private theorem pos_of_nonpos {t : ℝ} (ht : t ≤ 0) : pos t = 0 := max_eq_left ht

private theorem pos_of_nonneg {t : ℝ} (ht : 0 ≤ t) : pos t = t := max_eq_right ht

private theorem profile_of_nonpos (tail : List ℝ) (hs : ∀ a ∈ tail, 0 ≤ a)
    {t : ℝ} (ht : t ≤ 0) : profile tail t = 0 := by
  induction tail generalizing t with
  | nil => exact pos_of_nonpos ht
  | cons a tail ih =>
    have ha : 0 ≤ a := hs a (by simp)
    have htail : ∀ b ∈ tail, 0 ≤ b := fun b hb => hs b (by simp [hb])
    change profile tail t - profile tail (t - a) = 0
    rw [ih htail ht, ih htail (by linarith : t - a ≤ 0), sub_self]

private theorem profile_pair (c d t : ℝ) : profile [c, d] t = cap c d t := by
  simp only [profile, cap]
  ring

private theorem two_medium (tail : List ℝ) (hs : ∀ a ∈ tail, 0 ≤ a)
    {a b t : ℝ} (hab : 1 ≤ a + b) (ht : t ≤ 1) :
    profile (a :: b :: tail) t =
      profile tail t - profile tail (t - a) - profile tail (t - b) := by
  change (profile tail t - profile tail (t - b)) -
    (profile tail (t - a) - profile tail (t - a - b)) = _
  rw [profile_of_nonpos tail hs (by linarith : t - a - b ≤ 0), sub_zero]
  ring

private theorem three_medium (tail : List ℝ) (hs : ∀ a ∈ tail, 0 ≤ a)
    {a b e t : ℝ} (ha : (13 : ℝ) / 25 ≤ a) (hb : (13 : ℝ) / 25 ≤ b)
    (he : (13 : ℝ) / 25 ≤ e) (ht : t ≤ 1) :
    profile (a :: b :: e :: tail) t =
      profile tail t - profile tail (t - a) - profile tail (t - b) -
        profile tail (t - e) := by
  change profile (b :: e :: tail) t - profile (b :: e :: tail) (t - a) = _
  rw [two_medium tail hs (by linarith : 1 ≤ b + e) ht,
    two_medium tail hs (by linarith : 1 ≤ b + e) (by linarith : t - a ≤ 1)]
  rw [profile_of_nonpos tail hs (by linarith : t - a - b ≤ 0),
    profile_of_nonpos tail hs (by linarith : t - a - e ≤ 0)]
  ring

private theorem pos_shift {t c : ℝ} (hc : 0 ≤ c) :
    pos t - pos (t - c) = min (pos t) c := by
  rcases le_total t 0 with ht | ht
  · rw [pos_of_nonpos ht, pos_of_nonpos (by linarith : t - c ≤ 0),
      min_eq_left hc, sub_zero]
  · rw [pos_of_nonneg ht]
    rcases le_total t c with h | h
    · rw [pos_of_nonpos (sub_nonpos.mpr h), min_eq_left h, sub_zero]
    · rw [pos_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
      ring

private theorem cap_nonneg {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ cap c d t := by
  have harg : t - c - d = t - d - c := by ring
  unfold cap
  rw [harg]
  have h : pos (t - d) - pos (t - d - c) ≤ pos t - pos (t - c) := by
    rw [pos_shift hc, pos_shift hc]
    exact min_le_min_right _ (max_le_max_left _ (sub_le_self t hd))
  linarith

private theorem cap_at_one {c d : ℝ} (hc : c ≤ 1) (hd : d ≤ 1) :
    cap c d 1 = pos (c + d - 1) := by
  unfold cap
  rw [pos_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
    pos_of_nonneg (by linarith : 0 ≤ 1 - c), pos_of_nonneg (by linarith : 0 ≤ 1 - d)]
  rcases le_total (c + d) 1 with h | h
  · rw [pos_of_nonneg (by linarith : 0 ≤ 1 - c - d),
      pos_of_nonpos (by linarith : c + d - 1 ≤ 0)]
    ring
  · rw [pos_of_nonpos (by linarith : 1 - c - d ≤ 0),
      pos_of_nonneg (by linarith : 0 ≤ c + d - 1)]
    ring

private theorem cap_below_large {t c d : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (hdt : t ≤ d) :
    cap c d t = min t c := by
  unfold cap
  rw [pos_of_nonpos (by linarith : t - d ≤ 0),
    pos_of_nonpos (by linarith : t - c - d ≤ 0), sub_zero, add_zero,
    pos_shift hc, pos_of_nonneg ht]

private theorem two_extras_pos {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ s, (13 : ℝ) / 25 ≤ a j ∧ a j ≤ (11 : ℝ) / 20)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    pos (cap c d 1 - ∑ j ∈ s, cap c d (1 - a j)) =
      pos (c + d - 1 - ∑ j ∈ s, (1 - a j)) := by
  have hs0 : ∀ j ∈ s, 0 ≤ 1 - a j := fun j hj => by linarith [(ha j hj).2]
  have ht0 : 0 ≤ ∑ j ∈ s, (1 - a j) := Finset.sum_nonneg hs0
  rw [cap_at_one (hcd.trans hd) hd]
  rcases le_or_gt (c + d) 1 with h | h
  · have hsum : 0 ≤ ∑ j ∈ s, cap c d (1 - a j) :=
      Finset.sum_nonneg fun _ _ => cap_nonneg hc (hc.trans hcd)
    rw [pos_of_nonpos (by linarith : c + d - 1 ≤ 0),
      pos_of_nonpos (by linarith : 0 - ∑ j ∈ s, cap c d (1 - a j) ≤ 0),
      pos_of_nonpos (by linarith : c + d - 1 - ∑ j ∈ s, (1 - a j) ≤ 0)]
  · have hd' : (1 : ℝ) / 2 < d := by linarith
    have hsum : (∑ j ∈ s, cap c d (1 - a j)) = ∑ j ∈ s, min (1 - a j) c := by
      apply Finset.sum_congr rfl
      intro j hj
      exact cap_below_large hc (hs0 j hj) (by linarith [(ha j hj).1])
    rw [pos_of_nonneg (by linarith : 0 ≤ c + d - 1), hsum]
    by_cases hall : ∀ j ∈ s, 1 - a j ≤ c
    · congr 1
      congr 1
      exact Finset.sum_congr rfl (fun j hj => min_eq_left (hall j hj))
    · push Not at hall
      obtain ⟨j, hj, hjc⟩ := hall
      have h₁ : c ≤ ∑ i ∈ s, min (1 - a i) c := by
        have hle := Finset.single_le_sum (fun i hi => le_min (hs0 i hi) hc) hj
        simpa only [min_eq_right hjc.le] using hle
      have h₂ : c ≤ ∑ i ∈ s, (1 - a i) :=
        hjc.le.trans (Finset.single_le_sum hs0 hj)
      rw [pos_of_nonpos (by linarith : c + d - 1 - ∑ i ∈ s, min (1 - a i) c ≤ 0),
        pos_of_nonpos (by linarith : c + d - 1 - ∑ i ∈ s, (1 - a i) ≤ 0)]

private theorem list_pair_nonneg {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ∀ x ∈ [c, d], 0 ≤ x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> assumption

theorem four_positive_part {a b c d : ℝ}
    (ha : (13 : ℝ) / 25 ≤ a ∧ a ≤ (11 : ℝ) / 20)
    (hb : (13 : ℝ) / 25 ≤ b ∧ b ≤ (11 : ℝ) / 20)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    pos (profile [a, b, c, d] 1) = pos (a + b + c + d - 3) := by
  rw [two_medium [c, d] (list_pair_nonneg hc (hc.trans hcd))
    (by linarith [ha.1, hb.1] : 1 ≤ a + b) le_rfl]
  simp only [profile_pair]
  have h := two_extras_pos (Finset.univ : Finset (Fin 2)) ![a, b]
    (by intro j _; fin_cases j <;> assumption) hc hcd hd
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [← sub_add_eq_sub_sub, h]
  congr 1
  ring

theorem four_positive_extras {a b c d : ℝ}
    (ha : (13 : ℝ) / 25 ≤ a ∧ a ≤ (11 : ℝ) / 20)
    (hb : (13 : ℝ) / 25 ≤ b ∧ b ≤ (11 : ℝ) / 20)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hpos : 0 < profile [a, b, c, d] 1) :
    (9 : ℝ) / 10 < c ∧ (9 : ℝ) / 10 < d := by
  have h := four_positive_part ha hb hc hcd hd
  rw [pos_of_nonneg hpos.le] at h
  have hs : 0 < a + b + c + d - 3 := by
    by_contra! hnonpos
    rw [pos_of_nonpos hnonpos] at h
    linarith
  constructor <;> linarith [ha.2, hb.2]

private theorem pos_chord {a t : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : pos (t - a) ≤ t * (1 - a) := by
  apply max_le
  · exact mul_nonneg ht₀ (sub_nonneg.mpr ha₁)
  · nlinarith [mul_nonneg ha₀ (sub_nonneg.mpr ht₁)]

theorem four_with_three_medium {a b e c : ℝ}
    (ha : (13 : ℝ) / 25 ≤ a ∧ a ≤ (11 : ℝ) / 20)
    (hb : (13 : ℝ) / 25 ≤ b ∧ b ≤ (11 : ℝ) / 20)
    (he : (13 : ℝ) / 25 ≤ e ∧ e ≤ (11 : ℝ) / 20)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    profile [c, a, b, e] 1 ≤ -((7 : ℝ) / 20) * c := by
  change profile [a, b, e] 1 - profile [a, b, e] (1 - c) ≤ _
  have hemp : ∀ x ∈ ([] : List ℝ), 0 ≤ x := by simp
  rw [three_medium [] hemp ha.1 hb.1 he.1 le_rfl,
    three_medium [] hemp ha.1 hb.1 he.1 (by linarith : 1 - c ≤ 1)]
  simp only [profile]
  rw [pos_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
    pos_of_nonneg (by linarith [ha.2] : 0 ≤ 1 - a),
    pos_of_nonneg (by linarith [hb.2] : 0 ≤ 1 - b),
    pos_of_nonneg (by linarith [he.2] : 0 ≤ 1 - e),
    pos_of_nonneg (by linarith : 0 ≤ 1 - c)]
  have h₁ := pos_chord (by linarith [ha.1] : 0 ≤ a) (by linarith [ha.2] : a ≤ 1)
    (by linarith : 0 ≤ 1 - c) (by linarith : 1 - c ≤ 1)
  have h₂ := pos_chord (by linarith [hb.1] : 0 ≤ b) (by linarith [hb.2] : b ≤ 1)
    (by linarith : 0 ≤ 1 - c) (by linarith : 1 - c ≤ 1)
  have h₃ := pos_chord (by linarith [he.1] : 0 ≤ e) (by linarith [he.2] : e ≤ 1)
    (by linarith : 0 ≤ 1 - c) (by linarith : 1 - c ≤ 1)
  nlinarith [mul_nonneg hc₀ (show 33 / 20 - (a + b + e) ≥ 0 by
    linarith [ha.2, hb.2, he.2])]

theorem five_with_three_medium {a b e c d : ℝ}
    (ha : (13 : ℝ) / 25 ≤ a ∧ a ≤ (11 : ℝ) / 20)
    (hb : (13 : ℝ) / 25 ≤ b ∧ b ≤ (11 : ℝ) / 20)
    (he : (13 : ℝ) / 25 ≤ e ∧ e ≤ (11 : ℝ) / 20)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) : profile [a, b, e, c, d] 1 ≤ 0 := by
  rw [three_medium [c, d] (list_pair_nonneg hc (hc.trans hcd)) ha.1 hb.1 he.1 le_rfl]
  simp only [profile_pair]
  have h := two_extras_pos (Finset.univ : Finset (Fin 3)) ![a, b, e]
    (by intro j _; fin_cases j <;> assumption) hc hcd hd
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero] at h
  rw [← sub_add_eq_sub_sub, ← sub_add_eq_sub_sub]
  rw [pos_of_nonpos (by linarith [ha.2, hb.2, he.2] :
    c + d - 1 - ((1 - a) + ((1 - b) + (1 - e))) ≤ 0)] at h
  exact (le_max_right 0 _).trans_eq h

theorem half_debit_of_mass {W₂ W₃ credit₂ debit₃ : ℝ}
    (h₂ : W₂ / 25 ≤ credit₂) (h₃ : debit₃ ≤ 11 * W₃ / 25)
    (hr : (11 : ℝ) / 2 * W₃ ≤ W₂) : debit₃ / 2 ≤ credit₂ := by
  linarith

theorem mass_required_for_half {W₂ W₃ W₄ credit₂ credit₄ debit₃ : ℝ}
    (h₂ : credit₂ ≤ W₂ / 10) (h₄ : credit₄ ≤ W₄ / 10)
    (h₃ : (7 : ℝ) / 20 * W₃ ≤ debit₃)
    (hpay : debit₃ / 2 ≤ credit₂ + credit₄) :
    (7 : ℝ) / 4 * W₃ ≤ W₂ + W₄ := by
  linarith

theorem local_half_margin {β : ℝ} (hβ : β ≤ (3 : ℝ) / 52) :
    β ^ 2 / 60 ≤ β ^ 2 / 50 - 11 * β ^ 3 / 300 := by
  nlinarith [mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hβ), sq_nonneg β]

#print axioms four_positive_part
#print axioms four_positive_extras
#print axioms four_with_three_medium
#print axioms five_with_three_medium
#print axioms half_debit_of_mass
#print axioms mass_required_for_half
#print axioms local_half_margin

end Chen39ThreeMarkSigned
