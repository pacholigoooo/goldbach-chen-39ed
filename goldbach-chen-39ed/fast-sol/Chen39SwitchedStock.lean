import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! A stock is an array of representations, indexed independently of the value
represented. Endpoint subtraction and removal of nonunits preserve its actual
multiplicities. The distribution input is an endpoint estimate for that stock. -/

namespace Chen39SwitchedStock

open Finset
open scoped Classical
noncomputable section

variable {α : Type*}

def mass (A : Finset α) (P : α → Prop) : ℝ :=
  ∑ x ∈ A, if P x then 1 else 0

theorem mass_eq_card (A : Finset α) (P : α → Prop) :
    mass A P = ((A.filter P).card : ℝ) := by
  rw [mass, ← sum_filter]
  simp

def through (A : Finset α) (t : α → ℕ) (U : ℕ) : Finset α :=
  A.filter (fun x => t x ≤ U)

def interval (A : Finset α) (t : α → ℕ) (L U : ℕ) : Finset α :=
  A.filter (fun x => L < t x ∧ t x ≤ U)

def unitError (A : Finset α) (t : α → ℕ) (d a : ℕ) : ℝ :=
  mass A (fun x => t x ≡ a [MOD d]) -
    mass A (fun x => (t x).Coprime d) / (d.totient : ℝ)

def fullError (A : Finset α) (t : α → ℕ) (d a : ℕ) : ℝ :=
  mass A (fun x => t x ≡ a [MOD d]) - (A.card : ℝ) / (d.totient : ℝ)

theorem mass_interval_eq_sub (A : Finset α) (t : α → ℕ) {L U : ℕ} (hLU : L ≤ U)
    (P : α → Prop) :
    mass (interval A t L U) P = mass (through A t U) P - mass (through A t L) P := by
  unfold mass interval through
  simp only [sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hP : P x
  · by_cases hL : t x ≤ L
    · simp [hP, hL, hL.trans hLU, not_lt.mpr hL]
    · simp [hP, hL, lt_of_not_ge hL]
  · simp [hP]

theorem abs_unit_interval_le_endpoints (A : Finset α) (t : α → ℕ) {L U : ℕ}
    (hLU : L ≤ U) (d a : ℕ) :
    |unitError (interval A t L U) t d a| ≤
      |unitError (through A t L) t d a| + |unitError (through A t U) t d a| := by
  have hEq : unitError (interval A t L U) t d a =
      unitError (through A t U) t d a - unitError (through A t L) t d a := by
    unfold unitError
    rw [mass_interval_eq_sub A t hLU, mass_interval_eq_sub A t hLU, sub_div]
    ring
  rw [hEq]
  simpa only [sub_zero, zero_sub, abs_neg, add_comm] using
    abs_sub_le (unitError (through A t U) t d a) 0 (unitError (through A t L) t d a)

theorem shifted_interval_congruence {m j L U a d : ℕ} (hm : j ≤ m) :
    (L < m - j ∧ m - j ≤ U ∧ m - j ≡ a [MOD d]) ↔
      (L + j < m ∧ m ≤ U + j ∧ m ≡ a + j [MOD d]) := by
  have he : m - j + j = m := Nat.sub_add_cancel hm
  constructor
  · rintro ⟨hL, hU, hClass⟩
    refine ⟨by omega, by omega, ?_⟩
    simpa only [he] using hClass.add_right j
  · rintro ⟨hL, hU, hClass⟩
    refine ⟨by omega, by omega, ?_⟩
    exact Nat.ModEq.add_right_cancel' j (by simpa only [he] using hClass)

private theorem card_dvd_le_fibers (A : Finset α) (t : α → ℕ) {U r C : ℕ} (hr : 0 < r)
    (hRange : ∀ x ∈ A, 0 < t x ∧ t x ≤ U)
    (hMult : ∀ m : ℕ, (A.filter (fun x => t x = m)).card ≤ C) :
    (A.filter (fun x => r ∣ t x)).card ≤ C * (U / r) := by
  let S := A.filter (fun x => r ∣ t x)
  let quot := fun x : α => t x / r
  have hMap (x : α) (hx : x ∈ S) : quot x ∈ Icc 1 (U / r) := by
    obtain ⟨hxA, hxD⟩ := mem_filter.mp hx
    obtain ⟨hxP, hxU⟩ := hRange x hxA
    apply mem_Icc.mpr
    refine ⟨?_, Nat.div_le_div_right hxU⟩
    apply (Nat.le_div_iff_mul_le hr).mpr
    simpa only [one_mul] using Nat.le_of_dvd hxP hxD
  have hFib (m : ℕ) : (S.filter (fun x => quot x = m)).card ≤ C := by
    refine (card_le_card (show S.filter (fun x => quot x = m) ⊆
      A.filter (fun x => t x = m * r) from ?_)).trans (hMult _)
    intro x hx
    obtain ⟨hxS, hq⟩ := mem_filter.mp hx
    obtain ⟨hxA, hxD⟩ := mem_filter.mp hxS
    exact mem_filter.mpr ⟨hxA, (Nat.div_mul_cancel hxD).symm.trans (congrArg (· * r) hq)⟩
  calc
    S.card = ∑ m ∈ Icc 1 (U / r), (S.filter (fun x => quot x = m)).card := by
      simpa using
        (sum_fiberwise_of_maps_to (g := quot) hMap (fun _ => (1 : ℕ))).symm
    _ ≤ ∑ _m ∈ Icc 1 (U / r), C := sum_le_sum (fun m _ => hFib m)
    _ = C * (U / r) := by simp [Nat.card_Icc, Nat.mul_comm]

theorem nonunits_card_le (A : Finset α) (t : α → ℕ) {U d Y C : ℕ}
    (hd : 0 < d) (hY : 0 < Y)
    (hRange : ∀ x ∈ A, 0 < t x ∧ t x ≤ U)
    (hSmall : ∀ x ∈ A, ∀ r : ℕ, r.Prime → r ∣ t x → Y ≤ r)
    (hMult : ∀ m : ℕ, (A.filter (fun x => t x = m)).card ≤ C) :
    (A.filter (fun x => ¬ (t x).Coprime d)).card ≤ d.primeFactors.card * (C * (U / Y)) := by
  let S := fun r : ℕ => A.filter (fun x => r ∣ t x)
  have hUnion : A.filter (fun x => ¬ (t x).Coprime d) ⊆ d.primeFactors.biUnion S := by
    intro x hx
    obtain ⟨hxA, hxN⟩ := mem_filter.mp hx
    obtain ⟨r, hr, hrT, hrD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hxN
    exact mem_biUnion.mpr ⟨r, hr.mem_primeFactors hrD hd.ne', mem_filter.mpr ⟨hxA, hrT⟩⟩
  have hCount (r : ℕ) (hr : r ∈ d.primeFactors) : (S r).card ≤ C * (U / Y) := by
    have hrP := Nat.prime_of_mem_primeFactors hr
    by_cases hrY : Y ≤ r
    · exact (card_dvd_le_fibers A t hrP.pos hRange hMult).trans
        (Nat.mul_le_mul_left C (Nat.div_le_div_left hrY hY))
    · have hEmpty : S r = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx hdiv
        exact hrY (hSmall x hx r hrP hdiv)
      simp [hEmpty]
  calc
    _ ≤ (d.primeFactors.biUnion S).card := card_le_card hUnion
    _ ≤ ∑ r ∈ d.primeFactors, (S r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ d.primeFactors, C * (U / Y) := sum_le_sum hCount
    _ = _ := by simp

theorem full_error_le_unit_add_nonunits (A : Finset α) (t : α → ℕ) (d a : ℕ) :
    |fullError A t d a| ≤ |unitError A t d a| +
      ((A.filter (fun x => ¬ (t x).Coprime d)).card : ℝ) / d.totient := by
  have hCard : (A.card : ℝ) = mass A (fun x => (t x).Coprime d) +
      ((A.filter (fun x => ¬ (t x).Coprime d)).card : ℝ) := by
    have hComplement : ((A.filter (fun x => ¬ (t x).Coprime d)).card : ℝ) =
        mass A (fun x => ¬ (t x).Coprime d) := by
      rw [mass_eq_card]
      congr 2
      ext x
      simp only [mem_filter]
    rw [hComplement, mass, mass, ← sum_add_distrib]
    calc
      (A.card : ℝ) = ∑ _x ∈ A, (1 : ℝ) := by simp
      _ = _ := sum_congr rfl (fun x _ => by by_cases h : (t x).Coprime d <;> simp [h])
  have he : fullError A t d a = unitError A t d a -
      ((A.filter (fun x => ¬ (t x).Coprime d)).card : ℝ) / d.totient := by
    unfold fullError unitError
    rw [hCard, add_div]
    ring
  rw [he]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity :
    0 ≤ ((A.filter (fun x => ¬ (t x).Coprime d)).card : ℝ) / d.totient)])

theorem full_interval_error_le (A : Finset α) (t : α → ℕ) {L U d a Y C : ℕ}
    (hLU : L ≤ U) (hd : 0 < d) (hY : 0 < Y)
    (hSmall : ∀ x ∈ interval A t L U, ∀ r : ℕ, r.Prime → r ∣ t x → Y ≤ r)
    (hMult : ∀ m : ℕ, (A.filter (fun x => t x = m)).card ≤ C) :
    |fullError (interval A t L U) t d a| ≤
      |unitError (through A t L) t d a| + |unitError (through A t U) t d a| +
      ((d.primeFactors.card * (C * (U / Y)) : ℕ) : ℝ) / d.totient := by
  have hRange (x : α) (hx : x ∈ interval A t L U) : 0 < t x ∧ t x ≤ U :=
    ⟨(Nat.zero_le L).trans_lt (mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2⟩
  have hMult' (m : ℕ) : ((interval A t L U).filter (fun x => t x = m)).card ≤ C :=
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hMult m)
  have hCount := nonunits_card_le (interval A t L U) t hd hY hRange hSmall hMult'
  exact (full_error_le_unit_add_nonunits (interval A t L U) t d a).trans
    (add_le_add (abs_unit_interval_le_endpoints A t hLU d a)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hCount) (Nat.cast_nonneg _)))

#print axioms shifted_interval_congruence
#print axioms nonunits_card_le
#print axioms full_interval_error_le

end
end Chen39SwitchedStock
