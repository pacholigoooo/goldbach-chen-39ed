import Mathlib

namespace Chen39SparseHighLifts

/-- In one progression modulo six, offsets in [-2,0] have different roots
    whenever the modulus exceeds the diameter plus two. -/
theorem high_root_injective {lo hi m q q' i j : ℤ}
    (hq : lo ≤ q ∧ q ≤ hi) (hq' : lo ≤ q' ∧ q' ≤ hi)
    (hmod : q % 6 = q' % 6) (hm : hi - lo + 2 < m)
    (hi' : -2 ≤ i ∧ i ≤ 0) (hj : -2 ≤ j ∧ j ≤ 0)
    (hd : m ∣ (q + i) - (q' + j)) : q = q' ∧ i = j := by
  obtain ⟨k, hk⟩ := hd
  have hmpos : 0 < m := by omega
  have hkzero : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hprod : 0 ≤ m * (-k - 1) := mul_nonneg hmpos.le (by omega)
      nlinarith [hq.1, hq.2, hq'.1, hq'.2, hi'.1, hi'.2, hj.1, hj.2]
    · have hprod : 0 ≤ m * (k - 1) := mul_nonneg hmpos.le (by omega)
      nlinarith [hq.1, hq.2, hq'.1, hq'.2, hi'.1, hi'.2, hj.1, hj.2]
  rw [hkzero, mul_zero] at hk
  omega

def isHit (m n q : ℤ) : Prop :=
  ∃ i : ℤ, (i = 0 ∨ i = -2) ∧ m ∣ n - (q + i)

noncomputable def hits (s : Finset ℤ) (m n : ℤ) : Finset ℤ := by
  classical
  exact s.filter (isHit m n)

theorem one_high_loss (s : Finset ℤ) (lo hi m n : ℤ)
    (hs : ∀ q ∈ s, (lo ≤ q ∧ q ≤ hi) ∧ q % 6 = 5)
    (hm : hi - lo + 2 < m) : (hits s m n).card ≤ 1 := by
  classical
  apply Finset.card_le_one_iff.mpr
  intro q q' hq hq'
  obtain ⟨hqS, i, hi', a, ha⟩ := Finset.mem_filter.mp hq
  obtain ⟨hq'S, j, hj, b, hb⟩ := Finset.mem_filter.mp hq'
  have hdiv : m ∣ (q + i) - (q' + j) := ⟨b - a, by linear_combination hb - ha⟩
  exact (high_root_injective (hs q hqS).1 (hs q' hq'S).1
    ((hs q hqS).2.trans (hs q' hq'S).2.symm) hm (by omega) (by omega) hdiv).1

/-- Distinct large prime factors cost at most one real right point each.
    The local target class may be chosen separately at each modulus. -/
theorem surviving_lifts (s moduli : Finset ℤ) (target : ℤ → ℤ) (lo hi : ℤ)
    (hs : ∀ q ∈ s, (lo ≤ q ∧ q ≤ hi) ∧ q % 6 = 5)
    (hm : ∀ m ∈ moduli, hi - lo + 2 < m) :
    s.card ≤ (s \ moduli.biUnion (fun m => hits s m (target m))).card + moduli.card := by
  classical
  let u := moduli.biUnion (fun m => hits s m (target m))
  have hU : u.card ≤ moduli.card := by
    simpa only [Nat.mul_one] using
      (Finset.card_biUnion_le_card_mul moduli (fun m => hits s m (target m)) 1
        (fun m mem => one_high_loss s lo hi m (target m) hs (hm m mem)))
  have hIncl : s ⊆ (s \ u) ∪ u := by
    intro q hq
    by_cases hu : q ∈ u
    · exact Finset.mem_union_right _ hu
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, hu⟩)
  exact (Finset.card_le_card hIncl).trans
    ((Finset.card_union_le (s \ u) u).trans (Nat.add_le_add_left hU _))

#print axioms high_root_injective
#print axioms one_high_loss
#print axioms surviving_lifts

end Chen39SparseHighLifts

