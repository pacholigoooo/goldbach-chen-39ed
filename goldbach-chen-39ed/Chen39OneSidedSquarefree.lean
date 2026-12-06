import QuantRowsToJoint39Squarefree

/-! Squarefree cleanup when only the left anchor is known to be prime. -/

namespace Chen39OneSidedSquarefree

open Finset ChenSquareSample ChenSquareSample.BrunCut ChenNearRightProductSquarefree
open scoped Classical
noncomputable section

open private ChenNearRightProductSquarefree.leftSquareBad ChenNearRightProductSquarefree.shift_coprime
  ChenNearRightProductSquarefree.squarefree_of_join from ChenNearRightProductSquarefree

def rightProduct (q : ℕ) := (q * (q+2)) * ((q+6) * (q+8))

theorem squarefree_off_bad {X n q : ℕ} {κ : ℝ}
    (hn : 0 < n) (hq : q ≤ n) (hcut : 2 ≤ (X:ℝ)^κ) (hp : (n-q).Prime)
    (hc : Clean ⌊(X:ℝ)^κ⌋₊ (n-q)) (hc₂ : Clean ⌊(X:ℝ)^κ⌋₊ (n-q+2))
    (hr : Squarefree (rightProduct q)) (hb : q ∉ productBad X n κ) :
    Squarefree (fullProduct n q) := by
  let p := n-q
  let R := ⌊(X:ℝ)^κ⌋₊
  have htwo : 2 ≤ R := Nat.le_floor (by exact_mod_cast hcut)
  have hp₂ : Squarefree (p+2) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hprime hd
    by_cases h : r ≤ R
    · exact hc₂ r (Nat.mem_primesLE.mpr ⟨h,hprime⟩) ((dvd_mul_right r r).trans hd)
    · apply hb
      apply mem_union_right
      apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (by omega),mem_filter.mpr ⟨mem_range.mpr ?_,r,by omega,?_⟩⟩
      · omega
      · simpa [p,pow_two] using hd
  have hpair : p.Coprime (p+2) := by
    simpa only [Nat.add_zero] using ChenNearRightProductSquarefree.shift_coprime (a:=p) (i:=0) (j:=2) (M:=2)
      (by decide) (by decide) (fun r hr h => by
        simpa only [Nat.add_zero] using hc r (Nat.mem_primesLE.mpr ⟨h.trans htwo,hr⟩))
  have hcross (i j : ℕ) (hi : i=0 ∨ i=2) (hj : j=0 ∨ j=2 ∨ j=6 ∨ j=8) :
      (p+i).Coprime (q+j) := by
    by_contra hncp
    obtain ⟨r,hpr,hl,hq'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncp
    have hbig : (X:ℝ)^κ < (r:ℝ) := by
      by_contra! h
      have hm := Nat.mem_primesLE.mpr ⟨Nat.le_floor h,hpr⟩
      rcases hi with rfl|rfl
      · exact hc r hm (by simpa only [Nat.add_zero] using hl)
      · exact hc₂ r hm hl
    exact hb (mem_union_left _ (mem_crossCollisionBad hn hq hi hj hpr hbig hl hq'))
  have hcrossProduct (i : ℕ) (h : i=0 ∨ i=2) : (p+i).Coprime (rightProduct q) := by
    simpa only [Nat.add_zero,rightProduct] using
      ((hcross i 0 h (by simp)).mul_right (hcross i 2 h (by simp))).mul_right
      ((hcross i 6 h (by simp)).mul_right (hcross i 8 h (by simp)))
  have hj : (p*(p+2)).Coprime (rightProduct q) := by
    simpa only [Nat.add_zero] using
      ((hcrossProduct 0 (by simp)).symm.mul_right (hcrossProduct 2 (by simp)).symm).symm
  exact ChenNearRightProductSquarefree.squarefree_of_join
    (ChenNearRightProductSquarefree.squarefree_of_join hp.prime.squarefree hp₂ hpair) hr hj

/-- The loss bound is uniform in the target and independent of the right
primality or almost-primality labels being retained. -/
theorem loss {X n : ℕ} {κ : ℝ} (hX : 120 ≤ X) (hn : 0 < n) (hnX : n ≤ 2*X)
    (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hcut : 2 ≤ (X:ℝ)^κ) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q ≤ n ∧ (n-q).Prime ∧ Clean ⌊(X:ℝ)^κ⌋₊ (n-q) ∧
      Clean ⌊(X:ℝ)^κ⌋₊ (n-q+2) ∧ Squarefree (rightProduct q)) :
    ((S.filter (fun q => ¬ Squarefree (fullProduct n q))).card : ℝ) ≤
      (64/κ + 12)*(X:ℝ)^(1-κ) := by
  refine le_trans (Nat.cast_le.mpr (card_le_card (t := productBad X n κ) ?_))
    (product_bad_card_le hX hn hnX hκ hκ₁ hcut)
  intro q hq
  obtain ⟨hmem,hnot⟩ := mem_filter.mp hq
  obtain ⟨hq',hp,hc,hc₂,hr⟩ := hS q hmem
  by_contra hb
  exact hnot (squarefree_off_bad hn hq' hcut hp hc hc₂ hr hb)

#print axioms squarefree_off_bad
#print axioms loss

end
end Chen39OneSidedSquarefree
