import QuantRowsToJoint39FourMoment

/-!
# The near-balanced triple debit for the two right shifts in Goldbach 39ed

The two least factors of a squarefree number with at least three prime factors
give one progression label. Its size is at most the cube root of the square of
the endpoint bound, so the six-form rounding cost can be summed over the labels.
-/

namespace ChenBalancedTripleDebit

open Finset ChenSquareSample.RoughModel QuantRowsToJoint39FourMoment
open scoped Classical

/-- The two least distinct prime factors and the two size constraints used by the sieve. -/
theorem first_two_factors {t L : ℕ} (ht : 0 < t) (hSquarefree : Squarefree t)
    (hThree : 3 ≤ t.primeFactorsList.length) (hMin : L ≤ t.minFac) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ L ≤ a ∧ a < b ∧ a * b ∣ t ∧
      (a * b) ^ 3 ≤ t ^ 2 ∧ L ^ 2 * b ≤ t := by
  obtain ⟨a, b, c, tail, hList⟩ : ∃ (a b c : ℕ) (tail : List ℕ),
      t.primeFactorsList = a :: b :: c :: tail := by
    rcases hList : t.primeFactorsList with (_ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩)
    · simp only [hList, List.length_nil] at hThree
      omega
    · simp only [hList, List.length_cons, List.length_nil] at hThree
      omega
    · simp only [hList, List.length_cons, List.length_nil] at hThree
      omega
    · exact ⟨a, b, c, tail, rfl⟩
  have haMem : a ∈ t.primeFactorsList := by rw [hList]; simp
  have hbMem : b ∈ t.primeFactorsList := by rw [hList]; simp
  have ha := Nat.prime_of_mem_primeFactorsList haMem
  have hb := Nat.prime_of_mem_primeFactorsList hbMem
  have hSorted := Nat.isChain_primeFactorsList t
  rw [hList] at hSorted
  obtain ⟨hab, hSorted'⟩ := List.isChain_cons_cons.mp hSorted
  have hbc := (List.isChain_cons_cons.mp hSorted').1
  have hNodup := (Nat.squarefree_iff_nodup_primeFactorsList ht.ne').mp hSquarefree
  rw [hList] at hNodup
  have hlt : a < b := lt_of_le_of_ne hab (fun he => (List.nodup_cons.mp hNodup).1 (by simp [he]))
  have hLa : L ≤ a := hMin.trans (Nat.minFac_le_of_dvd ha.two_le (Nat.dvd_of_mem_primeFactorsList haMem))
  have hLc := hLa.trans (hab.trans hbc)
  have hProdDvd : a * b * c ∣ t := by
    refine ⟨tail.prod, ?_⟩
    simpa only [hList, List.prod_cons, mul_assoc] using (Nat.prod_primeFactorsList ht.ne').symm
  have hProdLe := Nat.le_of_dvd ht hProdDvd
  refine ⟨a, b, ha, hb, hLa, hlt, (dvd_mul_right (a * b) c).trans hProdDvd, ?_, ?_⟩
  · calc
      (a * b) ^ 3 = (a * b) ^ 2 * (a * b) := by ring
      _ ≤ (a * b) ^ 2 * (c * c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (hab.trans hbc) hbc)
      _ = (a * b * c) ^ 2 := by ring
      _ ≤ t ^ 2 := Nat.pow_le_pow_left hProdLe 2
  calc
    L ^ 2 * b = (L * L) * b := by rw [pow_two]
    _ ≤ (a * c) * b := Nat.mul_le_mul_right b (Nat.mul_le_mul hLa hLc)
    _ = a * b * c := by ring
    _ ≤ t := hProdLe

/-- Prime factors usable as one of the first two labels. -/
def primeBand (L B : ℕ) : Finset ℕ := (Icc L (B / L ^ 2)).filter Nat.Prime

private def labelPairs (L B : ℕ) : Finset (ℕ × ℕ) :=
  (primeBand L B ×ˢ primeBand L B).filter fun ab => ab.1 < ab.2 ∧ (ab.1 * ab.2) ^ 3 ≤ B ^ 2

private theorem label_mul_injective (L B : ℕ) :
    Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2) (labelPairs L B) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hEq
  obtain ⟨habBand, hltAB, _⟩ := mem_filter.mp hab
  obtain ⟨hcdBand, hltCD, _⟩ := mem_filter.mp hcd
  have ha := (mem_filter.mp (mem_product.mp habBand).1).2
  have hc := (mem_filter.mp (mem_product.mp hcdBand).1).2
  have hd := (mem_filter.mp (mem_product.mp hcdBand).2).2
  change a * b = c * d at hEq
  have hdiv : a ∣ c * d := hEq ▸ dvd_mul_right a b
  rcases ha.dvd_mul.mp hdiv with h | h
  · have he : a = c := (Nat.prime_dvd_prime_iff_eq ha hc).mp h
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha.pos hEq)
  have he : a = d := (Nat.prime_dvd_prime_iff_eq ha hd).mp h
  subst d
  have hb : b = c := Nat.eq_of_mul_eq_mul_left ha.pos (hEq.trans (Nat.mul_comm c a))
  exact (not_lt_of_ge (show b ≤ a by omega) hltAB).elim

private theorem modEq_shift_of_dvd {d q s : ℕ} (hd : 0 < d) (h : d ∣ q + s) :
    q ≡ d - s % d [MOD d] := by
  let a := d - s % d
  have hA : (a + s) % d = 0 := calc
    _ = (a + s % d) % d := (Nat.mod_modEq s d).symm.add_left a
    _ = 0 := by dsimp only [a]; rw [Nat.sub_add_cancel (Nat.mod_lt _ hd).le, Nat.mod_self]
  have hEq : q + s ≡ a + s [MOD d] := (Nat.mod_eq_zero_of_dvd h).trans hA.symm
  exact Nat.ModEq.add_right_cancel' s hEq

/-- Every near-balanced triple is debited using the original six-root density.
The hypothesis `f q ∣ q+s` allows the five-stripped branch without a change of sieve. -/
theorem balanced_triple_card_le {n w L s : ℕ} (hs : 0 < s) (hwL : w < L)
    {S : Finset ℕ} (hS : S ⊆ sifted (rightRoots n) w 0 n) (f : ℕ → ℕ)
    (hDiv : ∀ q ∈ S, f q ∣ q + s) :
    (((S.filter fun q => 0 < f q ∧ Squarefree (f q) ∧ 3 ≤ (f q).primeFactorsList.length ∧
        L ≤ (f q).minFac).card : ℝ)) ≤
      4 * (n : ℝ) * density (rightRoots n) w * (∑ p ∈ primeBand L (n + s), 1 / (p : ℝ)) ^ 2 +
        (Nat.nthRoot 3 ((n + s) ^ 2) : ℝ) * (4 * density (rightRoots n) w + (w : ℝ) ^ 4128) := by
  let B := n + s
  let P := primeBand L B
  let Q := labelPairs L B
  let U : ℕ × ℕ → Finset ℕ := fun ab => S.filter fun q => ab.1 * ab.2 ∣ q + s
  let V := density (rightRoots n) w
  let E := (w : ℝ) ^ 4128
  have hLocal := rightRoots_local n
  have hV : 0 ≤ V := prod_nonneg fun p hp => by
    linarith only [(hLocal p (Nat.prime_of_mem_primesLE hp)).2]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hL : 0 < L := (Nat.zero_le _).trans_lt hwL
  have hCover : (S.filter fun q => 0 < f q ∧ Squarefree (f q) ∧ 3 ≤ (f q).primeFactorsList.length ∧
      L ≤ (f q).minFac) ⊆ Q.biUnion U := by
    intro q hq
    obtain ⟨hqS, ht, hSf, h3, hMin⟩ := mem_filter.mp hq
    have hqN := (mem_Icc.mp (mem_filter.mp (hS hqS)).1).2
    have htB : f q ≤ B := (Nat.le_of_dvd (by omega : 0 < q + s) (hDiv q hqS)).trans
      (Nat.add_le_add_right hqN s)
    obtain ⟨a, b, ha, hb, hLa, hab, hdvd, hPow, hSize⟩ := first_two_factors ht hSf h3 hMin
    have hLb := hLa.trans hab.le
    have hbB : b ≤ B / L ^ 2 := (Nat.le_div_iff_mul_le (pow_pos hL 2)).mpr
      (by simpa only [Nat.mul_comm b] using hSize.trans htB)
    have haP : a ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hLa, hab.le.trans hbB⟩, ha⟩
    have hbP : b ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hLb, hbB⟩, hb⟩
    refine mem_biUnion.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨haP, hbP⟩, hab,
      hPow.trans (Nat.pow_le_pow_left htB 2)⟩, ?_⟩
    exact mem_filter.mpr ⟨hqS, hdvd.trans (hDiv q hqS)⟩
  have hEach (ab : ℕ × ℕ) (hab : ab ∈ Q) :
      ((U ab).card : ℝ) ≤ 4 * ((n : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) + 1) * V + E := by
    obtain ⟨hP, _, _⟩ := mem_filter.mp hab
    obtain ⟨ha, hb⟩ := mem_product.mp hP
    have hC {r : ℕ} (hr : r ∈ P) : r.Coprime (primorial w) := by
      obtain ⟨hBand, hPrime⟩ := mem_filter.mp hr
      exact hPrime.coprime_iff_not_dvd.mpr (fun hd =>
        (not_le_of_gt (hwL.trans_le (mem_Icc.mp hBand).1)) (hPrime.dvd_primorial_iff.mp hd))
    let d := ab.1 * ab.2
    let a := d - s % d
    have hd : 0 < d := Nat.mul_pos (mem_filter.mp ha).2.pos (mem_filter.mp hb).2.pos
    have hD : d.Coprime (primorial w) := (hC ha).mul_left (hC hb)
    have hSub : U ab ⊆ (sifted (rightRoots n) w 0 n).filter (fun q => q ≡ a [MOD d]) := by
      intro q hq
      obtain ⟨hqS, hqD⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hS hqS, modEq_shift_of_dvd hd hqD⟩
    have hSieve := ChenSixUpper39.sifted_progression_coprime_six (rightRoots n) w n a d hD hLocal
    have hUpper : (((sifted (rightRoots n) w 0 n).filter (fun q => q ≡ a [MOD d])).card : ℝ) ≤
        4 * (((n / d : ℕ) : ℝ) + 1) * V + E := by
      simpa only [V, E, Nat.cast_pow, ← pow_mul, show 8 * (256 + 2) * 2 = 4128 by decide] using hSieve
    have hWidth : ((n / d : ℕ) : ℝ) + 1 ≤ (n : ℝ) / (d : ℝ) + 1 := add_le_add Nat.cast_div_le le_rfl
    refine (Nat.cast_le.mpr (card_le_card hSub)).trans (hUpper.trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWidth (by norm_num)) hV) le_rfl
  have hLabelCard : Q.card ≤ Nat.nthRoot 3 (B ^ 2) := by
    have hCard := card_le_card_of_injOn (s := Q) (t := Icc 1 (Nat.nthRoot 3 (B ^ 2)))
      (fun ab : ℕ × ℕ => ab.1 * ab.2) (fun ab hab => by
        obtain ⟨hP, _, hSize⟩ := mem_filter.mp hab
        obtain ⟨ha, hb⟩ := mem_product.mp hP
        exact mem_Icc.mpr ⟨Nat.mul_pos (mem_filter.mp ha).2.pos (mem_filter.mp hb).2.pos,
          (Nat.le_nthRoot_iff (by decide : (3 : ℕ) ≠ 0)).mpr hSize⟩)
      (label_mul_injective L B)
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at hCard
  have hReciprocal : (∑ ab ∈ Q, 1 / ((ab.1 * ab.2 : ℕ) : ℝ)) ≤ (∑ p ∈ P, 1 / (p : ℝ)) ^ 2 := by
    calc
      _ ≤ ∑ ab ∈ P ×ˢ P, 1 / ((ab.1 * ab.2 : ℕ) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by
        rw [pow_two, sum_mul_sum, sum_product]
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        simp only [Nat.cast_mul, one_div_mul_one_div]
  have hRewrite (ab : ℕ × ℕ) :
      4 * ((n : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) + 1) * V + E =
        (4 * (n : ℝ) * V) * (1 / ((ab.1 * ab.2 : ℕ) : ℝ)) + (4 * V + E) := by ring
  calc
    _ ≤ ∑ ab ∈ Q, ((U ab).card : ℝ) := by
      exact_mod_cast (card_le_card hCover).trans card_biUnion_le
    _ ≤ ∑ ab ∈ Q, (4 * ((n : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) + 1) * V + E) := sum_le_sum hEach
    _ = (4 * (n : ℝ) * V) * (∑ ab ∈ Q, 1 / ((ab.1 * ab.2 : ℕ) : ℝ)) + (Q.card : ℝ) * (4 * V + E) := by
      simp_rw [hRewrite]
      rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hReciprocal (by positivity))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hLabelCard) (by positivity))

#print axioms first_two_factors
#print axioms balanced_triple_card_le

end ChenBalancedTripleDebit
