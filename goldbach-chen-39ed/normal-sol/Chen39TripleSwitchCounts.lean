import Chen39TripleSwitch
import Mathlib.Data.List.Permutation

/-! Multiplicities and Chen's finite debit on the fixed-five row. -/

namespace Chen39TripleSwitch

open Finset
open scoped Classical

private theorem product_of_factors (x : FactorTriple) : (factors x).prod = product x := by
  simp [factors, product, Nat.mul_assoc]

private theorem factors_permute {x a : FactorTriple} (hx : PrimeTriple x) (ha : PrimeTriple a)
    (he : product a = product x) : List.Perm (factors a) (factors x) := by
  have h := factors_perm ha
  rw [he] at h
  exact h.trans (factors_perm hx).symm

/-- In the one-small branch the small prime is fixed, and the two high slots can be exchanged. -/
theorem one_small_order_iff {Y : ℕ} {x a : FactorTriple} (hx : OrderedThree x)
    (ha : PrimeTriple a) (hxs : Y ≤ x.s)
    (har : a.r < Y) :
    product a = product x ↔
      a.r = x.r ∧ [a.s, a.v] ∈ ([x.s, x.v] : List ℕ).permutations.toFinset := by
  constructor
  · intro he
    have h := factors_permute hx.1 ha he
    have hmem := h.mem_iff.mp (show a.r ∈ factors a by simp [factors])
    have hv : Y ≤ x.v := hxs.trans hx.2.2
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hr : a.r = x.r := by omega
    rw [factors, factors, hr] at h
    exact ⟨hr, List.mem_toFinset.mpr (List.mem_permutations.mpr h.cons_inv)⟩
  · rintro ⟨hr, hm⟩
    have h := (List.mem_permutations.mp (List.mem_toFinset.mp hm)).cons x.r
    have he := h.prod_eq
    simpa [product, hr, Nat.mul_assoc] using he

/-- All admissible prime orderings of a given three-prime product, before boundary filtering. -/
theorem three_prime_order_iff {x a : FactorTriple} (hx : PrimeTriple x) (ha : PrimeTriple a) :
    product a = product x ↔ factors a ∈ (factors x).permutations.toFinset := by
  constructor
  · exact fun he => List.mem_toFinset.mpr (List.mem_permutations.mpr (factors_permute hx ha he))
  · intro hm
    have he := (List.mem_permutations.mp (List.mem_toFinset.mp hm)).prod_eq
    simpa only [product_of_factors] using he

theorem one_small_order_weight {x : FactorTriple} (hx : OrderedThree x)
    (hSf : Squarefree (product x)) (f : ℕ → ℝ) :
    (∑ xs ∈ ([x.s, x.v] : List ℕ).permutations.toFinset,
      f ((x.r * xs.prod + 2) / 5)) = 2 * f (firstSwitch x) := by
  have hNe := (squarefree_order_strict hx hSf).2.ne
  have hNo : ([x.s, x.v] : List ℕ).Nodup := by simp [hNe]
  have hCard : (([x.s, x.v] : List ℕ).permutations.toFinset).card = 2 := by
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ hNo), List.length_permutations]
    norm_num [Nat.factorial]
  calc
    _ = ∑ _xs ∈ ([x.s, x.v] : List ℕ).permutations.toFinset, f (firstSwitch x) := by
      apply sum_congr rfl
      intro xs hs
      have hp := (List.mem_permutations.mp (List.mem_toFinset.mp hs)).prod_eq
      rw [hp]
      simp [firstSwitch, product, Nat.mul_assoc]
    _ = _ := by rw [sum_const, hCard]; norm_num

theorem three_prime_order_weight {x : FactorTriple} (hx : OrderedThree x)
    (hSf : Squarefree (product x)) (f : ℕ → ℝ) :
    (∑ xs ∈ (factors x).permutations.toFinset, f ((xs.prod + 2) / 5)) =
      6 * f (firstSwitch x) := by
  have hNo : (factors x).Nodup := by
    obtain ⟨h₁, h₂⟩ := squarefree_order_strict hx hSf
    simp [factors, h₁.ne, h₂.ne, (h₁.trans h₂).ne]
  have hCard : (factors x).permutations.toFinset.card = 6 := by
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ hNo), List.length_permutations]
    norm_num [factors, Nat.factorial]
  calc
    _ = ∑ _xs ∈ (factors x).permutations.toFinset, f (firstSwitch x) := by
      apply sum_congr rfl
      intro xs hs
      have hp := (List.mem_permutations.mp (List.mem_toFinset.mp hs)).prod_eq
      rw [hp, product_of_factors, firstSwitch]
    _ = _ := by rw [sum_const, hCard]; norm_num

private theorem pair_orders {r s a b : ℕ} (hr : r.Prime) (hs : s.Prime)
    (ha : a.Prime) (he : a * b = r * s) :
    (a = r ∧ b = s) ∨ (a = s ∧ b = r) := by
  have hd : a ∣ r * s := he ▸ dvd_mul_right a b
  rcases ha.dvd_mul.mp hd with h | h
  · have hEq := (Nat.prime_dvd_prime_iff_eq ha hr).mp h
    subst a
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hr.pos he⟩
  · have hEq := (Nat.prime_dvd_prime_iff_eq ha hs).mp h
    subst a
    rw [mul_comm r s] at he
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hs.pos he⟩

/-- Coefficients of the two-prime convolution in the first switched term are at most one. -/
theorem one_low_one_high_coefficient {Y t : ℕ} (pairs : Finset (ℕ × ℕ))
    (h : ∀ rs ∈ pairs, rs.1.Prime ∧ rs.2.Prime ∧ rs.1 < Y ∧ Y ≤ rs.2 ∧ rs.1 * rs.2 = t) :
    pairs.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨r, s⟩ hrs ⟨a, b⟩ hab
  obtain ⟨hr, hs, hrY, hsY, hp⟩ := h (r, s) hrs
  obtain ⟨ha, _, haY, _, hq⟩ := h (a, b) hab
  rcases pair_orders hr hs ha (hq.trans hp.symm) with hOrd | hRev
  · exact Prod.ext hOrd.1.symm hOrd.2.symm
  · change a < Y at haY
    change Y ≤ s at hsY
    change a = s ∧ b = r at hRev
    omega

/-- Coefficients of the two-prime convolution in the second switched term are at most two. -/
theorem two_high_coefficient {t : ℕ} (pairs : Finset (ℕ × ℕ))
    (h : ∀ rs ∈ pairs, rs.1.Prime ∧ rs.2.Prime ∧ rs.1 * rs.2 = t) :
    pairs.card ≤ 2 := by
  by_cases hEmpty : pairs.Nonempty
  · obtain ⟨⟨r, s⟩, hrs⟩ := hEmpty
    obtain ⟨hr, hs, hp⟩ := h (r, s) hrs
    have hSub : pairs ⊆ {(r, s), (s, r)} := by
      rintro ⟨a, b⟩ hab
      obtain ⟨ha, _, hq⟩ := h (a, b) hab
      simp only [mem_insert, mem_singleton, Prod.mk.injEq]
      exact pair_orders hr hs ha (hq.trans hp.symm)
    refine (card_le_card hSub).trans ?_
    rcases card_pair_eq_one_or_two (a := (r, s)) (b := (s, r)) with h₁ | h₂ <;> omega
  · rw [not_nonempty_iff_eq_empty.mp hEmpty]
    simp

def smallCount (Y t : ℕ) : ℕ := (t.primeFactors.filter fun p => p < Y).card

theorem smallCount_three {Y : ℕ} {x : FactorTriple} (hx : OrderedThree x)
    (hSf : Squarefree (product x)) :
    (smallCount Y (product x) = 1 ↔ x.r < Y ∧ Y ≤ x.s) ∧
      (smallCount Y (product x) = 0 ↔ Y ≤ x.r) := by
  have hpf : (product x).primeFactors = {x.r, x.s, x.v} := by
    rw [← Nat.toFinset_factors, ← List.toFinset_eq_of_perm _ _ (factors_perm hx.1)]
    simp [factors]
  by_cases hr : x.r < Y
  · by_cases hs : x.s < Y
    · have hSub : ({x.r, x.s} : Finset ℕ) ⊆ (product x).primeFactors.filter (· < Y) := by
        intro p hp
        rw [hpf]
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact mem_filter.mpr ⟨by simp, hr⟩
        · exact mem_filter.mpr ⟨by simp, hs⟩
      have hCard := card_le_card hSub
      rw [card_pair (squarefree_order_strict hx hSf).1.ne] at hCard
      change 2 ≤ smallCount Y (product x) at hCard
      omega
    · have hv : ¬ x.v < Y := fun hv => hs (hx.2.2.trans_lt hv)
      have hEmpty : ({x.v} : Finset ℕ).filter (· < Y) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro p hp
        rw [mem_singleton.mp hp]
        exact hv
      have hOne : smallCount Y (product x) = 1 := by
        simp [smallCount, hpf, filter_insert, hr, hs, hEmpty]
      omega
  · have hs : ¬ x.s < Y := fun hs => hr (hx.2.1.trans_lt hs)
    have hv : ¬ x.v < Y := fun hv => hs (hx.2.2.trans_lt hv)
    have hEmpty : ({x.r, x.s, x.v} : Finset ℕ).filter (· < Y) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    have hZero : smallCount Y (product x) = 0 := by
      simp [smallCount, hpf, hEmpty]
    omega

/-- A mark depending on the true value of t survives the ordered reindexing. -/
theorem switched_mark_weight_exact {X n Y k : ℕ} {κ a : ℝ} (hX : 480 ≤ X)
    (keep : ℕ → Prop) (f : ℕ → ℝ) :
    (∑ u ∈ (threePart X n κ a keep).filter
      (fun u => smallCount Y (Chen39CofactorPrimeSieve.rightOf u + 6) = k), f u) =
    ∑ x ∈ (switchedTriples X n κ a keep).filter (fun x => smallCount Y (product x) = k),
      f (firstSwitch x) := by
  rw [sum_filter, sum_filter, switched_weight_exact hX keep]
  apply sum_congr rfl
  intro x hx
  rw [switched_product_eq hX hx]

noncomputable def chenDebit (Y t : ℕ) : ℝ :=
  1 - (smallCount Y t : ℝ) / 2 -
    (if t.primeFactorsList.length = 3 ∧ smallCount Y t = 1 then 1 / 2 else 0) -
    (if t.primeFactorsList.length = 3 ∧ smallCount Y t = 0 then 1 else 0)

private theorem at_least_two_small {Z Y t : ℕ} (hZ : 1 ≤ Z) (hZY : Z ≤ Y)
    (hT : t < Z * Y ^ 3) (hSf : Squarefree t)
    (hFactors : ∀ p ∈ t.primeFactors, Z ≤ p)
    (hLen : 4 ≤ t.primeFactorsList.length) : 2 ≤ smallCount Y t := by
  let S := t.primeFactors.filter fun p => p < Y
  let H := t.primeFactors.filter fun p => ¬ p < Y
  have hCard : t.primeFactors.card = t.primeFactorsList.length :=
    List.toFinset_card_of_nodup hSf.nodup_primeFactorsList
  have hPart : S.card + H.card = t.primeFactors.card := card_filter_add_card_filter_not _
  have hsProd : Z ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => hFactors p (mem_filter.mp hp).1
  have hhProd : Y ^ H.card ≤ ∏ p ∈ H, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun _ hp => Nat.le_of_not_gt (mem_filter.mp hp).2
  have hProd : Z ^ S.card * Y ^ H.card ≤ t := by
    refine (Nat.mul_le_mul hsProd hhProd).trans_eq ?_
    exact (prod_filter_mul_prod_filter_not _ _ _).trans (Nat.prod_primeFactors_of_squarefree hSf)
  by_contra! hSmall
  change S.card < 2 at hSmall
  have hyPos : 0 < Y := by omega
  have hCut : Z * Y ^ 3 ≤ Z ^ S.card * Y ^ H.card := by
    rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
    · rw [h0, pow_zero, one_mul]
      calc
        _ ≤ Y * Y ^ 3 := Nat.mul_le_mul_right (Y ^ 3) hZY
        _ = Y ^ 4 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hyPos (by omega)
    · rw [h1, pow_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hyPos (by omega))
  exact (not_le_of_gt hT) (hCut.trans hProd)

/-- With the physical size cutoff, the Chen score is bounded by the true squarefree P2 indicator. -/
theorem chenDebit_le_p2 {Z Y t : ℕ} (hZ : 1 ≤ Z) (hZY : Z ≤ Y) (hT : t < Z * Y ^ 3)
    (hSf : Squarefree t) (hFactors : ∀ p ∈ t.primeFactors, Z ≤ p) :
    chenDebit Y t ≤ if t.primeFactorsList.length ≤ 2 then 1 else 0 := by
  unfold chenDebit
  have hNonneg : 0 ≤ (smallCount Y t : ℝ) := Nat.cast_nonneg _
  by_cases h₂ : t.primeFactorsList.length ≤ 2
  · have h₃ : t.primeFactorsList.length ≠ 3 := by omega
    simp [h₂, h₃]
    linarith
  · by_cases h₃ : t.primeFactorsList.length = 3
    · rcases (show smallCount Y t = 0 ∨ smallCount Y t = 1 ∨ 2 ≤ smallCount Y t by omega) with
        hZero | hOne | hMany
      · norm_num [h₂, h₃, hZero]
      · norm_num [h₂, h₃, hOne]
      · have hManyR : 2 ≤ (smallCount Y t : ℝ) := by exact_mod_cast hMany
        simp [h₃, show smallCount Y t ≠ 1 by omega, show smallCount Y t ≠ 0 by omega]
        linarith
    · have hMany := at_least_two_small hZ hZY hT hSf hFactors (by omega)
      have hManyR : 2 ≤ (smallCount Y t : ℝ) := by exact_mod_cast hMany
      simp [h₂, h₃]
      linarith

#print axioms one_small_order_iff
#print axioms three_prime_order_iff
#print axioms one_small_order_weight
#print axioms three_prime_order_weight
#print axioms one_low_one_high_coefficient
#print axioms two_high_coefficient
#print axioms smallCount_three
#print axioms switched_mark_weight_exact
#print axioms chenDebit_le_p2

end Chen39TripleSwitch
