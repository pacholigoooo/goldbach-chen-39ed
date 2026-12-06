import Conjectures.TwinPrimes.CofactorTwoLinearSieve

/-! Finite Selberg normalizers and remainder coefficients for the three-color sieve. -/

namespace Chen39PrimeQSelbergFinite

open Finset
open scoped BigOperators
noncomputable section

open Conjectures.TwinPrimes.CofactorTwoLinearSieve_aux.OAI.Problem337.SelbergOptimal

def euler {ι : Type*} (P : Finset ι) (g : ι → ℝ) : ℝ :=
  ∏ p ∈ P, (1 - g p)

def odds {ι : Type*} (g : ι → ℝ) (p : ι) : ℝ :=
  g p / (1 - g p)

/-- Mass of selecting exactly `A` from the finite set of Bernoulli trials `P`. -/
def atom {ι : Type*} [DecidableEq ι] (P : Finset ι) (g : ι → ℝ) (A : Finset ι) : ℝ :=
  (∏ p ∈ A, g p) * euler (P \ A) g

def probability {ι : Type*} [DecidableEq ι] (P : Finset ι) (g : ι → ℝ)
    (E : Finset ι → Prop) [DecidablePred E] : ℝ :=
  ∑ A ∈ P.powerset.filter E, atom P g A

theorem atom_nonneg {ι : Type*} [DecidableEq ι] {P A : Finset ι} {g : ι → ℝ}
    (hA : A ⊆ P) (h : ∀ p ∈ P, g p ∈ Set.Icc 0 1) :
    0 ≤ atom P g A := by
  exact mul_nonneg (prod_nonneg fun p hp => (h p (hA hp)).1)
    (prod_nonneg fun p hp => sub_nonneg.mpr (h p (mem_sdiff.mp hp).1).2)

theorem atom_eq_euler_mul {ι : Type*} [DecidableEq ι] {P A : Finset ι} {g : ι → ℝ}
    (hA : A ⊆ P) (hg : ∀ p ∈ P, g p < 1) :
    atom P g A = euler P g * ∏ p ∈ A, odds g p := by
  have hnz : euler A g ≠ 0 := ne_of_gt (prod_pos fun p hp => sub_pos.mpr (hg p (hA hp)))
  have hprod : euler (P \ A) g * euler A g = euler P g := prod_sdiff hA
  have hdiv : (∏ p ∈ A, odds g p) = (∏ p ∈ A, g p) / euler A g :=
    prod_div_distrib g (fun p => 1 - g p)
  rw [hdiv, ← hprod, atom]
  field_simp

theorem probability_eq_euler_mul {ι : Type*} [DecidableEq ι] (P : Finset ι)
    (g : ι → ℝ) (E : Finset ι → Prop) [DecidablePred E]
    (hg : ∀ p ∈ P, g p < 1) :
    probability P g E = euler P g * ∑ A ∈ P.powerset.filter E, ∏ p ∈ A, odds g p := by
  rw [probability, mul_sum]
  exact sum_congr rfl fun A hA => atom_eq_euler_mul (mem_powerset.mp (mem_filter.mp hA).1) hg

theorem probability_univ {ι : Type*} [DecidableEq ι] (P : Finset ι) (g : ι → ℝ)
    (hg : ∀ p ∈ P, g p < 1) : probability P g (fun _ => True) = 1 := by
  rw [probability_eq_euler_mul P g _ hg, filter_true, ← prod_one_add, euler,
    ← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  unfold odds
  field_simp [ne_of_gt (sub_pos.mpr (hg p hp))]
  ring

theorem probability_mono {ι : Type*} [DecidableEq ι] (P : Finset ι) (g : ι → ℝ)
    {E F : Finset ι → Prop} [DecidablePred E] [DecidablePred F]
    (hg : ∀ p ∈ P, g p ∈ Set.Icc 0 1)
    (hEF : ∀ A ⊆ P, E A → F A) :
    probability P g E ≤ probability P g F := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro A hA
    obtain ⟨hAp, hE⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨hAp, hEF A (mem_powerset.mp hAp) hE⟩
  · intro A hA _
    exact atom_nonneg (mem_powerset.mp (mem_filter.mp hA).1) hg

/-- Forcing a selected subset (B) has the product of the individual
probabilities. The other coordinates remain unrestricted. -/
theorem probability_superset {ι : Type*} [DecidableEq ι] (P B : Finset ι)
    (g : ι → ℝ) (hB : B ⊆ P) (hg : ∀ p ∈ P, g p < 1) :
    probability P g (fun A => B ⊆ A) = ∏ p ∈ B, g p := by
  have hrest : probability (P \ B) g (fun _ => True) = 1 :=
    probability_univ (P \ B) g (fun p hp => hg p (mem_sdiff.mp hp).1)
  rw [probability, ← mul_one (∏ p ∈ B, g p), ← hrest, probability, filter_true, mul_sum]
  refine sum_nbij' (fun A => A \ B) (fun C => C ∪ B) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hA).1)
      subset_rfl)
  · intro C hC
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset ((mem_powerset.mp hC).trans sdiff_subset) hB), subset_union_right⟩
  · intro A hA
    exact sdiff_union_of_subset (mem_filter.mp hA).2
  · intro C hC
    have hdisj : Disjoint C B := Finset.disjoint_left.mpr (fun p hpC hpB =>
      (mem_sdiff.mp (mem_powerset.mp hC hpC)).2 hpB)
    rw [union_sdiff_right, Finset.sdiff_eq_self_iff_disjoint.mpr hdisj]
  · intro A hA
    have hBA := (mem_filter.mp hA).2
    have hset : (P \ B) \ (A \ B) = P \ A := by
      ext p
      simp only [mem_sdiff]
      constructor
      · rintro ⟨⟨hp, hpB⟩, hn⟩
        exact ⟨hp, fun hpA => hn ⟨hpA, hpB⟩⟩
      · rintro ⟨hp, hn⟩
        exact ⟨⟨hp, fun hpB => hn (hBA hpB)⟩, fun h => hn h.1⟩
    unfold atom
    rw [hset, ← prod_sdiff (f := g) hBA]
    ring

private theorem divisors_to_powerset {β : Type*} [AddCommMonoid β]
    (n : ℕ) (hn : Squarefree n) (f : ℕ → β) :
    (∑ d ∈ n.divisors, f d) = ∑ A ∈ n.primeFactors.powerset, f (∏ p ∈ A, p) := by
  refine sum_nbij' Nat.primeFactors (fun A => ∏ p ∈ A, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn.ne_zero)
  · intro A hA
    refine Nat.mem_divisors.mpr ⟨?_, hn.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hn, ← prod_sdiff (mem_powerset.mp hA)]
    exact dvd_mul_left _ _
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
  · intro A hA
    exact Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hA hp)
  · intro d hd
    rw [Nat.prod_primeFactors_of_squarefree (hn.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]

theorem sieve_prime_lt_one (s : BoundingSieve) :
    ∀ p ∈ s.prodPrimes.primeFactors, s.nu p < 1 := by
  intro p hp
  exact s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)

/-- The actual optimal sieve normalizer equals the odds sum over squarefree subsets. -/
theorem normalizer_eq_odds_sum (s : BoundingSieve) (R : ℕ) :
    normalizer s R =
      ∑ A ∈ s.prodPrimes.primeFactors.powerset.filter (fun A => (∏ p ∈ A, p) ≤ R),
        ∏ p ∈ A, odds (fun p => s.nu p) p := by
  rw [normalizer, divisors_to_powerset _ s.prodPrimes_squarefree, sum_filter]
  apply sum_congr rfl
  intro A hA
  have hA' := mem_powerset.mp hA
  have hp : (∏ p ∈ A, p).primeFactors = A :=
    Nat.primeFactors_prod fun _ hi => Nat.prime_of_mem_primeFactors (hA' hi)
  have hd : (∏ p ∈ A, p) ∣ s.prodPrimes := by
    rw [← Nat.prod_primeFactors_of_squarefree s.prodPrimes_squarefree, ← prod_sdiff hA']
    exact dvd_mul_left _ _
  by_cases hR : (∏ p ∈ A, p) ≤ R
  · rw [ite_eq_left hR, ite_eq_left hR, BoundingSieve.selbergTerms_apply,
      ← BoundingSieve.prod_primeFactors_nu hd, hp, ← prod_mul_distrib]
    simp only [odds, div_eq_mul_inv]
  · simp only [ite_eq_right hR]

/-- Exact identity for the real finite Selberg sieve, at any radius including `R=0`. -/
theorem euler_mul_normalizer_eq_probability (s : BoundingSieve) (R : ℕ) :
    euler s.prodPrimes.primeFactors (fun p => s.nu p) * normalizer s R =
      probability s.prodPrimes.primeFactors (fun p => s.nu p)
        (fun A => (∏ p ∈ A, p) ≤ R) := by
  rw [normalizer_eq_odds_sum, probability_eq_euler_mul _ _ _ (sieve_prime_lt_one s)]

/-- A lower bound for the truncated probability gives an upper bound with the
actual Selberg coefficients and their actual remainder. -/
theorem siftedSum_le_of_probability (s : BoundingSieve) {R : ℕ} (hR : 1 ≤ R)
    (hX : 0 ≤ s.totalMass)
    {c : ℝ} (hc : 0 < c)
    (hlower : c ≤ probability s.prodPrimes.primeFactors (fun p => s.nu p)
      (fun A => (∏ p ∈ A, p) ≤ R)) :
    s.siftedSum ≤ s.totalMass * euler s.prodPrimes.primeFactors (fun p => s.nu p) / c +
      s.errSum (BoundingSieve.lambdaSquared (optimalWeight s R)) := by
  have hG := normalizer_pos s hR
  rw [← euler_mul_normalizer_eq_probability] at hlower
  refine (siftedSum_le s hR).trans (add_le_add ?_ le_rfl)
  apply (div_le_div_iff₀ hG hc).2
  calc
    s.totalMass * c ≤ s.totalMass *
        (euler s.prodPrimes.primeFactors (fun p => s.nu p) * normalizer s R) :=
      mul_le_mul_of_nonneg_left hlower hX
    _ = _ := by ring

open scoped ArithmeticFunction.omega in
/-- A restricted pair of Selberg divisors has at most `3^ω(m)` representations
at its fixed least common multiple `m`. Both weights are cut at `R`. -/
theorem lcm_pair_cut_card_le (m R : ℕ) (hm : Squarefree m) :
    ((m.divisors ×ˢ m.divisors).filter
      (fun p => p.1 ≤ R ∧ p.2 ≤ R ∧ p.1.lcm p.2 = m)).card ≤ 3 ^ ArithmeticFunction.cardDistinctFactors m := by
  rw [← Nat.card_pair_lcm_eq hm]
  exact card_le_card fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2.2⟩

private theorem distinctFactors_eq_card (m : ℕ) :
    ArithmeticFunction.cardDistinctFactors m = m.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList,
    ← List.card_toFinset, Nat.toFinset_factors]

/-- With a coprime label support deleted before forming the ordinary Selberg
pair, there are only four choices per prime in the final squarefree modulus.
Each cut term on the left may also be restricted by any further label rule. -/
theorem labeled_lcm_pair_cut_le (m R : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, (((m/d).divisors ×ˢ (m/d).divisors).filter
      (fun p => p.1 ≤ R ∧ p.2 ≤ R ∧ p.1.lcm p.2 = m/d)).card) ≤
      4 ^ ArithmeticFunction.cardDistinctFactors m := by
  calc
    _ ≤ ∑ d ∈ m.divisors, 3 ^ ArithmeticFunction.cardDistinctFactors (m/d) :=
      sum_le_sum fun d hd =>
        lcm_pair_cut_card_le (m/d) R
          (hm.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))
    _ = ∑ d ∈ m.divisors, 3 ^ ArithmeticFunction.cardDistinctFactors d :=
      Nat.sum_div_divisors m (fun d => 3 ^ ArithmeticFunction.cardDistinctFactors d)
    _ = _ := by
      rw [divisors_to_powerset _ hm]
      simp only [distinctFactors_eq_card]
      rw [← Finset.prod_const (s := m.primeFactors) (b := 4)]
      rw [show (4 : ℕ) = 1 + 3 by decide, prod_one_add]
      apply sum_congr rfl
      intro A hA
      rw [Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hA hp)),
        prod_const]

theorem optimalWeight_abs_le_one (s : BoundingSieve) {R d : ℕ}
    (hR : 1 ≤ R) (hd : d ∣ s.prodPrimes) : |optimalWeight s R d| ≤ 1 := by
  rw [optimalWeight_formula s R d hd]
  convert abs_normalized_complement_le_one s hR hd using 1
  unfold complementNormalizer
  congr 1
  ring

private theorem lambdaSquared_eq_pair_sum (w : ℕ → ℝ) (m : ℕ) :
    BoundingSieve.lambdaSquared w m =
      ∑ p ∈ (m.divisors ×ˢ m.divisors).filter (fun p => p.1.lcm p.2 = m),
        w p.1 * w p.2 := by
  rw [BoundingSieve.lambdaSquared, sum_filter, sum_product]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [@eq_comm ℕ m (a.lcm b)]

/-- The true coefficients cost at most `3^ω(m)` in a weighted BV sum. -/
theorem lambdaSquared_abs_le (s : BoundingSieve) {R m : ℕ}
    (hR : 1 ≤ R) (hm : m ∣ s.prodPrimes) :
    |BoundingSieve.lambdaSquared (optimalWeight s R) m| ≤
      (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors m := by
  rw [lambdaSquared_eq_pair_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ (m.divisors ×ˢ m.divisors).filter (fun p => p.1.lcm p.2 = m),
        (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hp).1
      rw [abs_mul]
      simpa using mul_le_mul (optimalWeight_abs_le_one s hR ((Nat.dvd_of_mem_divisors ha).trans hm))
        (optimalWeight_abs_le_one s hR ((Nat.dvd_of_mem_divisors hb).trans hm))
        (abs_nonneg _) zero_le_one
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_one,
        Nat.card_pair_lcm_eq (s.squarefree_of_dvd_prodPrimes hm)]
      norm_num

theorem lambdaSquared_eq_zero_of_level_lt (s : BoundingSieve) {R m : ℕ} (hm : R ^ 2 < m) :
    BoundingSieve.lambdaSquared (optimalWeight s R) m = 0 := by
  rw [lambdaSquared_eq_pair_sum]
  apply sum_eq_zero
  intro p hp
  have hl := (mem_filter.mp hp).2
  have h : R < p.1 ∨ R < p.2 := by
    by_contra! hn
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hp).1
    have hlcm := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_mem_divisors ha)
      (Nat.pos_of_mem_divisors hb)) (Nat.lcm_dvd_mul p.1 p.2)
    have hh := hlcm.trans (Nat.mul_le_mul hn.1 hn.2)
    rw [hl, ← pow_two] at hh
    exact (not_le_of_gt hm) hh
  rcases h with h | h
  · rw [optimalWeight_eq_zero_of_lt s h, zero_mul]
  · rw [optimalWeight_eq_zero_of_lt s h, mul_zero]

/-- The remainder only uses moduli at most `R²`, with the exact pair multiplicity bound. -/
theorem errSum_le_weighted (s : BoundingSieve) {R : ℕ} (hR : 1 ≤ R) :
    s.errSum (BoundingSieve.lambdaSquared (optimalWeight s R)) ≤
      ∑ m ∈ s.prodPrimes.divisors.filter (fun m => m ≤ R^2),
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors m * |s.rem m| := by
  rw [BoundingSieve.errSum, sum_filter]
  apply sum_le_sum
  intro m hm
  by_cases h : m ≤ R^2
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_right (lambdaSquared_abs_le s hR (Nat.dvd_of_mem_divisors hm))
      (abs_nonneg _)
  · rw [ite_eq_right h, lambdaSquared_eq_zero_of_level_lt s (lt_of_not_ge h), abs_zero, zero_mul]

private theorem three_local_compare {x : ℝ} (hx : x ∈ Set.Icc 0 (1/10)) :
    1 - 5*x^2 ≤ (1-3*x)/(1-x)^3 ∧ (1-3*x)/(1-x)^3 ∈ Set.Icc 0 1 := by
  have hpos : 0 < (1-x)^3 := pow_pos (by linarith [hx.2]) _
  have hc : (9/10 : ℝ)^3 ≤ (1-x)^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [hx.2]) _
  refine ⟨(le_div_iff₀ hpos).2 ?_, div_nonneg (by linarith [hx.2]) hpos.le,
    (div_le_iff₀ hpos).2 ?_⟩
  · have hm : 0 ≤ x^2 * (5*(1-x)^3-3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith only [hm, pow_nonneg hx.1 3]
  · nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 3-x by linarith [hx.2])]

private theorem prod_lower_of_local_loss {ι : Type*} [DecidableEq ι]
    (P : Finset ι) (f : ι → ℝ) (hf : ∀ p ∈ P, f p ∈ Set.Icc 0 1) :
    1 - ∑ p ∈ P, (1 - f p) ≤ ∏ p ∈ P, f p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp hrec =>
    have hP : ∀ q ∈ P, f q ∈ Set.Icc 0 1 := fun q hq => hf q (mem_insert_of_mem hq)
    have hle : (∏ q ∈ P, f q) ≤ (1 : ℝ) := prod_le_one₀ (fun q hq => (hP q hq).1)
      (fun q hq => (hP q hq).2)
    have h₀ := mul_nonneg (sub_nonneg.mpr (hf p (mem_insert_self _ _)).2)
      (sub_nonneg.mpr hle)
    rw [sum_insert hp, prod_insert hp]
    nlinarith only [h₀, hrec hP]

/-- Euler comparison for one color on `P` and two additional colors on
`C`. Only primes in the common three-color range contribute a discrepancy. -/
theorem three_color_euler_compare {ι : Type*} [DecidableEq ι] (P C : Finset ι)
    (g : ι → ℝ) (hC : C ⊆ P) (hP : ∀ p ∈ P, g p < 1)
    (hg : ∀ p ∈ C, g p ∈ Set.Icc 0 (1/10)) :
    (1-5*∑ p ∈ C, (g p)^2) * (euler P g * (euler C g)^2)
      ≤ euler P (fun p => if p ∈ C then 3*g p else g p) ∧
    euler P (fun p => if p ∈ C then 3*g p else g p) ≤ euler P g * (euler C g)^2 := by
  let f : ι → ℝ := fun p => (1-3*g p)/(1-g p)^3
  have hF : ∀ p ∈ C, f p ∈ Set.Icc 0 1 :=
    fun p hp => (three_local_compare (hg p hp)).2
  have hLo : 1-5*∑ p ∈ C, (g p)^2 ≤ ∏ p ∈ C, f p := by
    refine le_trans ?_ (prod_lower_of_local_loss C f hF)
    rw [mul_sum]
    apply sub_le_sub_left
    apply sum_le_sum
    intro p hp
    linarith only [(three_local_compare (hg p hp)).1]
  have hHi := prod_le_one₀ (fun p hp => (hF p hp).1) (fun p hp => (hF p hp).2)
  have hE : 0 ≤ euler P g * (euler C g)^2 :=
    mul_nonneg (prod_nonneg fun p hp => (sub_pos.mpr (hP p hp)).le) (sq_nonneg _)
  have hEq : euler P (fun p => if p ∈ C then 3*g p else g p) =
      (∏ p ∈ C, f p) * (euler P g * (euler C g)^2) := by
    unfold euler
    have hCC : (∏ p ∈ C, (1-3*g p)) = (∏ p ∈ C, f p) * (∏ p ∈ C, (1-g p))^3 := by
      rw [← prod_pow, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      dsimp [f]
      field_simp [ne_of_gt (sub_pos.mpr (hP p (hC hp)))]
    rw [← prod_sdiff hC (f := fun p => 1 - if p ∈ C then 3*g p else g p),
      ← prod_sdiff hC (f := fun p => 1-g p)]
    have h₁ : (∏ p ∈ P \ C, (1 - if p ∈ C then 3*g p else g p)) =
        ∏ p ∈ P \ C, (1-g p) := prod_congr rfl (fun p hp => by
          rw [ite_eq_right (mem_sdiff.mp hp).2])
    have h₂ : (∏ p ∈ C, (1 - if p ∈ C then 3*g p else g p)) = ∏ p ∈ C, (1-3*g p) :=
      prod_congr rfl (fun p hp => by rw [ite_eq_left hp])
    rw [h₁, h₂, hCC]
    ring
  rw [hEq]
  exact ⟨mul_le_mul_of_nonneg_right hLo hE, by
    simpa using mul_le_mul_of_nonneg_right hHi hE⟩

#print axioms euler_mul_normalizer_eq_probability
#print axioms siftedSum_le_of_probability
#print axioms errSum_le_weighted
#print axioms labeled_lcm_pair_cut_le
#print axioms probability_superset
#print axioms three_color_euler_compare

end
end Chen39PrimeQSelbergFinite
