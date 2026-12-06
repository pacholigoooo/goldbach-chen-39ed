import Chen39HyperbolaWeights
import ChenSquareTailLarge

/-! A square sieve with a polylogarithmic cutoff for a symmetric
von Mangoldt expansion of every Chen condition in the frozen window. -/

namespace Chen39SymmetricSquareSieve

open ArithmeticFunction Finset Sol39Chen
open scoped Classical
noncomputable section

def lambdaTwo (t : ℕ) : ℝ :=
  vonMangoldt t * Real.log t + ∑ a ∈ t.divisors, vonMangoldt a * vonMangoldt (t / a)

def chenWeight (t : ℕ) : ℝ := vonMangoldt t * lambdaTwo (t + 2)

def tripleWeight (n q : ℕ) : ℝ := chenWeight (n - q) * chenWeight q * chenWeight (q + 6)

def forms (n q : ℕ) : Fin 6 → ℕ := ![n - q, n - q + 2, q, q + 2, q + 6, q + 8]

def smallSquareFree (D t : ℕ) : Prop := ∀ d ∈ Icc 2 D, ¬d ^ 2 ∣ t

def sifted (n D : ℕ) : Finset ℕ :=
  (Ioo 0 n).filter fun q => ∀ i, smallSquareFree D (forms n q i)

def siftedMass (n D : ℕ) : ℝ := ∑ q ∈ sifted n D, tripleWeight n q

private theorem lambdaTwo_nonneg (t : ℕ) : 0 ≤ lambdaTwo t :=
  add_nonneg (mul_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg _))
    (sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

private theorem chenWeight_nonneg (t : ℕ) : 0 ≤ chenWeight t :=
  mul_nonneg vonMangoldt_nonneg (lambdaTwo_nonneg _)

private theorem tripleWeight_nonneg (n q : ℕ) : 0 ≤ tripleWeight n q :=
  mul_nonneg (mul_nonneg (chenWeight_nonneg _) (chenWeight_nonneg _)) (chenWeight_nonneg _)

private theorem lambda_prime_of_squarefree {t : ℕ} (ht : Squarefree t)
    (hw : 0 < vonMangoldt t) : t.Prime :=
  Nat.squarefree_and_prime_pow_iff_prime.mp ⟨ht, vonMangoldt_pos_iff.mp hw⟩

private theorem lambdaTwo_support {t : ℕ} (ht : Squarefree t) :
    0 < lambdaTwo t → t.primeFactorsList.length ≤ 2 := by
  contrapose!
  intro h
  have ht' : vonMangoldt t = 0 := le_antisymm (le_of_not_gt fun hw => by
    have hp := lambda_prime_of_squarefree ht hw
    simp [Nat.primeFactorsList_prime hp] at h) vonMangoldt_nonneg
  have hdiv (a : ℕ) (ha : a ∈ t.divisors) : vonMangoldt a * vonMangoldt (t / a) = 0 := by
    apply le_antisymm (le_of_not_gt ?_) (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
    intro hboth
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp ha
    have hab := Nat.mul_div_cancel' hdvd
    have haP := lambda_prime_of_squarefree (ht.squarefree_of_dvd hdvd)
      (pos_of_mul_pos_left hboth vonMangoldt_nonneg)
    have hbdiv : t / a ∣ t := ⟨a, hab.symm.trans (Nat.mul_comm a _)⟩
    have hbP := lambda_prime_of_squarefree (ht.squarefree_of_dvd hbdiv)
      (pos_of_mul_pos_right hboth vonMangoldt_nonneg)
    have htwo := (haP.mul_isAlmostPrime_two hbP).2
    rw [hab, cardFactors_apply] at htwo
    omega
  simp only [lambdaTwo, ht', zero_mul, sum_eq_zero hdiv, add_zero, le_refl]

private theorem chenWeight_support {t : ℕ} (ht : Squarefree t) (ht' : Squarefree (t + 2))
    (h : 0 < chenWeight t) : ChenPrime t :=
  ⟨lambda_prime_of_squarefree ht (pos_of_mul_pos_left h (lambdaTwo_nonneg _)),
    lambdaTwo_support ht' (pos_of_mul_pos_right h vonMangoldt_nonneg)⟩

private theorem log_mono_nat {k B : ℕ} (hk : k ≤ B) : Real.log k ≤ Real.log B := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simpa using Real.log_natCast_nonneg B
  · exact Real.log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr hk)

private theorem lambdaTwo_upper {t B : ℕ} (ht : t ≤ B) : lambdaTwo t ≤ 2 * Real.log B ^ 2 := by
  let L := Real.log B
  have htL : Real.log t ≤ L := log_mono_nat ht
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hfirst := mul_le_mul (vonMangoldt_le_log.trans htL) htL (Real.log_natCast_nonneg t) hL
  have hsum : ∑ a ∈ t.divisors, vonMangoldt a * vonMangoldt (t / a) ≤ L * L := calc
    _ ≤ ∑ a ∈ t.divisors, vonMangoldt a * L := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans
        (log_mono_nat ((Nat.div_le_self t a).trans ht))) vonMangoldt_nonneg
    _ = Real.log t * L := by rw [← sum_mul, vonMangoldt_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right htL hL
  change _ + _ ≤ 2 * L ^ 2
  linarith only [hsum, hfirst, sq L]

private theorem chenWeight_upper {t B : ℕ} (h : t + 2 ≤ B) : chenWeight t ≤ 2 * Real.log B ^ 3 := by
  have ht := vonMangoldt_le_log.trans (log_mono_nat (show t ≤ B by omega))
  exact (mul_le_mul ht (lambdaTwo_upper h) (lambdaTwo_nonneg _) (Real.log_natCast_nonneg _)).trans_eq
    (by ring)

private theorem tripleWeight_upper {n q : ℕ} (hq : q ∈ Ioo 0 n) :
    tripleWeight n q ≤ 8 * Real.log ((n + 8 : ℕ) : ℝ) ^ 9 := by
  let L := Real.log ((n + 8 : ℕ) : ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have := mem_Ioo.mp hq
  have ha := chenWeight_upper (show n - q + 2 ≤ n + 8 by omega)
  have hb := chenWeight_upper (show q + 2 ≤ n + 8 by omega)
  have hc := chenWeight_upper (show q + 6 + 2 ≤ n + 8 by omega)
  have hab := mul_le_mul ha hb (chenWeight_nonneg _) (show 0 ≤ 2 * L ^ 3 by positivity)
  exact (mul_le_mul hab hc (chenWeight_nonneg _) (by positivity)).trans_eq (by ring)

private theorem forms_range {n q : ℕ} (h : q ∈ Ioo 0 n) (i : Fin 6) :
    0 < forms n q i ∧ forms n q i ≤ n + 8 := by
  obtain ⟨hl, hr⟩ := mem_Ioo.mp h
  fin_cases i <;> simp [forms] <;> omega

private theorem forms_injective {n x y : ℕ} (hx : x ∈ Ioo 0 n) (hy : y ∈ Ioo 0 n)
    (i : Fin 6) (heq : forms n x i = forms n y i) : x = y := by
  obtain ⟨_, hxn⟩ := mem_Ioo.mp hx
  obtain ⟨_, hyn⟩ := mem_Ioo.mp hy
  fin_cases i <;> simp [forms] at heq <;> omega

private theorem repr_of_squarefree {n q : ℕ} (hq : q ∈ Ioo 0 n)
    (hs : ∀ i, Squarefree (forms n q i)) (hw : 0 < tripleWeight n q) : HasRepresentation n := by
  have h12 := pos_of_mul_pos_left hw (chenWeight_nonneg (q + 6))
  have hp := chenWeight_support (hs 0) (hs 1)
    (pos_of_mul_pos_left h12 (chenWeight_nonneg q))
  have hq' := chenWeight_support (hs 2) (hs 3)
    (pos_of_mul_pos_right h12 (chenWeight_nonneg (n - q)))
  have hq6 := chenWeight_support (hs 4) (hs 5)
    (pos_of_mul_pos_right hw (mul_nonneg (chenWeight_nonneg (n - q)) (chenWeight_nonneg q)))
  have hqn := (mem_Ioo.mp hq).2
  exact ⟨n - q, mem_range.mpr (by omega), hp, by
    rw [show n - (n - q) = q by omega]
    exact ⟨by simpa [forms] using hq', by simpa [forms] using hq6⟩⟩

private def large (n D : ℕ) (i : Fin 6) : Finset ℕ :=
  (Ioo 0 n).filter fun q => ∃ r : ℕ, D < r ∧ r ^ 2 ∣ forms n q i

private theorem large_card (n D : ℕ) (hD : 0 < D) (i : Fin 6) :
    ((large n D i).card : ℝ) ≤ ((n + 9 : ℕ) : ℝ) / (D : ℝ) := by
  have hInj : (large n D i).card ≤ (ChenSquareTailLarge.largeSquareTail (n + 8) 1 D).card := by
    apply card_le_card_of_injOn (fun q : ℕ => forms n q i - 1)
    · intro q hq
      obtain ⟨hq0, r, hr, hdiv⟩ := mem_filter.mp hq
      obtain ⟨hpos, hup⟩ := forms_range hq0 i
      exact mem_filter.mpr ⟨mem_range.mpr (by change forms n q i - 1 < n + 8 + 1; omega), r, hr, by
        simpa only [show forms n q i - 1 + 1 = forms n q i by omega] using hdiv⟩
    · intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).1
      have hy' := (mem_filter.mp hy).1
      have hxp := (forms_range hx' i).1
      have hyp := (forms_range hy' i).1
      exact forms_injective hx' hy' i (by change forms n x i - 1 = forms n y i - 1 at hxy; omega)
  exact (Nat.cast_le.mpr hInj).trans (ChenSquareTailLarge.large_square_tail_card_le (by decide) hD)

/-- The error bound is uniform in the choice of the square cutoff and in the target. -/
theorem sifted_mass_on_failure {n D : ℕ} (hD : 0 < D) (hfail : ¬HasRepresentation n) :
    siftedMass n D ≤ 48 * ((n + 9 : ℕ) : ℝ) / (D : ℝ) * Real.log ((n + 8 : ℕ) : ℝ) ^ 9 := by
  let S := (sifted n D).filter fun q => 0 < tripleWeight n q
  have hS : S ⊆ univ.biUnion (large n D) := by
    intro q hq
    obtain ⟨hsel, hpos⟩ := mem_filter.mp hq
    obtain ⟨hwindow, hcut⟩ := mem_filter.mp hsel
    have hnot : ¬ ∀ i, Squarefree (forms n q i) :=
      fun h => hfail (repr_of_squarefree hwindow h hpos)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    rw [Nat.squarefree_iff_prime_squarefree] at hi
    push Not at hi
    obtain ⟨r, hrp, hr⟩ := hi
    have hr2 : r ^ 2 ∣ forms n q i := by simpa only [pow_two] using hr
    have hgt : D < r := lt_of_not_ge fun hle =>
      hcut i r (mem_Icc.mpr ⟨hrp.two_le, hle⟩) hr2
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hwindow, r, hgt, hr2⟩⟩
  have hcard : (S.card : ℝ) ≤ 6 * (((n + 9 : ℕ) : ℝ) / (D : ℝ)) := calc
    _ ≤ ∑ i : Fin 6, ((large n D i).card : ℝ) := by
      exact_mod_cast (card_le_card hS).trans card_biUnion_le
    _ ≤ ∑ _i : Fin 6, ((n + 9 : ℕ) : ℝ) / (D : ℝ) := sum_le_sum (fun i _ => large_card n D hD i)
    _ = _ := by simp
  let V := 8 * Real.log ((n + 8 : ℕ) : ℝ) ^ 9
  have hV : 0 ≤ V := by dsimp [V]; positivity
  calc
    _ = ∑ q ∈ S, tripleWeight n q := by
      symm
      apply sum_subset (filter_subset ..)
      intro q hq hn
      exact le_antisymm (le_of_not_gt fun hp => hn (mem_filter.mpr ⟨hq, hp⟩)) (tripleWeight_nonneg _ _)
    _ ≤ ∑ _q ∈ S, V := sum_le_sum fun _ hq => tripleWeight_upper (mem_filter.mp (mem_filter.mp hq).1).1
    _ = (S.card : ℝ) * V := by simp
    _ ≤ 6 * (((n + 9 : ℕ) : ℝ) / (D : ℝ)) * V := mul_le_mul_of_nonneg_right hcard hV
    _ = _ := by dsimp [V]; ring

def logCut (n : ℕ) : ℕ := (⌈Real.log ((n + 8 : ℕ) : ℝ)⌉₊ + 1) ^ 11

/-- Only square tests through a fixed power of the logarithm are needed. -/
theorem log_sifted_mass_on_failure {n : ℕ} (hfail : ¬HasRepresentation n) :
    siftedMass n (logCut n) ≤ 48 * ((n + 9 : ℕ) : ℝ) / Real.log ((n + 8 : ℕ) : ℝ) ^ 2 := by
  let L := Real.log ((n + 8 : ℕ) : ℝ)
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hCut : 0 < logCut n := by unfold logCut; positivity
  have hDen : L ^ 11 ≤ (logCut n : ℝ) := by
    change L ^ 11 ≤ (((⌈L⌉₊ + 1) ^ 11 : ℕ) : ℝ)
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    apply pow_le_pow_left₀ hL.le
    have h := Nat.le_ceil L
    change L ≤ (⌈L⌉₊ : ℝ) + 1
    linarith only [h]
  apply (sifted_mass_on_failure hCut hfail).trans
  change 48 * ((n + 9 : ℕ) : ℝ) / (logCut n : ℝ) * L ^ 9 ≤ _ / L ^ 2
  calc
    _ ≤ 48 * ((n + 9 : ℕ) : ℝ) / L ^ 11 * L ^ 9 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (pow_pos hL _) hDen)
        (pow_nonneg hL.le _)
    _ = _ := by field_simp

def lowSiftedMass (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 6 = 4 ∧
    siftedMass n (logCut n) ≤ 48 * ((n + 9 : ℕ) : ℝ) / Real.log ((n + 8 : ℕ) : ℝ) ^ 2

def SiftedLowerTail : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ T : ℕ, ∀ X ≥ T,
    ((lowSiftedMass X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

theorem frozen_of_sifted_lower_tail (h : SiftedLowerTail) : FrozenRightBound := by
  obtain ⟨δ, C, hδ, hδ', hC, T, hT⟩ := h
  refine ⟨δ, C, hδ, hδ', hC, T, fun X hX => ?_⟩
  apply le_trans (Nat.cast_le.mpr (card_le_card (t := lowSiftedMass X) ?_)) (hT X hX)
  intro n hn
  obtain ⟨hw, hm, hf⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hw, hm, log_sifted_mass_on_failure hf⟩

/-- On integers congruent to two modulo three, the order of the two
factors can be fixed by their residue classes. -/
def cofactorClass (t r : ℕ) : ℝ :=
  ∑ ab ∈ t.divisorsAntidiagonal.filter (fun ab => ab.1 % 3 = r),
    vonMangoldt ab.1 * vonMangoldt ab.2

private theorem residues_of_product {t a b : ℕ} (hab : a * b = t) (ht : t % 3 = 2) :
    (a % 3 = 1 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 1) := by
  have h : a % 3 * (b % 3) % 3 = 2 := by rw [← Nat.mul_mod, hab, ht]
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp_all

theorem opposite_cofactor_classes {t : ℕ} (ht : t % 3 = 2) :
    cofactorClass t 1 = cofactorClass t 2 := by
  apply sum_bij (fun ab _ => ab.swap)
  · intro ab hab
    obtain ⟨hm, hmod⟩ := mem_filter.mp hab
    obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hm
    have hRes := residues_of_product hprod ht
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨(mul_comm ..).trans hprod, hn⟩,
      by change ab.2 % 3 = 2; omega⟩
  · intro a _ b _ he
    simpa using congrArg Prod.swap he
  · intro ab hab
    obtain ⟨hm, hmod⟩ := mem_filter.mp hab
    obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hm
    have hRes := residues_of_product hprod ht
    refine ⟨ab.swap, mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨(mul_comm ..).trans hprod, hn⟩, ?_⟩, Prod.swap_swap _⟩
    change ab.2 % 3 = 1
    omega
  · intro ab _
    exact mul_comm _ _

theorem directed_lambdaTwo {t : ℕ} (ht : t % 3 = 2) :
    lambdaTwo t = vonMangoldt t * Real.log t + 2 * cofactorClass t 1 := by
  unfold lambdaTwo
  congr 1
  rw [← Nat.sum_divisorsAntidiagonal (fun a b => vonMangoldt a * vonMangoldt b)]
  have hparts : (t.divisorsAntidiagonal.filter fun ab => ¬ab.1 % 3 = 1) =
      t.divisorsAntidiagonal.filter (fun ab => ab.1 % 3 = 2) := by
    ext ab
    simp only [mem_filter]
    constructor
    · rintro ⟨h, hnot⟩
      exact ⟨h, ((residues_of_product (Nat.mem_divisorsAntidiagonal.mp h).1 ht).resolve_left
        (fun h1 => hnot h1.1)).1⟩
    · rintro ⟨h, h2⟩
      exact ⟨h, by omega⟩
  have hsplit := sum_filter_add_sum_filter_not (s := t.divisorsAntidiagonal)
    (fun ab => ab.1 % 3 = 1) (fun ab => vonMangoldt ab.1 * vonMangoldt ab.2)
  rw [hparts] at hsplit
  change cofactorClass t 1 + cofactorClass t 2 = _ at hsplit
  linarith only [hsplit, opposite_cofactor_classes ht]

/-- A strict excess over twice the directed composite cofactor sum supplies
a true witness. The two sums below have the identical set of endpoints. -/
theorem representation_of_cofactor_excess {n : ℕ} (S : Finset ℕ)
    (hS : ∀ q ∈ S, q ≤ n ∧ q % 6 = 5 ∧ ChenPrime (n - q) ∧ ChenPrime q ∧
      Squarefree (q + 6) ∧ Squarefree (q + 8))
    (h : 2 * (∑ q ∈ S, lambdaTwo (q + 8) * cofactorClass (q + 6) 1) <
      ∑ q ∈ S, lambdaTwo (q + 8) * lambdaTwo (q + 6)) : HasRepresentation n := by
  have hsplit : (∑ q ∈ S, lambdaTwo (q + 8) * lambdaTwo (q + 6)) =
      (∑ q ∈ S, lambdaTwo (q + 8) * (vonMangoldt (q + 6) * Real.log (q + 6 : ℕ))) +
        2 * ∑ q ∈ S, lambdaTwo (q + 8) * cofactorClass (q + 6) 1 := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    have hmod := (hS q hq).2.1
    rw [directed_lambdaTwo (t := q + 6) (by omega)]
    ring
  rw [hsplit] at h
  have hpos : 0 < ∑ q ∈ S, lambdaTwo (q + 8) * (vonMangoldt (q + 6) * Real.log (q + 6 : ℕ)) := by
    linarith only [h]
  have hnon (q : ℕ) := mul_nonneg (lambdaTwo_nonneg (q + 8))
    (mul_nonneg (vonMangoldt_nonneg (n := q + 6)) (Real.log_natCast_nonneg (q + 6)))
  obtain ⟨q, hq, hw⟩ := (sum_pos_iff_of_nonneg (fun q _ => hnon q)).mp hpos
  obtain ⟨hqn, _, hleft, hright, hsf, hsf'⟩ := hS q hq
  have hbranch := pos_of_mul_pos_right hw (lambdaTwo_nonneg (q + 8))
  have hSix := lambda_prime_of_squarefree hsf (pos_of_mul_pos_left hbranch (Real.log_natCast_nonneg _))
  have hEight := lambdaTwo_support hsf' (pos_of_mul_pos_left hw
    (mul_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg _)))
  exact ⟨n - q, mem_range.mpr (by omega), hleft, by
    rw [show n - (n - q) = q by omega]
    exact ⟨hright, hSix, hEight⟩⟩

#print axioms sifted_mass_on_failure
#print axioms log_sifted_mass_on_failure
#print axioms frozen_of_sifted_lower_tail
#print axioms directed_lambdaTwo
#print axioms representation_of_cofactor_excess

end
end Chen39SymmetricSquareSieve
