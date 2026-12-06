import ChenForcedFiveLambdaTwo
import Mathlib.Tactic.IntervalCases

namespace ChenModThreeSemiprime

open Finset ArithmeticFunction ChenForcedFiveLambdaTwo

def directedPairs (t : ℕ) : Finset (ℕ × ℕ) :=
  t.divisorsAntidiagonal.filter fun ab => ab.1 % 3 = 1 ∧ ab.2 % 3 = 2

def directedPrimePairs (t : ℕ) : Finset (ℕ × ℕ) :=
  (directedPairs t).filter fun ab => ab.1.Prime ∧ ab.2.Prime

private def swapPair : (ℕ × ℕ) ↪ (ℕ × ℕ) := (Equiv.prodComm ℕ ℕ).toEmbedding

private theorem residues_of_mul_mod_three {a b t : ℕ} (h : a * b = t) (ht : t % 3 = 2) :
    (a % 3 = 1 ∧ b % 3 = 2) ∨ (a % 3 = 2 ∧ b % 3 = 1) := by
  have hm : ((a % 3) * (b % 3)) % 3 = 2 := by rw [← Nat.mul_mod a b 3, h, ht]
  have ha := Nat.mod_lt a (by decide : 0 < 3)
  have hb := Nat.mod_lt b (by decide : 0 < 3)
  interval_cases ha' : a % 3 <;> interval_cases hb' : b % 3 <;> omega

private theorem map_swap_mem {t : ℕ} {ab : ℕ × ℕ} :
    ab ∈ (directedPairs t).map swapPair ↔
      ab ∈ t.divisorsAntidiagonal ∧ ab.1 % 3 = 2 ∧ ab.2 % 3 = 1 := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_map.mp h
    obtain ⟨hd, h₁, h₂⟩ := mem_filter.mp hx
    exact ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hd, h₂, h₁⟩
  · rintro ⟨hd, h₁, h₂⟩
    exact mem_map.mpr ⟨ab.swap, mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hd, h₂, h₁⟩, by
      change ab.swap.swap = ab
      simp⟩

/-- The direction is exact already on all divisor pairs, before any
squarefree restriction or deletion of prime powers. -/
theorem lambdaTwo_eq_mangoldt_add_directed {t : ℕ} (ht : t % 3 = 2) :
    lambdaTwo t = vonMangoldt t * Real.log (t : ℝ) +
      2 * ∑ ab ∈ directedPairs t, vonMangoldt ab.1 * vonMangoldt ab.2 := by
  let P := directedPairs t
  let f (ab : ℕ × ℕ) := vonMangoldt ab.1 * vonMangoldt ab.2
  have hUnion : t.divisorsAntidiagonal = P ∪ P.map swapPair := by
    ext ab
    constructor
    · intro h
      rcases residues_of_mul_mod_three (Nat.mem_divisorsAntidiagonal.mp h).1 ht with hd | hd
      · exact mem_union_left _ (mem_filter.mpr ⟨h, hd⟩)
      · exact mem_union_right _ (map_swap_mem.mpr ⟨h, hd⟩)
    · intro h
      rcases mem_union.mp h with h | h
      · exact (mem_filter.mp h).1
      · exact (map_swap_mem.mp h).1
  have hDisj : Disjoint P (P.map swapPair) := disjoint_left.mpr (fun ab h h' => by
    have hOne : ab.1 % 3 = 1 := (mem_filter.mp h).2.1
    have hTwo := (map_swap_mem.mp h').2.1
    omega)
  have hSum : (∑ ab ∈ P.map swapPair, f ab) = ∑ ab ∈ P, f ab := by
    rw [sum_map]
    exact sum_congr rfl (fun ab _ => mul_comm (vonMangoldt ab.2) (vonMangoldt ab.1))
  change _ + (∑ ab ∈ t.divisorsAntidiagonal, f ab) = _ + 2 * ∑ ab ∈ P, f ab
  rw [hUnion, sum_union hDisj, hSum, two_mul]

private theorem prime_of_squarefree_lambda {t : ℕ} (hs : Squarefree t) (h : vonMangoldt t ≠ 0) :
    t.Prime := Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, vonMangoldt_ne_zero_iff.mp h⟩

private theorem directed_sum_eq_prime_sum {t : ℕ} (hs : Squarefree t) :
    (∑ ab ∈ directedPairs t, vonMangoldt ab.1 * vonMangoldt ab.2) =
      ∑ ab ∈ directedPrimePairs t, Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ) := by
  have hf : directedPrimePairs t ⊆ directedPairs t := filter_subset _ _
  have hZero (ab : ℕ × ℕ) (hab : ab ∈ directedPairs t) (hNot : ab ∉ directedPrimePairs t) :
      vonMangoldt ab.1 * vonMangoldt ab.2 = 0 := by
    have he := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hab).1).1
    by_contra hne
    have ha := prime_of_squarefree_lambda (hs.squarefree_of_dvd (he ▸ dvd_mul_right ab.1 ab.2))
      (left_ne_zero_of_mul hne)
    have hb := prime_of_squarefree_lambda (hs.squarefree_of_dvd (he ▸ dvd_mul_left ab.2 ab.1))
      (right_ne_zero_of_mul hne)
    exact hNot (mem_filter.mpr ⟨hab, ha, hb⟩)
  rw [← sum_subset hf hZero]
  apply sum_congr rfl
  intro ab hab
  obtain ⟨_, ha, hb⟩ := mem_filter.mp hab
  rw [vonMangoldt_apply_prime ha, vonMangoldt_apply_prime hb]

noncomputable def primeLogSquare (t : ℕ) : ℝ := if t.Prime then Real.log (t : ℝ) ^ 2 else 0

/-- The prime term and the once-oriented semiprime term on squarefree inputs. -/
theorem lambdaTwo_eq_prime_add_semiprime {t : ℕ} (ht : t % 3 = 2) (hs : Squarefree t) :
    lambdaTwo t = primeLogSquare t +
      2 * ∑ ab ∈ directedPrimePairs t, Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ) := by
  rw [lambdaTwo_eq_mangoldt_add_directed ht, directed_sum_eq_prime_sum hs]
  have hPrimeTerm : vonMangoldt t * Real.log (t : ℝ) = primeLogSquare t := by
    by_cases hp : t.Prime
    · simp only [primeLogSquare, ite_eq_left hp, vonMangoldt_apply_prime hp, pow_two]
    · have hZero : vonMangoldt t = 0 := by by_contra h; exact hp (prime_of_squarefree_lambda hs h)
      simp only [primeLogSquare, ite_eq_right hp, hZero, zero_mul]
  rw [hPrimeTerm]

private theorem unique_prime_pair {t a b c d : ℕ}
    (ha : a.Prime) (hc : c.Prime) (hd : d.Prime) (ha₃ : a % 3 = 1) (hd₃ : d % 3 = 2)
    (hab : a * b = t) (hcd : c * d = t) : a = c ∧ b = d := by
  have hDiv : a ∣ c * d := (hab.trans hcd.symm) ▸ (dvd_mul_right a b)
  rcases ha.dvd_mul.mp hDiv with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq ha hc).mp h
    refine ⟨he, Nat.eq_of_mul_eq_mul_left hc.pos ?_⟩
    simpa only [he] using hab.trans hcd.symm
  · have he := (Nat.prime_dvd_prime_iff_eq ha hd).mp h
    omega

private theorem directed_eq_singleton {t a b : ℕ} (hab : (a, b) ∈ directedPrimePairs t) :
    directedPrimePairs t = {(a, b)} := by
  obtain ⟨hMem, ha, _⟩ := mem_filter.mp hab
  obtain ⟨hDiv, ha₃, _⟩ := mem_filter.mp hMem
  have he := (Nat.mem_divisorsAntidiagonal.mp hDiv).1
  ext ⟨c, d⟩
  constructor
  · intro h
    obtain ⟨hMem', hc, hd⟩ := mem_filter.mp h
    obtain ⟨hDiv', _, hd₃⟩ := mem_filter.mp hMem'
    obtain ⟨hAc, hBd⟩ := unique_prime_pair ha hc hd ha₃ hd₃ he (Nat.mem_divisorsAntidiagonal.mp hDiv').1
    exact mem_singleton.mpr (Prod.ext hAc.symm hBd.symm)
  · intro h
    cases (mem_singleton.mp h)
    exact hab

theorem composite_semiprime_exact {t : ℕ} (ht : t % 3 = 2) (hs : Squarefree t)
    (hNot : ¬ t.Prime) (hMass : 0 < lambdaTwo t) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a % 3 = 1 ∧ b % 3 = 2 ∧ a * b = t ∧
      lambdaTwo t = 2 * Real.log (a : ℝ) * Real.log (b : ℝ) ∧
      ∀ c d : ℕ, c.Prime → d.Prime → c % 3 = 1 → d % 3 = 2 → c * d = t → c = a ∧ d = b := by
  have hLam := lambdaTwo_eq_prime_add_semiprime ht hs
  simp only [primeLogSquare, ite_eq_right hNot, zero_add] at hLam
  have hExists : ∃ ab ∈ directedPrimePairs t, 0 < Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ) := by
    by_contra! h
    have hSum := sum_nonpos h
    linarith only [hMass, hLam, hSum]
  obtain ⟨⟨a, b⟩, hab, _⟩ := hExists
  obtain ⟨hMem, ha, hb⟩ := mem_filter.mp hab
  obtain ⟨hDiv, ha₃, hb₃⟩ := mem_filter.mp hMem
  have he := (Nat.mem_divisorsAntidiagonal.mp hDiv).1
  refine ⟨a, b, ha, hb, ha₃, hb₃, he, ?_, fun c d hc hd _ hd₃ hcde => ?_⟩
  · rw [hLam, directed_eq_singleton hab, sum_singleton]
    ring
  · obtain ⟨hca, hdb⟩ := unique_prime_pair ha hc hd ha₃ hd₃ he hcde
    exact ⟨hca.symm, hdb.symm⟩

/-- The exact debit retains the other right weight at the same `q`. -/
theorem joint_mass_eq_prime_mass_add_debit (S : Finset ℕ) (A : ℕ → ℝ)
    (hS : ∀ q ∈ S, (q + 6) % 3 = 2 ∧ Squarefree (q + 6)) :
    (∑ q ∈ S, A q * lambdaTwo (q + 8) * lambdaTwo (q + 6)) =
      (∑ q ∈ S, A q * lambdaTwo (q + 8) * primeLogSquare (q + 6)) +
      2 * ∑ q ∈ S, A q * lambdaTwo (q + 8) *
        (∑ ab ∈ directedPrimePairs (q + 6), Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ)) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [lambdaTwo_eq_prime_add_semiprime (hS q hq).1 (hS q hq).2]
  ring

noncomputable def semiprimeDebit (t : ℕ) : ℝ :=
  2 * ∑ ab ∈ directedPrimePairs t, Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ)

theorem semiprime_debit_prime_product {t r v : ℕ} (hr : r.Prime) (hv : v.Prime)
    (he : r * v = t) (ht : t % 3 = 2) :
    semiprimeDebit t = 2 * Real.log (r : ℝ) * Real.log (v : ℝ) := by
  have ht0 : t ≠ 0 := he ▸ (Nat.mul_pos hr.pos hv.pos).ne'
  rcases residues_of_mul_mod_three he ht with h | h
  · have hm : (r, v) ∈ directedPrimePairs t :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨he, ht0⟩, h⟩, hr, hv⟩
    rw [semiprimeDebit, directed_eq_singleton hm, sum_singleton]
    ring
  · have hm : (v, r) ∈ directedPrimePairs t := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, ht0⟩, h.2, h.1⟩, hv, hr⟩
      exact (Nat.mul_comm _ _).trans he
    rw [semiprimeDebit, directed_eq_singleton hm, sum_singleton]
    ring

theorem semiprime_debit_nonneg (t : ℕ) : 0 ≤ semiprimeDebit t := by
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro ab hab
  obtain ⟨_, ha, hb⟩ := mem_filter.mp hab
  exact mul_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr ha.one_lt.le))
    (Real.log_nonneg (Nat.one_le_cast.mpr hb.one_lt.le))

/-- An arithmetic-mean bound on the actual log weights, charging each
semiprime once with its full ordered convolution weight. -/
theorem semiprime_debit_le_log_sq {t B : ℕ} (hB : t ≤ B) :
    semiprimeDebit t ≤ Real.log (B : ℝ) ^ 2 / 2 := by
  by_cases h : (directedPrimePairs t).Nonempty
  · obtain ⟨⟨a, b⟩, hab⟩ := h
    obtain ⟨hD, ha, hb⟩ := mem_filter.mp hab
    have he : a * b = t := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hD).1).1
    have hLog := Real.log_mul (Nat.cast_ne_zero.mpr ha.ne_zero) (Nat.cast_ne_zero.mpr hb.ne_zero)
    have hSum : Real.log (t : ℝ) = Real.log (a : ℝ) + Real.log (b : ℝ) := by
      rw [← he, Nat.cast_mul, hLog]
    have hA : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr ha.one_lt.le)
    have hB' : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hb.one_lt.le)
    have ht : 0 < t := he ▸ Nat.mul_pos ha.pos hb.pos
    have hLg := Real.log_le_log (Nat.cast_pos.mpr ht) (Nat.cast_le.mpr hB)
    have hSq := pow_le_pow_left₀ (show 0 ≤ Real.log (t : ℝ) by linarith only [hSum, hA, hB']) hLg 2
    rw [hSum] at hSq
    rw [semiprimeDebit, directed_eq_singleton hab, sum_singleton]
    dsimp only
    nlinarith only [hSq, sq_nonneg (Real.log (a : ℝ) - Real.log (b : ℝ))]
  · rw [semiprimeDebit, not_nonempty_iff_eq_empty.mp h, sum_empty, mul_zero]
    positivity

theorem weighted_debit_le_card (S : Finset ℕ) (A : ℕ → ℝ) {M : ℝ} {B : ℕ} (hM : 0 ≤ M)
    (hA : ∀ q ∈ S, A q * lambdaTwo (q + 8) ≤ M) (hB : ∀ q ∈ S, q + 6 ≤ B) :
    (∑ q ∈ S, A q * lambdaTwo (q + 8) * semiprimeDebit (q + 6)) ≤
      M * (Real.log (B : ℝ) ^ 2 / 2) * (S.card : ℝ) := by
  calc
    _ ≤ ∑ _q ∈ S, M * (Real.log (B : ℝ) ^ 2 / 2) := sum_le_sum fun q hq =>
      mul_le_mul (hA q hq) (semiprime_debit_le_log_sq (hB q hq)) (semiprime_debit_nonneg _) hM
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ)]

end ChenModThreeSemiprime
