import Chen39CenterReverseBudget
import Chen39HardPairGeometry
import ChenForcedFiveConvolution

namespace Chen39CenterGrowthBands

open Finset ArithmeticFunction
open Chen39HardPairGeometry (Witness Chen P2 nearRight)
open scoped Classical

open private Chen39CenterReverseBudget.quotient_eq Chen39CenterReverseBudget.quotient_mem
  from Chen39CenterReverseBudget
open Chen39CenterReverseBudget (quotient_eq quotient_mem)

noncomputable section

/-- A divisor and cofactor restriction can be made before or after reversal.
The weight is evaluated at the original index in both orientations. -/
def reverseSum (I : Finset ℕ) (g : ℕ → ℝ) (v : ℕ → ℕ) (M E : Finset ℕ) : ℝ :=
  ∑ m ∈ M, Real.log (m : ℝ) *
    ∑ k ∈ I.filter (fun k => m ∈ (v k).divisors ∧ v k / m ∈ E),
      g k * (moebius (v k / m) : ℝ)

theorem reverse_by_divisor (I : Finset ℕ) (g : ℕ → ℝ) (v : ℕ → ℕ) (M E : Finset ℕ) :
    reverseSum I g v M E =
      ∑ d ∈ E, (moebius d : ℝ) *
        ∑ k ∈ I.filter (fun k => d ∈ (v k).divisors ∧ v k / d ∈ M),
          g k * Real.log ((v k / d : ℕ) : ℝ) := by
  let A (k : ℕ) := M.filter (fun m => m ∈ (v k).divisors ∧ v k / m ∈ E)
  let B (k : ℕ) := E.filter (fun d => d ∈ (v k).divisors ∧ v k / d ∈ M)
  have hRow (k : ℕ) :
      (∑ m ∈ A k, Real.log (m : ℝ) * (g k * (moebius (v k / m) : ℝ))) =
        ∑ d ∈ B k, (moebius d : ℝ) * (g k * Real.log ((v k / d : ℕ) : ℝ)) := by
    apply sum_bij (fun m _ => v k / m)
    · intro m hm
      obtain ⟨hmM, hmD, hmQ⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hmQ, quotient_mem hmD, by rwa [quotient_eq hmD]⟩
    · intro m hm j hj he
      rw [← quotient_eq (mem_filter.mp hm).2.1, ← quotient_eq (mem_filter.mp hj).2.1, he]
    · intro d hd
      obtain ⟨hdE, hdD, hdQ⟩ := mem_filter.mp hd
      exact ⟨v k / d, mem_filter.mpr ⟨hdQ, quotient_mem hdD, by rwa [quotient_eq hdD]⟩,
        quotient_eq hdD⟩
    · intro m hm
      rw [quotient_eq (mem_filter.mp hm).2.1]
      ring
  calc
    _ = ∑ k ∈ I, ∑ m ∈ A k, Real.log (m : ℝ) *
        (g k * (moebius (v k / m) : ℝ)) := by
      simp only [reverseSum, A]
      simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
      exact sum_comm
    _ = ∑ k ∈ I, ∑ d ∈ B k, (moebius d : ℝ) *
        (g k * Real.log ((v k / d : ℕ) : ℝ)) :=
      sum_congr rfl (fun k _ => hRow k)
    _ = _ := by
      simp only [B]
      simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
      exact sum_comm

/-- On the highest cofactor strip, the original long divisor lies at or below
the enlarged divisor cut. This preserves any separate weight on the points. -/
theorem top_cofactors_clip_divisor (I : Finset ℕ) (g : ℕ → ℝ) (v : ℕ → ℕ)
    {D D' V : ℕ} (hDV : D' ≤ V) (hV : ∀ k ∈ I, v k ≤ V) :
    reverseSum I g v (Ioc (V / (D' + 1)) (V / (D + 1))) (Ioc D V) =
      reverseSum I g v (Ioc (V / (D' + 1)) (V / (D + 1))) (Ioc D D') := by
  unfold reverseSum
  apply sum_congr rfl
  intro m hm
  congr 1
  have hFilters :
      I.filter (fun k => m ∈ (v k).divisors ∧ v k / m ∈ Ioc D V) =
        I.filter (fun k => m ∈ (v k).divisors ∧ v k / m ∈ Ioc D D') := by
    ext k
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hk, hd, hD, _⟩
      have hmV := (mem_Ioc.mp hm).1
      have hU : v k / m ≤ D' := by
        by_contra! hBad
        have hProd : m * (D' + 1) ≤ V := (Nat.mul_le_mul_left m (by omega)).trans
          ((Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).le.trans (hV k hk))
        exact (not_le_of_gt hmV) ((Nat.le_div_iff_mul_le (by omega : 0 < D' + 1)).mpr hProd)
      exact ⟨hk, hd, hD, hU⟩
    · rintro ⟨hk, hd, hD, hU⟩
      exact ⟨hk, hd, hD, hU.trans hDV⟩
  rw [hFilters]

theorem cofactor_window {d t L U : ℕ} (hd : 0 < d) (hDiv : d ∣ t) :
    t / d ∈ Ioc L U ↔ t ∈ Ioc (d * L) (d * U) := by
  have hMul := Nat.mul_div_cancel' hDiv
  simp only [mem_Ioc]
  constructor
  · rintro ⟨hL, hU⟩
    exact ⟨by simpa only [hMul] using Nat.mul_lt_mul_of_pos_left hL hd,
      by simpa only [hMul] using Nat.mul_le_mul_left d hU⟩
  · rintro ⟨hL, hU⟩
    exact ⟨(Nat.mul_lt_mul_left hd).mp (by simpa only [hMul] using hL),
      (Nat.mul_le_mul_left_iff hd).mp (by simpa only [hMul] using hU)⟩

/-- A count of the admissible pairs bounds the absolute cost of the same
signed term, with no distribution premise on the extra point weights. -/
theorem abs_reverseSum_le_count (I : Finset ℕ) (g : ℕ → ℝ) (v : ℕ → ℕ) (M E : Finset ℕ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hLog : ∀ m ∈ M, |Real.log (m : ℝ)| ≤ A) (hG : ∀ k ∈ I, |g k| ≤ B) :
    |reverseSum I g v M E| ≤ A * B *
      ∑ m ∈ M, ((I.filter (fun k => m ∈ (v k).divisors ∧ v k / m ∈ E)).card : ℝ) := by
  unfold reverseSum
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro m hm
  let S := I.filter (fun k => m ∈ (v k).divisors ∧ v k / m ∈ E)
  have hInner : |∑ k ∈ S, g k * (moebius (v k / m) : ℝ)| ≤ B * (S.card : ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [show B * (S.card : ℝ) = ∑ _k ∈ S, B by simp [mul_comm]]
    apply sum_le_sum
    intro k hk
    have hOne : |(moebius (v k / m) : ℝ)| ≤ 1 := by
      exact_mod_cast (abs_moebius_le_one (n := v k / m))
    rw [abs_mul]
    exact (mul_le_mul (hG k (mem_filter.mp hk).1) hOne (abs_nonneg _) hB).trans_eq (mul_one B)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (hLog m hm) hInner (abs_nonneg _) hA

end

def BExtras (n u : ℕ) : Prop :=
  nearRight u ≤ n ∧ Chen (n - nearRight u) ∧ (nearRight u + 6).Prime ∧ P2 (nearRight u + 8)

theorem branchB_factorization {n u : ℕ} (hu : 5 ≤ u) :
    Witness n (nearRight u) ↔ u.Prime ∧ (nearRight u).Prime ∧ BExtras n u := by
  rw [Chen39HardPairGeometry.near_right_witness_iff hu]
  have h₆ : nearRight u + 6 = 5 * u + 4 := by unfold nearRight; omega
  have h₈ : nearRight u + 8 = 5 * u + 6 := by unfold nearRight; omega
  unfold BExtras
  rw [h₆, h₈]
  tauto

/-- The left cofactor is prime from the true left Chen test. This assertion
does not use primality of the tested centre. -/
theorem B_left_cofactor {n u : ℕ} (hn : n % 30 = 16) (hu : u % 6 = 5) (h : BExtras n u) :
    ∃ w : ℕ, w.Prime ∧ n - nearRight u + 2 = 5 * w := by
  have hu₅ : 5 ≤ u := by omega
  have hq := (Chen39HardPairGeometry.right_affine_residues hu₅ hu).2
  let p := n - nearRight u
  have hp : p % 30 = 23 := by
    have := h.1
    dsimp [p]
    omega
  let w := (p + 2) / 5
  have hMul : 5 * w = p + 2 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))
  have hw : 1 < w := by omega
  have hP : ChenForcedFiveConvolution.P2 (5 * w) := by
    rw [hMul]
    exact h.2.1.2
  exact ⟨w, (ChenForcedFiveConvolution.five_mul_p2_iff hw).mp hP, hMul.symm⟩

theorem cofactor_of_p2 {r t : ℕ} (hr : r.Prime) (ht : r < t) (hd : r ∣ t) (hP : P2 t) :
    (t / r).Prime := by
  have he : r * (t / r) = t := Nat.mul_div_cancel' hd
  have hq : 1 < t / r := by
    by_contra! h
    have hh := Nat.mul_le_mul_left r h
    rw [he, mul_one] at hh
    omega
  have hFact := (Nat.perm_primeFactorsList_mul hr.ne_zero (show t / r ≠ 0 by omega)).length_eq
  rw [he, List.length_append, Nat.primeFactorsList_prime hr] at hFact
  have hNonempty : 0 < (t / r).primeFactorsList.length :=
    (ArithmeticFunction.cardFactors_pos_iff_one_lt).mpr hq
  apply (ArithmeticFunction.cardFactors_eq_one_iff_prime).mp
  change (t / r).primeFactorsList.length = 1
  change t.primeFactorsList.length ≤ 2 at hP
  simp only [List.length_singleton] at hFact
  omega

theorem reversal_keeps_center {m d u : ℕ} (hu : 0 < u) (h : m * d = nearRight u) :
    (m * d + 2) / 5 = u := by
  unfold nearRight at h
  omega

/-- The class modulo the first two Maynard factors depends only on these
factors and the physical wheel. Any remaining modulus factor can vary. -/
theorem projected_core_residue {W E a u u' : ℕ} (hWE : W.Coprime E) (hE : E.Coprime 5)
    (hu : 0 < u) (hu' : 0 < u') (ha : u ≡ a [MOD W]) (ha' : u' ≡ a [MOD W])
    (hd : E ∣ nearRight u) (hd' : E ∣ nearRight u') :
    u ≡ u' [MOD W * E] := by
  have hAdd (j : ℕ) (hj : 0 < j) (hh : E ∣ nearRight j) : 5 * j ≡ 2 [MOD E] := by
    have hEq : nearRight j + 2 = 5 * j := by unfold nearRight; omega
    simpa only [hEq, zero_add] using (Nat.modEq_zero_iff_dvd.mpr hh).add_right 2
  exact (Nat.modEq_and_modEq_iff_modEq_mul hWE).mp
    ⟨ha.trans ha'.symm, Nat.ModEq.cancel_left_of_coprime hE ((hAdd u hu hd).trans (hAdd u' hu' hd').symm)⟩

theorem shared_factor_square {p m d : ℕ} (hm : p ∣ m) (hd : p ∣ d) : p ^ 2 ∣ m * d := by
  simpa only [pow_two] using Nat.mul_dvd_mul hm hd

private theorem prime_not_dvd_of_lt {l p : ℕ} (hl : l.Prime) (hp : p.Prime)
    (hlt : l < p) : ¬ l ∣ p := by
  intro hd
  exact (ne_of_lt hlt) ((Nat.prime_dvd_prime_iff_eq hl hp).mp hd)

theorem companion_small_factor_exclusion {l r t : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hrT : r < t) (hrDiv : r ∣ t) (hP : P2 t) (hNe : l ≠ r) (hLt : l < t / r) : ¬ l ∣ t := by
  have hq := cofactor_of_p2 hr hrT hrDiv hP
  have hMul := Nat.mul_div_cancel' hrDiv
  rw [← hMul]
  intro hd
  rcases hl.dvd_mul.mp hd with h | h
  · exact hNe ((Nat.prime_dvd_prime_iff_eq hl hr).mp h)
  · exact prime_not_dvd_of_lt hl hq hLt h

/-- These are the five exclusions in the composite-centre sieve, with
the small factor of the last companion already removed from the local primes. -/
theorem marked_root_exclusions {l n u : ℕ} (hl : l.Prime) (hl₅ : 5 < l)
    (hn : n % 30 = 16) (hu : u % 6 = 5) (huPrime : u.Prime)
    (hB : BExtras n u) (huBig : l < u) (hpBig : 5 * l < n - nearRight u + 2)
    (hRightBig : l < nearRight u + 6) (hCompanion : ¬ l ∣ nearRight u + 8) :
    (¬ l ∣ nearRight u + 2) ∧ (¬ l ∣ nearRight u + 6) ∧
      (¬ l ∣ nearRight u + 8) ∧ (¬ l ∣ n - nearRight u) ∧ (¬ l ∣ n - nearRight u + 2) := by
  obtain ⟨w, hwP, hw⟩ := B_left_cofactor hn hu hB
  have hFive : ¬ l ∣ 5 := fun h =>
    (ne_of_gt hl₅) ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 5)).mp h)
  have huEq : nearRight u + 2 = 5 * u := by unfold nearRight; omega
  have hpPrime := hB.2.1.1
  have hLeft : l < n - nearRight u := by omega
  have hwBig : l < w := by omega
  refine ⟨?_, prime_not_dvd_of_lt hl hB.2.2.1 hRightBig, hCompanion,
    prime_not_dvd_of_lt hl hpPrime hLeft, ?_⟩
  · rw [huEq]
    exact fun h => (hl.dvd_mul.mp h).elim hFive (prime_not_dvd_of_lt hl huPrime huBig)
  · rw [hw]
    exact fun h => (hl.dvd_mul.mp h).elim hFive (prime_not_dvd_of_lt hl hwP hwBig)

#print axioms reverse_by_divisor
#print axioms top_cofactors_clip_divisor
#print axioms cofactor_window
#print axioms abs_reverseSum_le_count
#print axioms branchB_factorization
#print axioms B_left_cofactor
#print axioms cofactor_of_p2
#print axioms projected_core_residue
#print axioms companion_small_factor_exclusion
#print axioms marked_root_exclusions

end Chen39CenterGrowthBands
