import Mathlib
import RightWindowHits
import ChenResidueTransfer

/-!
For every eligible target, a single progression of shared right summands avoids
any prescribed finite set of local prime obstructions on all six forms. A forced
factor of five is removed once from each of the three shifted forms.
-/

namespace ChenAllResidueRows

open Finset

def stripFive (t : ℕ) : ℕ := if 5 ∣ t then t / 5 else t

def LocalValues (m n q : ℕ) : Prop :=
  (n - q).Coprime m ∧ q.Coprime m ∧ (q + 6).Coprime m ∧
  (stripFive (n - q + 2)).Coprime m ∧ (stripFive (q + 2)).Coprime m ∧
  (stripFive (q + 8)).Coprime m

private theorem strip_dvd (t : ℕ) : stripFive t ∣ t := by
  by_cases h : 5 ∣ t
  · simpa only [stripFive, ite_eq_left h] using Nat.div_dvd_of_dvd h
  · simp [stripFive, h]

private theorem coprime_thirty {t : ℕ} (h₂ : t % 2 ≠ 0) (h₃ : t % 3 ≠ 0)
    (h₅ : t % 5 ≠ 0) : t.Coprime 30 := by
  change t.Coprime (2 * 3 * 5)
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (h₂ ∘ Nat.mod_eq_zero_of_dvd)).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (h₃ ∘ Nat.mod_eq_zero_of_dvd)).symm⟩,
    ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr (h₅ ∘ Nat.mod_eq_zero_of_dvd)).symm⟩

private theorem stripped_small {t : ℕ} (h6 : t % 6 = 1) (h25 : t % 25 ≠ 0) :
    (stripFive t).Coprime 30 := by
  by_cases h : 5 ∣ t
  · rw [stripFive, ite_eq_left h]
    apply coprime_thirty <;> omega
  · rw [stripFive, ite_eq_right h]
    apply coprime_thirty <;> omega

private theorem coprime_of_congruent {a b d : ℕ} (hab : a ≡ b [MOD d])
    (hb : b.Coprime d) : a.Coprime d := by
  apply Nat.coprime_of_dvd
  intro l hl hla hld
  have hbl : l ∣ b := Nat.modEq_zero_iff_dvd.mp
    ((hab.of_dvd hld).symm.trans (Nat.modEq_zero_iff_dvd.mpr hla))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hbl, hld⟩) hb

/-- Every member up to n of the indicated class has all six values coprime to 30d. -/
theorem local_progression (d n : ℕ) (hd : 0 < d) (hc : d.Coprime 30) (hn : n % 6 = 4) :
    ∃ A < 150 * d, ∀ q ≤ n, q ≡ A [MOD 150 * d] → LocalValues (30 * d) n q := by
  obtain ⟨β, hβ, hsmall⟩ := Sol39ChenObstruction.compatible_mod_one_fifty hn
  obtain ⟨a, b, c, hab, hac, hsum, hsum'⟩ := ChenResidueTransfer.local_coprime_thirty d n hd hc
  have h150 : Nat.Coprime 150 d :=
    (hc.mul_right (Nat.Coprime.of_dvd_right (by decide : 5 ∣ 30) hc)).symm
  let K := Nat.chineseRemainder h150 β b.val
  refine ⟨K.val, Nat.chineseRemainder_lt_mul h150 _ _ (by decide) hd.ne', ?_⟩
  intro q hqn hq
  have h150q : q ≡ β [MOD 150] :=
    (hq.of_dvd (dvd_mul_right 150 d)).trans K.property.1
  have hqd : q ≡ b.val [MOD d] :=
    (hq.of_dvd (dvd_mul_left d 150)).trans K.property.2
  obtain ⟨hp6, hq6, hp5, hq5, hq65, hp25, hq25, hq825⟩ :=
    hsmall q (Eq.trans (show q % 150 = β % 150 from h150q) (Nat.mod_eq_of_lt hβ)) hqn
  have hpd : (n - q) ≡ a.val [MOD d] :=
    hqd.add_right_cancel (show (n - q) + q ≡ a.val + b.val [MOD d] by
      simpa only [Nat.ModEq, Nat.sub_add_cancel hqn] using hsum)
  have hqd' : q + 6 ≡ c.val [MOD d] :=
    hpd.add_left_cancel (show (n - q) + (q + 6) ≡ a.val + c.val [MOD d] by
      simpa only [Nat.ModEq, ← Nat.add_assoc, Nat.sub_add_cancel hqn] using hsum')
  simp only [ChenResidueTransfer.Compatible, Nat.coprime_mul_iff_left] at hab hac
  have combine {t : ℕ} (hs : t.Coprime 30) (hl : t.Coprime d) : t.Coprime (30 * d) :=
    hs.mul_right hl
  have shifted {t u : ℕ} (h6 : t % 6 = 1) (h25 : t % 25 ≠ 0)
      (heq : t ≡ u [MOD d]) (hu : u.Coprime d) : (stripFive t).Coprime (30 * d) :=
    combine (stripped_small h6 h25) (Nat.Coprime.of_dvd_left (strip_dvd t) (coprime_of_congruent heq hu))
  exact ⟨combine (coprime_thirty (by omega) (by omega) hp5) (coprime_of_congruent hpd hab.1.1.1),
    combine (coprime_thirty (by omega) (by omega) hq5) (coprime_of_congruent hqd hab.1.2),
    combine (coprime_thirty (by omega) (by omega) hq65) (coprime_of_congruent hqd' hac.1.2),
    shifted (by omega) hp25 (hpd.add_right 2) hab.1.1.2,
    shifted (by omega) hq25 (hqd.add_right 2) hab.2,
    shifted (by omega) hq825 (hqd'.add_right 2) hac.2⟩

/-- The modulus may have arbitrary prime powers, including powers of two, three and five. -/
theorem local_progression_any (m n : ℕ) (hm : 0 < m) (hn : n % 6 = 4) :
    ∃ A < 150 * m, ∀ q ≤ n, q ≡ A [MOD 150 * m] → LocalValues m n q := by
  classical
  let s := m.primeFactors.filter (fun p => ¬ p ∣ 30)
  let d := ∏ p ∈ s, p
  have hdvd : d ∣ m := (prod_dvd_prod_of_subset s m.primeFactors id (filter_subset ..)).trans
    (Nat.prod_primeFactors_dvd m)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
  have hcop : d.Coprime 30 := Nat.Coprime.prod_left fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2
  have transfer {t : ℕ} (h : t.Coprime (30 * d)) : t.Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpm
    have hpd : p ∣ 30 * d := by
      by_cases hsmall : p ∣ 30
      · exact hsmall.trans (dvd_mul_right 30 d)
      · have hps : p ∈ s := mem_filter.mpr ⟨hp.mem_primeFactors hpm hm.ne', hsmall⟩
        exact (dvd_prod_of_mem id hps).trans (dvd_mul_left d 30)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpt, hpd⟩) h
  obtain ⟨a, ha, hall⟩ := local_progression d n hd hcop hn
  refine ⟨a, ha.trans_le (Nat.mul_le_mul_left 150 (Nat.le_of_dvd hm hdvd)), ?_⟩
  intro q hq hrow
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hall q hq (hrow.of_dvd (Nat.mul_dvd_mul_left 150 hdvd))
  exact ⟨transfer h₁, transfer h₂, transfer h₃, transfer h₄, transfer h₅, transfer h₆⟩

noncomputable def balancedCandidates (m n : ℕ) : Finset ℕ := by
  classical
  exact (Icc (n / 3) (2 * n / 3)).filter (LocalValues m n)

/-- Counts distinct q in the middle third of the target, on one fixed CRT progression. -/
theorem balanced_candidates_count (m n : ℕ) (hm : 0 < m) (hn : n % 6 = 4) :
    (2 * n / 3) / (150 * m) - (n / 3 / (150 * m) + 1) ≤ (balancedCandidates m n).card := by
  classical
  obtain ⟨a, ha, hrow⟩ := local_progression_any m n hm hn
  let M := 150 * m
  let L := n / 3
  let U := 2 * n / 3
  have hM : 0 < M := by dsimp [M]; omega
  have ham : a < M := ha
  have hbefore : L < M * (L / M + 1) := by
    have := Nat.mod_add_div L M
    have := Nat.mod_lt L hM
    rw [Nat.mul_succ]
    omega
  let addr (k : ℕ) := M * k + a
  have hinj : StrictMono addr := fun x y h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hM) a
  have hmap : Set.MapsTo addr (↑(Ico (L / M + 1) (U / M)) : Set ℕ) (↑(balancedCandidates m n)) := by
    intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_Ico.mp hk
    have hlo := Nat.mul_le_mul_left M hk₁
    have hhi := Nat.mul_le_mul_left M (show k + 1 ≤ U / M by omega)
    rw [Nat.mul_succ] at hhi
    have hu : M * (U / M) ≤ U := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self U M
    have hw : L ≤ addr k ∧ addr k ≤ U := by dsimp [addr]; omega
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr hw, hrow _ ?_ ?_⟩
    · have : U ≤ n := by dsimp [U]; omega
      exact hw.2.trans this
    · exact Nat.ModEq.modulus_mul_add
  simpa only [Nat.card_Ico] using card_le_card_of_injOn addr hmap hinj.injective.injOn

private theorem shifted_p2 {t : ℕ} (hp : (stripFive t).Prime) : t.primeFactorsList.length ≤ 2 := by
  by_cases ht : 5 ∣ t
  · rw [stripFive, ite_eq_left ht] at hp
    have hprod : 5 * (t / 5) = t := Nat.mul_div_cancel' ht
    have hlen := (Nat.perm_primeFactorsList_mul (by decide : 5 ≠ 0) hp.ne_zero).length_eq
    rw [hprod, Nat.primeFactorsList_prime (by decide : Nat.Prime 5), Nat.primeFactorsList_prime hp] at hlen
    exact hlen.le
  · rw [stripFive, ite_eq_right ht] at hp
    rw [Nat.primeFactorsList_prime hp]
    simp

/-- Simultaneous primality of the stripped forms gives an actual representation. -/
theorem six_primes_give_representation {n q : ℕ} (hle : q ≤ n)
    (hp : (n - q).Prime) (hq : q.Prime) (h6 : (q + 6).Prime)
    (hp' : (stripFive (n - q + 2)).Prime) (hq' : (stripFive (q + 2)).Prime)
    (h8 : (stripFive (q + 8)).Prime) :
    ∃ p : ℕ, n = p + q ∧ n + 6 = p + (q + 6) ∧
      ChenResidueTransfer.Chen p ∧ ChenResidueTransfer.Chen q ∧ ChenResidueTransfer.Chen (q + 6) := by
  exact ⟨n - q, by omega, by omega, ⟨hp, shifted_p2 hp'⟩, ⟨hq, shifted_p2 hq'⟩,
    ⟨h6, shifted_p2 h8⟩⟩

end ChenAllResidueRows
