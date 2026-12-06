import Mathlib
import Mathlib.NumberTheory.Primorial
import Conjectures.Goldbach.ChenPrescribedProgressions

/-!
# Genuine Chen representations with sifted additional shifts

Outside a power-saving exceptional set in the original 39ed right half-window,
the final theorem counts at least K X / ((1+log(3X+1))^4 (log(z+2))^6) distinct
genuine Chen pairs per target. Both q+6 and the five-stripped q+8 have no prime
factor through z=floor(c log X). Another theorem forces a proper divisor of q+6.

The analytic input is the Apache-2.0 Goldbach project module
`Conjectures.Goldbach.ChenPrescribedProgressions` at
`de423746b17cfa099340988b7f9f45a04039cdf6`. The local CRT proofs, the
uniform exceptional set, and the multiplicity argument are the 39ed team's
extensions. This file needs only that project module in addition to Mathlib.
-/

namespace ChenResidueTransfer

open scoped Classical
open Finset

def Chen (p : ℕ) : Prop := p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2

def Compatible {d : ℕ} (a b : Fin d) : Prop :=
  (a.val * (a.val + 2) * b.val * (b.val + 2)).Coprime d

def LocalRows (d n : ℕ) : Prop :=
  ∃ a b c : Fin d, Compatible a b ∧ Compatible a c ∧
    n % d = (a.val + b.val) % d ∧ (n + 6) % d = (a.val + c.val) % d

private def representative {d : ℕ} [NeZero d] (a : ZMod d) : Fin d := ⟨a.val, a.val_lt⟩

private theorem compatible_of_nonzero {d : ℕ} (hd : d.Prime) [NeZero d] [Fact d.Prime]
    (a b : ZMod d) (ha : a ≠ 0) (ha2 : a + 2 ≠ 0) (hb : b ≠ 0) (hb2 : b + 2 ≠ 0) :
    Compatible (representative a) (representative b) := by
  apply Nat.Coprime.symm
  apply hd.coprime_iff_not_dvd.mpr
  intro hdiv
  have hzero := (ZMod.natCast_eq_zero_iff _ d).2 hdiv
  change ((a.val * (a.val + 2) * b.val * (b.val + 2) : ℕ) : ZMod d) = 0 at hzero
  push_cast at hzero
  simp only [ZMod.natCast_zmod_val] at hzero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha2) hb) hb2) hzero

theorem local_prime (d n : ℕ) (hd : d.Prime) (h7 : 7 ≤ d) : LocalRows d n := by
  let : NeZero d := ⟨hd.ne_zero⟩
  let : Fact d.Prime := ⟨hd⟩
  let u : ZMod d := n
  let L : List (ZMod d) := [0, -2, u, u + 2, u + 6, u + 8]
  have hcard : L.toFinset.card < (univ : Finset (ZMod d)).card := by
    have hlen : L.toFinset.card ≤ 6 := L.toFinset_card_le
    simpa only [card_univ, ZMod.card] using (show L.toFinset.card < d by omega)
  obtain ⟨a, _, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hne : ∀ k ∈ L, a ≠ k := by
    rintro k hk rfl
    exact hnot (List.mem_toFinset.mpr hk)
  have ha := hne 0 (by simp [L])
  have ha2 : a + 2 ≠ 0 := by
    intro h
    apply hne (-2) (by simp [L])
    linear_combination h
  have hb : u - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne u (by simp [L])))
  have hb2 : u - a + 2 ≠ 0 := by
    intro h
    apply hne (u + 2) (by simp [L])
    linear_combination -h
  have hc : u + 6 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne (u + 6) (by simp [L])))
  have hc2 : u + 6 - a + 2 ≠ 0 := by
    intro h
    apply hne (u + 8) (by simp [L])
    linear_combination -h
  refine ⟨representative a, representative (u - a), representative (u + 6 - a),
    compatible_of_nonzero hd _ _ ha ha2 hb hb2, compatible_of_nonzero hd _ _ ha ha2 hc hc2, ?_, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff' _ _ d).mp
    change (n : ZMod d) = ((a.val + (u - a).val : ℕ) : ZMod d)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    dsimp [u]
    ring
  · apply (ZMod.natCast_eq_natCast_iff' _ _ d).mp
    change ((n + 6 : ℕ) : ZMod d) = ((a.val + (u + 6 - a).val : ℕ) : ZMod d)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    dsimp [u]
    ring

private theorem compatible_of_projections {d : ℕ} (hd : 0 < d) {A B : Fin d}
    (h : ∀ p ∈ d.primeFactors, ∃ a b : ℕ, A.val ≡ a [MOD p] ∧ B.val ≡ b [MOD p] ∧
      (a * (a + 2) * b * (b + 2)).Coprime p) : Compatible A B := by
  by_contra hf
  obtain ⟨p, hp, hprod, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hf
  obtain ⟨a, b, ha, hb, hc⟩ := h p (hp.mem_primeFactors hpd hd.ne')
  have hcong := (((ha.mul (ha.add_right 2)).mul hb).mul (hb.add_right 2))
  have hzero := hcong.symm.trans (Nat.modEq_zero_iff_dvd.mpr hprod)
  exact (hp.coprime_iff_not_dvd.mp hc.symm) (Nat.modEq_zero_iff_dvd.mp hzero)

theorem local_coprime_thirty (d n : ℕ) (hd : 0 < d) (h30 : d.Coprime 30) : LocalRows d n := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  have hloc : ∀ p ∈ d.primeFactors, ∃ a b c : ℕ,
      (a * (a + 2) * b * (b + 2)).Coprime p ∧ (a * (a + 2) * c * (c + 2)).Coprime p ∧
      n ≡ a + b [MOD p] ∧ n + 6 ≡ a + c [MOD p] := by
    intro p hmem
    have hp := Nat.prime_of_mem_primeFactors hmem
    have h7 : 7 ≤ p := by
      by_contra! hsmall
      have hdiv : p ∣ 30 := by
        interval_cases p <;> first | decide | norm_num at hp
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, Nat.dvd_of_mem_primeFactors hmem, hdiv⟩) h30
    obtain ⟨a, b, c, hab, hac, hsum, hsum'⟩ := local_prime p n hp h7
    exact ⟨a, b, c, hab, hac, hsum, hsum'⟩
  choose a b c hab hac hsum hsum' using hloc
  let f (p : ℕ) := if hmem : p ∈ d.primeFactors then a p hmem else 0
  let K := Nat.chineseRemainderOfFinset f id d.primeFactors
    (fun p hmem => (Nat.prime_of_mem_primeFactors hmem).ne_zero)
    (fun p hp q hq hne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  let A : Fin d := ⟨K.val % d, Nat.mod_lt _ hd⟩
  have hA (p : ℕ) (hp : p ∈ d.primeFactors) : A.val ≡ a p hp [MOD p] := by
    have hproj : K.val ≡ a p hp [MOD p] := by
      have hk := K.property p hp
      change K.val ≡ f p [MOD p] at hk
      simpa only [f, dite_eq_left hp] using hk
    exact ((Nat.mod_modEq K.val d).of_dvd (Nat.dvd_of_mem_primeFactors hp)).trans hproj
  have completeRow (t : ℕ) : ∃ B : Fin d, t ≡ A.val + B.val [MOD d] := by
    let z : ZMod d := (t : ZMod d) - (A.val : ZMod d)
    refine ⟨representative z, (ZMod.natCast_eq_natCast_iff' _ _ d).mp ?_⟩
    change (t : ZMod d) = ((A.val + z.val : ℕ) : ZMod d)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    dsimp [z]
    ring
  obtain ⟨B, hAB⟩ := completeRow n
  obtain ⟨C, hAC⟩ := completeRow (n + 6)
  refine ⟨A, B, C, ?_, ?_, hAB, hAC⟩
  · apply compatible_of_projections hd
    intro p hp
    have heq := ((hAB.of_dvd (Nat.dvd_of_mem_primeFactors hp)).symm.trans (hsum p hp))
    exact ⟨a p hp, b p hp, hA p hp, (hA p hp).add_left_cancel heq, hab p hp⟩
  · apply compatible_of_projections hd
    intro p hp
    have heq := ((hAC.of_dvd (Nat.dvd_of_mem_primeFactors hp)).symm.trans (hsum' p hp))
    exact ⟨a p hp, c p hp, hA p hp, (hA p hp).add_left_cancel heq, hac p hp⟩

end ChenResidueTransfer

namespace ChenAllResidueRows

open Finset

def stripFive (t : ℕ) : ℕ := if 5 ∣ t then t / 5 else t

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

end ChenAllResidueRows

namespace ChenPowerRows

open Finset Filter ChenSquareSample
open scoped Classical Topology

open private ChenPrescribedProgressions.box_exceptions_mod from
  Conjectures.Goldbach.ChenPrescribedProgressions

def window (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4)

def admissible (d n a b : ℕ) : Prop :=
  a < d ∧ b < d ∧ Nat.Coprime (a * (a + 2) * b * (b + 2)) d ∧ n % d = (a + b) % d

def represents (d n a b : ℕ) : Prop :=
  ∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p + q = n ∧ p % d = a ∧ q % d = b

noncomputable def badTargets (X d : ℕ) : Finset ℕ :=
  (window X).filter (fun n => ∃ a b, admissible d n a b ∧ ¬ represents d n a b)

theorem represents_of_not_mem_badTargets {X d n a b : ℕ} (hn : n ∈ window X)
    (hGood : n ∉ badTargets X d) (hRow : admissible d n a b) : represents d n a b := by
  by_contra h
  exact hGood (mem_filter.mpr ⟨hn, a, b, hRow, h⟩)

private def scale (X : ℕ) : ℕ := 3 * X / 5

private noncomputable def rows (d : ℕ) : Finset (ℕ × ℕ) :=
  ((range d) ×ˢ (range d)).filter (fun ab =>
    Nat.Coprime (ab.1 * (ab.1 + 2) * ab.2 * (ab.2 + 2)) d)

private noncomputable def boxBad (N d a b : ℕ) : Finset ℕ :=
  (range (4 * N + 1)).filter (fun n =>
    5 * (2 * N) ≤ 4 * n ∧ 4 * n ≤ 7 * (2 * N) ∧
    n % 6 = 4 ∧ n % d = (a + b) % d ∧ ¬ represents d n a b)

private theorem window_in_box {X n : ℕ} (hX : 120 ≤ X) (hn : n ∈ window X) :
    n ∈ range (4 * scale X + 1) ∧ 5 * (2 * scale X) ≤ 4 * n ∧
      4 * n ≤ 7 * (2 * scale X) ∧ n % 6 = 4 := by
  obtain ⟨hI, hSix⟩ := mem_filter.mp hn
  obtain ⟨hLo, hHi⟩ := mem_Icc.mp hI
  unfold scale
  exact ⟨mem_range.mpr (by omega), by omega, by omega, hSix⟩

private theorem badTargets_subset_boxes {X : ℕ} (hX : 120 ≤ X) (d : ℕ) :
    badTargets X d ⊆ (rows d).biUnion (fun ab => boxBad (scale X) d ab.1 ab.2) := by
  intro n hn
  obtain ⟨hWin, a, b, hRow, hMissing⟩ := mem_filter.mp hn
  obtain ⟨ha, hb, hcop, hsum⟩ := hRow
  obtain ⟨hRange, hLo, hHi, hSix⟩ := window_in_box hX hWin
  refine mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ha, mem_range.mpr hb⟩, hcop⟩
  · exact mem_filter.mpr ⟨hRange, hLo, hHi, hSix, hsum, hMissing⟩

private theorem rows_card_bound (d : ℕ) : ((rows d).card : ℝ) ≤ (d : ℝ) ^ 2 := by
  have h := card_le_card (filter_subset
    (fun ab : ℕ × ℕ => Nat.Coprime (ab.1 * (ab.1 + 2) * ab.2 * (ab.2 + 2)) d)
    ((range d) ×ˢ (range d)))
  rw [card_product, card_range] at h
  rw [sq, ← Nat.cast_mul]
  exact_mod_cast h

private theorem badTargets_card_of_rows {X d : ℕ} {K : ℝ} (hX : 120 ≤ X) (hK : 0 ≤ K)
    (hSingle : ∀ a b : ℕ, a < d → b < d →
      Nat.Coprime (a * (a + 2) * b * (b + 2)) d → ((boxBad (scale X) d a b).card : ℝ) ≤ K) :
    ((badTargets X d).card : ℝ) ≤ (d : ℝ) ^ 2 * K := by
  have hCover := (card_le_card (badTargets_subset_boxes hX d)).trans card_biUnion_le
  calc
    _ ≤ ∑ ab ∈ rows d, ((boxBad (scale X) d ab.1 ab.2).card : ℝ) := by exact_mod_cast hCover
    _ ≤ ∑ _ab ∈ rows d, K := by
      apply sum_le_sum
      intro ab hab
      obtain ⟨hPair, hcop⟩ := mem_filter.mp hab
      obtain ⟨ha, hb⟩ := mem_product.mp hPair
      exact hSingle _ _ (mem_range.mp ha) (mem_range.mp hb) hcop
    _ = ((rows d).card : ℝ) * K := by simp
    _ ≤ (d : ℝ) ^ 2 * K := mul_le_mul_of_nonneg_right (rows_card_bound d) hK

private theorem scale_tendsto : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2 * b + 5)] with X hX
  unfold scale
  omega

private theorem polynomial_rows_fit {X d : ℕ} {θ : ℝ} (hX : 120 ≤ X)
    (hθ : θ ≤ 1 / 64) (hd : (d : ℝ) ≤ (X : ℝ) ^ θ) :
    (d : ℝ) ≤ (scale X : ℝ) ^ (1 / 32 : ℝ) := by
  have h1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hX3N : X ≤ 3 * scale X := by unfold scale; omega
  have h3N : 3 ≤ scale X := by unfold scale; omega
  have hXNN : X ≤ scale X ^ 2 :=
    hX3N.trans (by simpa only [pow_two] using Nat.mul_le_mul_right (scale X) h3N)
  calc
    (d : ℝ) ≤ (X : ℝ) ^ θ := hd
    _ ≤ (X : ℝ) ^ (1 / 64 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hθ
    _ ≤ ((scale X : ℝ) ^ 2) ^ (1 / 64 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hXNN) (by norm_num)
    _ = (scale X : ℝ) ^ (1 / 32 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (scale X))]
      norm_num

private theorem eventually_row_bound :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ᶠ X : ℕ in atTop,
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ (1 / 64 : ℝ) →
        ((badTargets X d).card : ℝ) ≤ 4 * (d : ℝ) ^ 4 * (X : ℝ) ^ (1 - 3 * κ / 2) := by
  obtain ⟨κ, hκ, hκMax, hBox⟩ := ChenPrescribedProgressions.box_exceptions_mod
  refine ⟨κ, hκ, hκMax, ?_⟩
  filter_upwards [eventually_ge_atTop (120 : ℕ), scale_tendsto.eventually hBox] with X hX hBoxes
  intro d hd hdX
  have hdN := polynomial_rows_fit hX le_rfl hdX
  have hNX : (scale X : ℝ) ≤ X := by exact_mod_cast (show scale X ≤ X by unfold scale; omega)
  have hPow : (scale X : ℝ) ^ (1 - 3 * κ / 2) ≤ (X : ℝ) ^ (1 - 3 * κ / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by linarith)
  calc
    _ ≤ (d : ℝ) ^ 2 * (4 * (d : ℝ) ^ 2 * (X : ℝ) ^ (1 - 3 * κ / 2)) := by
      apply badTargets_card_of_rows hX (by positivity)
      intro a b ha hb hcop
      have hBoxRow : ((boxBad (scale X) d a b).card : ℝ) ≤
          4 * (d : ℝ) ^ 2 * (scale X : ℝ) ^ (1 - 3 * κ / 2) :=
        hBoxes d a b hd hdN ha hb hcop
      exact hBoxRow.trans (mul_le_mul_of_nonneg_left hPow (by positivity))
    _ = _ := by ring

private theorem card_bound_absorb {X d : ℕ} {κ θ : ℝ} (hX : 1 ≤ X)
    (hθ : 0 < θ) (hθκ : θ ≤ κ / 16)
    (hd : (d : ℝ) ≤ (X : ℝ) ^ θ) :
    4 * (d : ℝ) ^ 4 * (X : ℝ) ^ (1 - 3 * κ / 2) ≤
      4 * (X : ℝ) ^ (1 - κ - θ) := by
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
  have hPower := pow_le_pow_left₀ (Nat.cast_nonneg d) hd 4
  calc
    _ ≤ 4 * (((X : ℝ) ^ θ) ^ 4) * (X : ℝ) ^ (1 - 3 * κ / 2) := by
      gcongr
    _ = 4 * (X : ℝ) ^ (θ * 4 + (1 - 3 * κ / 2)) := by
      rw [← Real.rpow_mul_natCast hx.le, mul_assoc, Real.rpow_add hx]
      norm_num
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)

/-- At each sufficiently large scale, one power-saving exceptional set suffices
    for all admissible rows of each individual polynomially bounded modulus. -/
theorem eventually_bad_targets_power :
    ∃ θ δ : ℝ, 0 < θ ∧ 0 < δ ∧ δ < 1 ∧ ∀ᶠ X : ℕ in atTop,
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ θ →
        ((badTargets X d).card : ℝ) ≤ 4 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, hκ, hκMax, hRaw⟩ := eventually_row_bound
  let θ := min (κ / 16) (1 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  refine ⟨θ, κ, hθ, hκ, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hRaw] with X hX hRows
  intro d hd hdX
  have hx : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
  have hdRaw := hdX.trans (Real.rpow_le_rpow_of_exponent_le hx (min_le_right _ _))
  calc
    _ ≤ 4 * (d : ℝ) ^ 4 * (X : ℝ) ^ (1 - 3 * κ / 2) := hRows d hd hdRaw
    _ ≤ 4 * (X : ℝ) ^ (1 - κ - θ) := card_bound_absorb hX hθ (min_le_left _ _) hdX
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)

/-- The same small exceptional set can in fact be chosen for all such moduli
    simultaneously, so the modulus and the row may both depend on the target. -/
theorem eventually_shared_bad_targets_power :
    ∃ θ δ : ℝ, 0 < θ ∧ 0 < δ ∧ δ < 1 ∧ ∀ᶠ X : ℕ in atTop,
      ∃ B : Finset ℕ, ((B.card : ℝ)) ≤ 4 * (X : ℝ) ^ (1 - δ) ∧
        ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ θ → badTargets X d ⊆ B := by
  obtain ⟨κ, hκ, hκMax, hRaw⟩ := eventually_row_bound
  let θ := min (κ / 16) (1 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  refine ⟨θ, κ, hθ, hκ, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hRaw] with X hX hRows
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr hX
  have hx : 0 < (X : ℝ) := zero_lt_one.trans_le hx1
  let K := ⌊(X : ℝ) ^ θ⌋₊
  have hK : (K : ℝ) ≤ (X : ℝ) ^ θ := Nat.floor_le (by positivity)
  let D := Ioc 0 K
  let B := D.biUnion (badTargets X)
  refine ⟨B, ?_, ?_⟩
  · have hCover : (B.card : ℝ) ≤ ∑ d ∈ D, ((badTargets X d).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := D) (t := badTargets X))
    have hD : D.card = K := by simp [D]
    calc
      _ ≤ ∑ d ∈ D, ((badTargets X d).card : ℝ) := hCover
      _ ≤ ∑ _d ∈ D, 4 * (X : ℝ) ^ (1 - κ - θ) := by
        apply sum_le_sum
        intro d hmem
        obtain ⟨hPos, hdk⟩ := mem_Ioc.mp hmem
        have hdX : (d : ℝ) ≤ (X : ℝ) ^ θ := (Nat.cast_le.mpr hdk).trans hK
        have hdRaw := hdX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (min_le_right _ _))
        exact (hRows d hPos hdRaw).trans (card_bound_absorb hX hθ (min_le_left _ _) hdX)
      _ = (K : ℝ) * (4 * (X : ℝ) ^ (1 - κ - θ)) := by simp [hD]
      _ ≤ (X : ℝ) ^ θ * (4 * (X : ℝ) ^ (1 - κ - θ)) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hx]
        congr 2
        ring
  · intro d hd hdX n hn
    apply mem_biUnion.mpr
    refine ⟨d, mem_Ioc.mpr ⟨hd, ?_⟩, hn⟩
    exact Nat.le_floor hdX


end ChenPowerRows

namespace ChenNearRightRows

open Finset ChenResidueTransfer ChenAllResidueRows
open scoped Classical

private def smallRight (i : ℕ) := if i % 5 = 1 ∨ i % 5 = 4 then 47 else 11
private def smallLeft (i : ℕ) := (i + 150 - smallRight i) % 150

private theorem small_table : ∀ i : Fin 150, i.val % 6 = 4 →
    let a := smallLeft i.val
    let b := smallRight i.val
    i.val = (a + b) % 150 ∧ (a * (a + 2) * b * (b + 2)).Coprime 150 ∧
    (b + 6).Coprime 150 ∧ b % 6 = 5 ∧ (b + 8) % 25 ≠ 0 := by
  decide +kernel

private theorem four_congruent {d p q a b : ℕ} (hP : p ≡ a [MOD d]) (hQ : q ≡ b [MOD d]) :
    p * (p + 2) * q * (q + 2) ≡ a * (a + 2) * b * (b + 2) [MOD d] :=
  (((hP.mul (hP.add_right 2)).mul hQ).mul (hQ.add_right 2))

/-- The modulus is common to all targets, while the selected admissible row may depend on n. -/
theorem rows_for_true_pair (m : ℕ) (hm : 0 < m) :
    ∃ D : ℕ, 0 < D ∧ 2 ∣ D ∧ D ≤ 150 * m ∧ ∀ n : ℕ, n % 6 = 4 → ∃ a b : Fin D,
      Compatible a b ∧ n % D = (a.val + b.val) % D ∧
      ∀ q : ℕ, q % D = b.val → q % 6 = 5 ∧ (q + 6).Coprime m ∧ (stripFive (q + 8)).Coprime m := by
  classical
  let S := m.primeFactors.filter (fun p => ¬ p ∣ 30)
  let d := ∏ p ∈ S, p
  have hdvd : d ∣ m :=
    (prod_dvd_prod_of_subset S m.primeFactors id (filter_subset ..)).trans (Nat.prod_primeFactors_dvd m)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm
  have hcop : d.Coprime 30 := Nat.Coprime.prod_left fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2
  have h150 : Nat.Coprime 150 d := (hcop.mul_right (Nat.Coprime.of_dvd_right (by decide : 5 ∣ 30) hcop)).symm
  have transfer {t : ℕ} (h₃₀ : t.Coprime 30) (hD : t.Coprime d) : t.Coprime m := by
    apply Nat.coprime_of_dvd
    intro p hp hpt hpm
    by_cases hr : p ∣ 30
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpt, hr⟩) h₃₀
    · have hMem : p ∈ S := mem_filter.mpr ⟨hp.mem_primeFactors hpm hm.ne', hr⟩
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpt, dvd_prod_of_mem id hMem⟩) hD
  refine ⟨150 * d, Nat.mul_pos (by decide) hd,
    dvd_mul_of_dvd_left (by decide : 2 ∣ 150) d,
    Nat.mul_le_mul_left _ (Nat.le_of_dvd hm hdvd), ?_⟩
  intro n hn
  let i : Fin 150 := ⟨n % 150, Nat.mod_lt _ (by decide)⟩
  have hi : i.val % 6 = 4 := by dsimp [i]; omega
  obtain ⟨hsum₀, hc₀, hc₆, hr₆, hr₂₅⟩ := small_table i hi
  let u := smallLeft i.val
  let v := smallRight i.val
  obtain ⟨a, b, c, hab, hac, hsum, hsum'⟩ := local_coprime_thirty d n hd hcop
  have hb₆ : b.val + 6 ≡ c.val [MOD d] := by
    have he := ((show n ≡ a.val + b.val [MOD d] from hsum).add_right 6).symm.trans
      (show n + 6 ≡ a.val + c.val [MOD d] from hsum')
    exact Nat.ModEq.add_left_cancel' a.val
      (show a.val + (b.val + 6) ≡ a.val + c.val [MOD d] by simpa only [Nat.add_assoc] using he)
  let P := Nat.chineseRemainder h150 u a.val
  let Q := Nat.chineseRemainder h150 v b.val
  have hP := Nat.chineseRemainder_lt_mul h150 u a.val (by decide) hd.ne'
  have hQ := Nat.chineseRemainder_lt_mul h150 v b.val (by decide) hd.ne'
  refine ⟨⟨P.val, hP⟩, ⟨Q.val, hQ⟩, ?_, ?_, ?_⟩
  · exact (ChenAllResidueRows.coprime_of_congruent (four_congruent P.property.1 Q.property.1) hc₀).mul_right
      (ChenAllResidueRows.coprime_of_congruent (four_congruent P.property.2 Q.property.2) hab)
  · apply (Nat.modEq_and_modEq_iff_modEq_mul h150).mp
    exact ⟨(show n ≡ u + v [MOD 150] from hsum₀).trans (P.property.1.add Q.property.1).symm,
      (show n ≡ a.val + b.val [MOD d] from hsum).trans (P.property.2.add Q.property.2).symm⟩
  · intro q hq
    have hrow : q ≡ Q.val [MOD 150 * d] := hq.trans (Nat.mod_eq_of_lt hQ).symm
    have hsmall := (hrow.of_dvd (dvd_mul_right 150 d)).trans Q.property.1
    have hbig := (hrow.of_dvd (dvd_mul_left d 150)).trans Q.property.2
    have hRight := (hbig.add_right 6).trans hb₆
    simp only [Compatible, Nat.coprime_mul_iff_left] at hac
    have hC₆ := ChenAllResidueRows.coprime_of_congruent hRight hac.1.2
    have hC₈ := ChenAllResidueRows.coprime_of_congruent (hRight.add_right 2) hac.2
    have hSix : q % 6 = v % 6 := hsmall.of_dvd (by decide : 6 ∣ 150)
    have hTwentyFive : (q + 8) % 25 = (v + 8) % 25 :=
      (hsmall.add_right 8).of_dvd (by decide : 25 ∣ 150)
    have h₆ : (q + 6).Coprime 30 := Nat.Coprime.of_dvd_right (by decide : 30 ∣ 150)
      (ChenAllResidueRows.coprime_of_congruent (hsmall.add_right 6) hc₆)
    have h₈ := ChenAllResidueRows.stripped_small (t := q + 8)
      (by change v % 6 = 5 at hr₆; omega) (hTwentyFive ▸ hr₂₅)
    exact ⟨hSix.trans hr₆, transfer h₆ hC₆, transfer h₈
      (Nat.Coprime.of_dvd_left (ChenAllResidueRows.strip_dvd (q + 8)) hC₈)⟩

noncomputable def sieveCut (c : ℝ) (X : ℕ) : ℕ := ⌊c * Real.log (X : ℝ)⌋₊

theorem primorial_fits {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in Filter.atTop,
      150 * (primorial (sieveCut c X) : ℝ) ≤ (X : ℝ) ^ θ := by
  let c := (θ / 2) / Real.log 4
  have hLog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc : 0 < c := div_pos (half_pos hθ) hLog4
  refine ⟨c, hc, ?_⟩
  have hPow := (tendsto_rpow_atTop (half_pos hθ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hPow.eventually_ge_atTop 150] with X hX hr
  change 150 ≤ (X : ℝ) ^ (θ / 2) at hr
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  let z := sieveCut c X
  have hz : (z : ℝ) ≤ c * Real.log (X : ℝ) :=
    Nat.floor_le (mul_nonneg hc.le (Real.log_natCast_nonneg _))
  have hD : (primorial z : ℝ) ≤ (4 : ℝ) ^ z := by exact_mod_cast primorial_le_four_pow z
  have hEq : (4 : ℝ) ^ (c * Real.log (X : ℝ)) = (X : ℝ) ^ (θ / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hx]
    congr 1
    dsimp [c]
    field_simp [hLog4.ne']
  have hCut : (primorial z : ℝ) ≤ (X : ℝ) ^ (θ / 2) :=
    hD.trans (((Real.rpow_natCast (4 : ℝ) z).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hz)).trans_eq hEq)
  have hBoth := mul_le_mul hr hCut (Nat.cast_nonneg (primorial z)) (Real.rpow_nonneg hx.le _)
  exact hBoth.trans_eq (by rw [← Real.rpow_add hx, add_halves])

def NearPair (z n : ℕ) : Prop :=
  ∃ p q : ℕ, Chen p ∧ Chen q ∧ p + q = n ∧ q % 6 = 5 ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ stripFive (q + 8)

theorem avoids_prime_cut {z t : ℕ} (hc : t.Coprime (primorial z)) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hRange : ℓ ≤ z) : ¬ ℓ ∣ t := by
  intro hd
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨ℓ, hℓ, hd, hℓ.dvd_primorial_iff.mpr hRange⟩) hc

end ChenNearRightRows

namespace ChenNearRightWindow

open Finset Filter ChenNearRightRows
open scoped Classical

theorem near_pair_exception_power :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc (X + X / 2 + 1) (2 * X)).filter fun n =>
        n % 6 = 4 ∧ ¬ NearPair (sieveCut c X) n).card : ℝ) ≤ 4 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨θ, δ, hθ, hδ, hδ₁, hBox⟩ := ChenPowerRows.eventually_bad_targets_power
  obtain ⟨c, hc, hCut⟩ := primorial_fits hθ
  refine ⟨c, δ, hc, hδ, hδ₁, eventually_atTop.mp ?_⟩
  filter_upwards [hBox, hCut] with X hRows hModuli
  let z := sieveCut c X
  obtain ⟨D, hD, _, hDsize, hSelect⟩ := rows_for_true_pair (primorial z) (primorial_pos z)
  have hRange : (D : ℝ) ≤ (X : ℝ) ^ θ :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast hDsize).trans hModuli
  have hSub : (Icc (X + X / 2 + 1) (2 * X)).filter (fun n =>
      n % 6 = 4 ∧ ¬ NearPair z n) ⊆ ChenPowerRows.badTargets X D := by
    intro n hn
    obtain ⟨hI, hSix, hNo⟩ := mem_filter.mp hn
    by_contra hGood
    obtain ⟨a, b, hCompat, hSum, hEnd⟩ := hSelect n hSix
    have hRow : ChenPowerRows.admissible D n a.val b.val := ⟨a.isLt, b.isLt, hCompat, hSum⟩
    have hWin : n ∈ ChenPowerRows.window X := mem_filter.mpr ⟨hI, hSix⟩
    obtain ⟨p, q, hp, hq, hPQ, _, hqb⟩ := ChenPowerRows.represents_of_not_mem_badTargets hWin hGood hRow
    obtain ⟨hq₆, hRight, hShift⟩ := hEnd q hqb
    exact hNo ⟨p, q, hp, hq, hPQ, hq₆, fun ℓ hℓ hRange =>
      ⟨avoids_prime_cut hRight hℓ hRange, avoids_prime_cut hShift hℓ hRange⟩⟩
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans (hRows D hD hRange)

end ChenNearRightWindow

namespace ChenNearRightMultiplicity

open Finset Filter ChenNearRightRows ChenAllResidueRows ChenResidueTransfer
open scoped Classical

noncomputable def nearEndpoints (z n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter fun q => Chen (n - q) ∧ Chen q ∧ q % 6 = 5 ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ stripFive (q + 8)

private theorem many_of_good_rows {D k n z X : ℕ} (hd : 0 < D) (hEven : 2 ∣ D)
    {a b : Fin D} (hCompat : Compatible a b) (hSum : n % D = (a.val + b.val) % D)
    (hEnd : ∀ q : ℕ, q % D = b.val → q % 6 = 5 ∧
      (q + 6).Coprime (primorial z) ∧ (stripFive (q + 8)).Coprime (primorial z))
    (hn : n ∈ ChenPowerRows.window X) (hGood : n ∉ ChenPowerRows.badTargets X (D * 2 ^ k)) :
    2 ^ k ≤ (nearEndpoints z n).card := by
  let R := 2 ^ k
  let M := D * R
  have hM : 0 < M := Nat.mul_pos hd (pow_pos (by decide) k)
  have hDM : D ∣ M := dvd_mul_right D R
  let addr := fun j : ℕ => D * j + b.val
  have hInj : StrictMono addr := fun i j h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hd) _
  have hEach (j : ℕ) (hj : j ∈ range R) : ∃ q ∈ nearEndpoints z n, q % M = addr j := by
    let B := addr j
    let A := (n + M - B) % M
    have hBM : B < M := by
      calc
        B < D * j + D := Nat.add_lt_add_left b.isLt _
        _ = D * (j + 1) := (Nat.mul_succ _ _).symm
        _ ≤ M := Nat.mul_le_mul_left _ (mem_range.mp hj)
    have hBd : B ≡ b.val [MOD D] := Nat.ModEq.modulus_mul_add
    have hSumM : A + B ≡ n [MOD M] := by
      have he := (Nat.mod_modEq (n + M - B) M).add_right B
      rw [Nat.sub_add_cancel (by omega : B ≤ n + M)] at he
      exact he.trans (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm
    have hAd : A ≡ a.val [MOD D] := hBd.add_right_cancel
      ((hSumM.of_dvd hDM).trans (show n ≡ a.val + b.val [MOD D] from hSum))
    have hCd := ChenAllResidueRows.coprime_of_congruent (ChenNearRightRows.four_congruent hAd hBd) hCompat
    have hCm : (A * (A + 2) * B * (B + 2)).Coprime M :=
      hCd.mul_right ((Nat.Coprime.of_dvd_right hEven hCd).pow_right k)
    have hRow : ChenPowerRows.admissible M n A B :=
      ⟨Nat.mod_lt _ hM, hBM, hCm, hSumM.symm⟩
    obtain ⟨p, q, hp, hq, hPQ, _, hqB⟩ := ChenPowerRows.represents_of_not_mem_badTargets hn hGood hRow
    have hqM : q ≡ B [MOD M] := hqB.trans (Nat.mod_eq_of_lt hBM).symm
    have hqD := (hqM.of_dvd hDM).trans hBd
    obtain ⟨hsix, hR, hS⟩ := hEnd q
      ((show q % D = b.val % D from hqD).trans (Nat.mod_eq_of_lt b.isLt))
    refine ⟨q, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, hq, hsix, ?_⟩, hqB⟩
    · rw [show n - q = p by omega]
      exact ⟨hp.1, hp.2⟩
    · exact fun ℓ hℓ hZ => ⟨avoids_prime_cut hR hℓ hZ, avoids_prime_cut hS hℓ hZ⟩
  have hSub : (range R).image addr ⊆ (nearEndpoints z n).image (fun q => q % M) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨q, hq, hAddr⟩ := hEach j hj
    exact mem_image.mpr ⟨q, hq, hAddr⟩
  have hCard := (card_le_card hSub).trans card_image_le
  simpa only [card_image_of_injective _ hInj.injective, card_range] using hCard

private theorem dyadic_scale {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, ((2 ^ k : ℕ) : ℝ) ≤ x ∧ x / 2 ≤ ((2 ^ k : ℕ) : ℝ) := by
  let y := ⌊x⌋₊
  have hy : 1 ≤ y := Nat.le_floor hx
  let k := Nat.log 2 y
  have h₁ : 2 ^ k ≤ y := Nat.pow_log_le_self 2 (by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
  change y < 2 ^ (k + 1) at h₂
  rw [pow_succ] at h₂
  have h₃ : (y : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) * 2 := by
    exact_mod_cast (show y + 1 ≤ (2 ^ k) * 2 by omega)
  have h₄ : x < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨k, (Nat.cast_le.mpr h₁).trans (Nat.floor_le (zero_le_one.trans hx)), by linarith⟩

theorem many_near_pairs_exception_power :
    ∃ c η δ : ℝ, 0 < c ∧ 0 < η ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 6 = 4 ∧
        ((nearEndpoints (sieveCut c X) n).card : ℝ) < (X : ℝ) ^ η / 2).card : ℝ) ≤
          4 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨θ, δ, hθ, hδ, hδ₁, hBox⟩ := ChenPowerRows.eventually_bad_targets_power
  obtain ⟨c, hc, hCut⟩ := primorial_fits (half_pos hθ)
  refine ⟨c, θ / 2, δ, hc, half_pos hθ, hδ, hδ₁, eventually_atTop.mp ?_⟩
  filter_upwards [hBox, hCut, eventually_ge_atTop (1 : ℕ)] with X hRows hModuli hX
  have hx₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx := zero_lt_one.trans_le hx₁
  obtain ⟨k, hR, hR'⟩ := dyadic_scale (Real.one_le_rpow hx₁ (half_pos hθ).le)
  let z := sieveCut c X
  obtain ⟨D, hD, hEven, hSize, hSelect⟩ := rows_for_true_pair (primorial z) (primorial_pos z)
  let M := D * 2 ^ k
  have hdR : (D : ℝ) ≤ (X : ℝ) ^ (θ / 2) :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast hSize).trans hModuli
  have hRange : (M : ℝ) ≤ (X : ℝ) ^ θ := by
    have hBoth := mul_le_mul hdR hR (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    change ((D * 2 ^ k : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    exact hBoth.trans_eq (by rw [← Real.rpow_add hx, add_halves])
  have hM : 1 ≤ M := Nat.mul_pos hD (pow_pos (by decide) _)
  have hSub : (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
      ((nearEndpoints z n).card : ℝ) < (X : ℝ) ^ (θ / 2) / 2) ⊆ ChenPowerRows.badTargets X M := by
    intro n hn
    obtain ⟨hI, hSix, hFail⟩ := mem_filter.mp hn
    by_contra hGood
    obtain ⟨a, b, hCompat, hSum, hEnd⟩ := hSelect n hSix
    have hWindow : n ∈ ChenPowerRows.window X := mem_filter.mpr ⟨hI, hSix⟩
    have hCount := many_of_good_rows (k := k) hD hEven hCompat hSum hEnd hWindow hGood
    exact (not_lt_of_ge (hR'.trans (Nat.cast_le.mpr hCount))) hFail
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans (hRows M hM hRange)

end ChenNearRightMultiplicity

namespace ChenQuantitativeBox39

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor
open scoped BigOperators Classical

open private ChenPrescribedProgressions.block_saving_mod
  ChenPrescribedProgressions.mask ChenPrescribedProgressions.lower_sieve_pair_asym
  ChenPrescribedProgressions.l2_conv_bound ChenPrescribedProgressions.fourier_mask
  from Conjectures.Goldbach.ChenPrescribedProgressions

/-- Left indices for ordered Chen pairs in the same box with prescribed residues. -/
noncomputable def witnesses (N T d a b : ℕ) : Finset ℕ :=
  (range (T + 1)).filter (fun p =>
    p ∈ Ioc N (2 * N) ∧ T - p ∈ Ioc N (2 * N) ∧
    IsChen p ∧ IsChen (T - p) ∧ p % d = a ∧ (T - p) % d = b)

/-- Targets on one admissible row with fewer than the specified number of pairs. -/
noncomputable def fewTargets (N d a b : ℕ) (ε : ℝ) : Finset ℕ :=
  (range (4 * N + 1)).filter (fun T =>
    5 * (2 * N) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * N) ∧
    T % 6 = 4 ∧ T % d = (a + b) % d ∧
    ((witnesses N T d a b).card : ℝ) < (N : ℝ) ^ (1 - ε) / (2 * (d : ℝ)))

private theorem convolution_le_card
    {N d a b T : ℕ} {ν : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hν : ∀ n, 0 ≤ ν n) (hν_le : ∀ n ∈ Ioc N (2 * N), ν n ≤ M)
    (hν_support : ∀ n, ν n ≠ 0 → n ∈ Ioc N (2 * N) ∧ IsChen n) :
    pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d b ν) ≤
      ((witnesses N T d a b).card : ℝ) * M ^ 2 := by
  unfold pairValue
  calc
    _ ≤ ∑ p ∈ range (T + 1), (if p ∈ witnesses N T d a b then M ^ 2 else 0) := by
      apply sum_le_sum
      intro p hp
      by_cases hpa : ChenPrescribedProgressions.mask d a ν p = 0
      · rw [hpa, zero_mul]
        split_ifs <;> positivity
      by_cases hqb : ChenPrescribedProgressions.mask d b ν (T - p) = 0
      · rw [hqb, mul_zero]
        split_ifs <;> positivity
      have hap : Nat.mod p d = a := by
        by_contra h
        exact hpa (by simp [ChenPrescribedProgressions.mask, h])
      have hbq : Nat.mod (T - p) d = b := by
        by_contra h
        exact hqb (by simp [ChenPrescribedProgressions.mask, h])
      have hpν : ν p ≠ 0 := by
        intro h
        exact hpa (by simp [ChenPrescribedProgressions.mask, h])
      have hqν : ν (T - p) ≠ 0 := by
        intro h
        exact hqb (by simp [ChenPrescribedProgressions.mask, h])
      obtain ⟨hpI, hpC⟩ := hν_support p hpν
      obtain ⟨hqI, hqC⟩ := hν_support (T - p) hqν
      have hw : p ∈ witnesses N T d a b :=
        mem_filter.mpr ⟨hp, hpI, hqI, hpC, hqC, hap, hbq⟩
      simp only [ite_eq_left hw, ChenPrescribedProgressions.mask, ite_eq_left hap, ite_eq_left hbq, pow_two]
      exact mul_le_mul (hν_le p hpI) (hν_le (T - p) hqI) (hν _) hM
    _ = _ := by
      rw [← sum_filter]
      have hfilter : (range (T + 1)).filter (fun p => p ∈ witnesses N T d a b) =
          witnesses N T d a b := by
        ext p
        simp only [mem_filter]
        exact ⟨And.right, fun hp => ⟨(mem_filter.mp hp).1, hp⟩⟩
      rw [hfilter, sum_const, nsmul_eq_mul]

private theorem mask_energy {N d : ℕ} {e : ℝ}
    (r : ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ Ioc N (2 * N), 0 ≤ f n ∧ f n ≤ (N : ℝ) ^ e) :
    (∑ n ∈ Ioc N (2 * N), (ChenPrescribedProgressions.mask d r f n) ^ 2) ≤ (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by
  have hterm (n : ℕ) (hn : n ∈ Ioc N (2 * N)) :
      (ChenPrescribedProgressions.mask d r f n) ^ 2 ≤ ((N : ℝ) ^ e) ^ 2 := by
    unfold ChenPrescribedProgressions.mask
    split_ifs
    · exact pow_le_pow_left₀ (hf n hn).1 (hf n hn).2 2
    · simpa only [zero_pow (by decide : 2 ≠ 0)] using (sq_nonneg ((N : ℝ) ^ e))
  calc
    _ ≤ ∑ _n ∈ Ioc N (2 * N), ((N : ℝ) ^ e) ^ 2 := sum_le_sum hterm
    _ = _ := by
      have hc : (Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
      simp [hc]

set_option maxHeartbeats 800000 in
/-- For every positive exponent loss, the same saving applies to all prescribed
rows at every sufficiently large box scale. The count is unweighted and requires
both Chen primes to lie in `(N, 2N]`. -/
theorem box_few_witnesses :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ d a b : ℕ,
        1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
        Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
        ((fewTargets N d a b ε).card : ℝ) ≤
          16 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
  obtain ⟨κ, hκ, hκquarter, hsave⟩ := ChenPrescribedProgressions.block_saving_mod
  refine ⟨κ, hκ, hκquarter, ?_⟩
  intro ε hε
  let e := min (ε / 3) (κ / 8)
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have heε : 3 * e ≤ ε := by linarith [min_le_left (ε / 3) (κ / 8)]
  have heκ : e ≤ κ / 8 := min_le_right _ _
  filter_upwards [hsave e he, eventually_ge_atTop (2 : ℕ)] with N hN hN2 d a b hd hdN ha hb hcop
  obtain ⟨ν, m, u, v, hpos, htrue, hlower, hout, hin, hF, hmain⟩ := hN
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let I := Ioc N (2 * N)
  let E := fewTargets N d a b ε
  let H := (N : ℝ) ^ (1 - e) / (d : ℝ)
  let M := (N : ℝ) ^ e
  let F := (N : ℝ) ^ (1 - κ)
  let err₁ (T : ℕ) := pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d b ν)
  let err₂ (T : ℕ) := pairValue T (ChenPrescribedProgressions.mask d b u) (ChenPrescribedProgressions.mask d a m)
  have hHpos : 0 < H := div_pos (Real.rpow_pos_of_pos hNpos _) hdpos
  have hMpos : 0 < M := Real.rpow_pos_of_pos hNpos _
  have hFnonneg : 0 ≤ F := Real.rpow_nonneg hNpos.le _
  have hν (n : ℕ) : 0 ≤ ν n := (hpos n).1
  have hm (n : ℕ) : 0 ≤ m n := (hpos n).2.1
  have hsum_le (n : ℕ) (hn : n ∈ I) : ν n + m n ≤ M := by
    exact le_trans (le_abs_self _) (hin n hn).2
  have hν_in (n : ℕ) (hn : n ∈ I) : 0 ≤ ν n ∧ ν n ≤ M :=
    ⟨hν n, (le_add_of_nonneg_right (hm n)).trans (hsum_le n hn)⟩
  have hm_in (n : ℕ) (hn : n ∈ I) : 0 ≤ m n ∧ m n ≤ M :=
    ⟨hm n, (le_add_of_nonneg_left (hν n)).trans (hsum_le n hn)⟩
  have hν_supp (n : ℕ) (hn : ν n ≠ 0) : n ∈ I ∧ IsChen n := by
    exact ⟨by by_contra h; exact hn (hout n h).2.1, (htrue n hn).2⟩
  have hcutoff : (N : ℝ) ^ (1 - ε) / (2 * (d : ℝ)) * M ^ 2 ≤ H / 2 := by
    have hpow : (N : ℝ) ^ (1 - ε) * M ^ 2 ≤ (N : ℝ) ^ (1 - e) := by
      dsimp only [M]
      rw [← Real.rpow_mul_natCast hNpos.le, ← Real.rpow_add hNpos]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      push_cast
      linarith
    simpa only [div_mul_eq_mul_div, div_div, mul_comm (d : ℝ) 2, H] using
      div_le_div_of_nonneg_right hpow (show 0 ≤ 2 * (d : ℝ) by positivity)
  have hpoint (T : ℕ) (hT : T ∈ E) : (H / 2) ^ 2 ≤ 2 * err₁ T ^ 2 + 2 * err₂ T ^ 2 := by
    obtain ⟨h1, h2, h6, hdT, hsmall⟩ := (mem_filter.mp hT).2
    have hsmallMass : pairValue T (ChenPrescribedProgressions.mask d a ν) (ChenPrescribedProgressions.mask d b ν) ≤ H / 2 := by
      refine (convolution_le_card hMpos.le hν (fun n hn => (hν_in n hn).2) hν_supp).trans ?_
      exact (mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg M)).trans hcutoff
    have hpair := ChenPrescribedProgressions.lower_sieve_pair_asym T d a b ν m u v hν hm hlower
    have hmainT := hmain d a b T hd hdN ha hb hcop h1 h2 h6 hdT
    have hsub : H / 2 ≤ -err₁ T - err₂ T := by
      dsimp only [H, err₁, err₂]
      dsimp only [H] at hsmallMass
      linarith only [hsmallMass, hpair, hmainT]
    have habs : H / 2 ≤ |err₁ T| + |err₂ T| := by
      linarith only [hsub, neg_le_abs (err₁ T), neg_le_abs (err₂ T)]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ H / 2) habs 2
    refine hsq.trans ?_
    nlinarith only [sq_nonneg (|err₁ T| - |err₂ T|), sq_abs (err₁ T), sq_abs (err₂ T)]
  have hsum : (H / 2) ^ 2 * (E.card : ℝ) ≤
      2 * (∑ T ∈ range (4 * N + 1), err₁ T ^ 2) +
      2 * (∑ T ∈ range (4 * N + 1), err₂ T ^ 2) := by
    have hE : E ⊆ range (4 * N + 1) := filter_subset _ _
    calc
      _ = ∑ _T ∈ E, (H / 2) ^ 2 := by simp [mul_comm]
      _ ≤ ∑ T ∈ E, (2 * err₁ T ^ 2 + 2 * err₂ T ^ 2) := sum_le_sum hpoint
      _ = 2 * (∑ T ∈ E, err₁ T ^ 2) + 2 * (∑ T ∈ E, err₂ T ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE
          (fun _ _ _ => sq_nonneg _)) (by norm_num))
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE
          (fun _ _ _ => sq_nonneg _)) (by norm_num))
  have hmask_out (r : ℕ) (f : ℕ → ℝ) (hf : ∀ n, n ∉ I → f n = 0) (n : ℕ) (hn : n ∉ I) :
      ChenPrescribedProgressions.mask d r f n = 0 := by
    simp [ChenPrescribedProgressions.mask, hf n hn]
  have hl2a := ChenPrescribedProgressions.l2_conv_bound N (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d b ν) hFnonneg
    (hmask_out a u (fun n hn => (hout n hn).1))
    (hmask_out b ν (fun n hn => (hout n hn).2.1))
    (ChenPrescribedProgressions.fourier_mask hd ha hF)
  have hl2b := ChenPrescribedProgressions.l2_conv_bound N (ChenPrescribedProgressions.mask d b u) (ChenPrescribedProgressions.mask d a m) hFnonneg
    (hmask_out b u (fun n hn => (hout n hn).1))
    (hmask_out a m (fun n hn => (hout n hn).2.2))
    (ChenPrescribedProgressions.fourier_mask hd hb hF)
  have henergy₁ : (∑ T ∈ range (4 * N + 1), err₁ T ^ 2) ≤ F ^ 2 * ((N : ℝ) * M ^ 2) :=
    hl2a.trans (mul_le_mul_of_nonneg_left (mask_energy (d := d) b ν hν_in) (sq_nonneg _))
  have henergy₂ : (∑ T ∈ range (4 * N + 1), err₂ T ^ 2) ≤ F ^ 2 * ((N : ℝ) * M ^ 2) :=
    hl2b.trans (mul_le_mul_of_nonneg_left (mask_energy (d := d) a m hm_in) (sq_nonneg _))
  have htotal : (H / 2) ^ 2 * (E.card : ℝ) ≤ 4 * (F ^ 2 * ((N : ℝ) * M ^ 2)) := by
    linarith only [hsum, henergy₁, henergy₂]
  have hexp : F ^ 2 * ((N : ℝ) * M ^ 2) ≤
      ((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
    dsimp only [F, M]
    have hpow1 : (N : ℝ) ^ (1 : ℝ) = (N : ℝ) := Real.rpow_one _
    calc
      _ = (N : ℝ) ^ ((1 - κ) * (2 : ℕ) + (1 + e * (2 : ℕ))) := by
        rw [Real.rpow_add hNpos, Real.rpow_add hNpos, hpow1]
        rw [Real.rpow_mul_natCast hNpos.le, Real.rpow_mul_natCast hNpos.le]
      _ ≤ (N : ℝ) ^ ((1 - e) * (2 : ℕ) + (1 - 3 * κ / 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le hN1
        push_cast
        linarith only [heκ]
      _ = _ := by rw [Real.rpow_add hNpos, Real.rpow_mul_natCast hNpos.le]
  change (E.card : ℝ) ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (half_pos hHpos))
  calc
    _ ≤ 4 * (F ^ 2 * ((N : ℝ) * M ^ 2)) := htotal
    _ ≤ 4 * (((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) :=
      mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = (H / 2) ^ 2 * (16 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) := by
      dsimp only [H]
      field_simp
      ring


end ChenQuantitativeBox39

namespace ChenNearRightAbundance

open Finset Filter ChenNearRightRows ChenNearRightMultiplicity
open ChenQuantitativeBox39
open scoped Classical

private theorem scale_threshold {X d : ℕ} {ε e θ : ℝ} (hX : 120 ≤ X) (hd : 1 ≤ d)
    (he : 0 ≤ e) (he₁ : e ≤ 1) (hθ : e + θ ≤ ε / 2)
    (hdX : (d : ℝ) ≤ (X : ℝ) ^ θ) (hLarge : 6 ≤ (X : ℝ) ^ (ε / 2)) :
    (X : ℝ) ^ (1 - ε) ≤ (ChenPowerRows.scale X : ℝ) ^ (1 - e) / (2 * (d : ℝ)) := by
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hXN : (X : ℝ) ≤ 3 * (ChenPowerRows.scale X : ℝ) := by
    exact_mod_cast (show X ≤ 3 * ChenPowerRows.scale X by unfold ChenPowerRows.scale; omega)
  have hThree : (3 : ℝ) ^ (1 - e) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 3) (show 1 - e ≤ 1 by linarith)
  have hScale : (X : ℝ) ^ (1 - e) ≤ 3 * (ChenPowerRows.scale X : ℝ) ^ (1 - e) := by
    apply (Real.rpow_le_rpow hx.le hXN (by linarith : 0 ≤ 1 - e)).trans
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right hThree (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply (le_div_iff₀ (mul_pos (by norm_num) hd₀)).mpr
  have hCost : (X : ℝ) ^ (1 - ε) * (2 * (d : ℝ)) * 3 ≤ (X : ℝ) ^ (1 - e) := by
    calc
      _ = 6 * ((d : ℝ) * (X : ℝ) ^ (1 - ε)) := by ring
      _ ≤ (X : ℝ) ^ (ε / 2) * ((X : ℝ) ^ θ * (X : ℝ) ^ (1 - ε)) := by gcongr
      _ = (X : ℝ) ^ (ε / 2 + (θ + (1 - ε))) := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]
      _ ≤ (X : ℝ) ^ (1 - e) := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  linarith only [hCost, hScale]

private theorem row_union_bound {X d : ℕ} {κ θ : ℝ} (hX : 120 ≤ X)
    (hκ₁ : κ ≤ 1 / 4) (hθ : θ ≤ κ / 8) (hdX : (d : ℝ) ≤ (X : ℝ) ^ θ)
    (bad : ℕ → ℕ → Finset ℕ) (hOne : ∀ a b, a < d → b < d →
      (a * (a + 2) * b * (b + 2)).Coprime d →
      ((bad a b).card : ℝ) ≤ 16 * (d : ℝ) ^ 2 * (ChenPowerRows.scale X : ℝ) ^ (1 - 3 * κ / 2)) :
    (((ChenPowerRows.rows d).biUnion (fun ab => bad ab.1 ab.2)).card : ℝ) ≤
      16 * (X : ℝ) ^ (1 - κ) := by
  let K := 16 * (d : ℝ) ^ 2 * (ChenPowerRows.scale X : ℝ) ^ (1 - 3 * κ / 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hRows : (((ChenPowerRows.rows d).biUnion (fun ab => bad ab.1 ab.2)).card : ℝ) ≤
      (d : ℝ) ^ 2 * K := by
    calc
      _ ≤ ∑ ab ∈ ChenPowerRows.rows d, ((bad ab.1 ab.2).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _ab ∈ ChenPowerRows.rows d, K := by
        apply sum_le_sum
        intro ab hab
        obtain ⟨hPair, hcop⟩ := mem_filter.mp hab
        obtain ⟨ha, hb⟩ := mem_product.mp hPair
        exact hOne _ _ (mem_range.mp ha) (mem_range.mp hb) hcop
      _ = ((ChenPowerRows.rows d).card : ℝ) * K := by simp
      _ ≤ (d : ℝ) ^ 2 * K := mul_le_mul_of_nonneg_right (ChenPowerRows.rows_card_bound d) hK
  have hNX : (ChenPowerRows.scale X : ℝ) ≤ X := by
    exact_mod_cast (show ChenPowerRows.scale X ≤ X by unfold ChenPowerRows.scale; omega)
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hScale := Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by linarith : 0 ≤ 1 - 3 * κ / 2)
  refine hRows.trans ?_
  calc
    _ = 16 * ((d : ℝ) ^ 4 * (ChenPowerRows.scale X : ℝ) ^ (1 - 3 * κ / 2)) := by dsimp [K]; ring
    _ ≤ 16 * (((X : ℝ) ^ θ) ^ 4 * (X : ℝ) ^ (1 - 3 * κ / 2)) := by gcongr
    _ = 16 * (X : ℝ) ^ (θ * 4 + (1 - 3 * κ / 2)) := by
      rw [← Real.rpow_mul_natCast hx.le, Real.rpow_add hx]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)) (by norm_num)

/-- The summands in the original convolution both lie in this dyadic block. -/
noncomputable def centralNear (X z n : ℕ) : Finset ℕ :=
  (nearEndpoints z n).filter (fun q => q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
    n - q ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)))

private theorem witnesses_subset {X z n D : ℕ} {a b : Fin D}
    (hEnd : ∀ q : ℕ, q % D = b.val → q % 6 = 5 ∧ (q + 6).Coprime (primorial z) ∧
      (ChenAllResidueRows.stripFive (q + 8)).Coprime (primorial z)) :
    witnesses (ChenPowerRows.scale X) n D b.val a.val ⊆ centralNear X z n := by
  intro q hq
  obtain ⟨hR, hBlock, hpBlock, hqChen, hpChen, hqb, _⟩ := mem_filter.mp hq
  obtain ⟨hSix, hSixRough, hEightRough⟩ := hEnd q hqb
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hR, ⟨hpChen.1, hpChen.2⟩,
    ⟨hqChen.1, hqChen.2⟩, hSix, ?_⟩, hBlock, hpBlock⟩
  intro ℓ hPrime hCut
  exact ⟨avoids_prime_cut hSixRough hPrime hCut, avoids_prime_cut hEightRough hPrime hCut⟩

/-- The same power saving on targets works for every positive loss in the
number of distinct summands. The logarithmic cutoff constant may depend on
that loss. Both summands are true Chen primes in the same dyadic block. -/
theorem near_pairs_almost_linear :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (((ChenPowerRows.window X).filter fun n =>
          ((centralNear X (sieveCut c X) n).card : ℝ) < (X : ℝ) ^ (1 - ε)).card : ℝ) ≤
            16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, hκ, hκ₁, hBox⟩ := box_few_witnesses
  refine ⟨κ, hκ, by linarith, ?_⟩
  intro ε hε
  let e := min (ε / 4) (1 / 4)
  let θ := min (ε / 4) (min (κ / 8) (1 / 64))
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ 1 := (min_le_right ..).trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hθ : 0 < θ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hεsplit : e + θ ≤ ε / 2 := by
    linarith only [show e ≤ ε / 4 from min_le_left .., show θ ≤ ε / 4 from min_le_left ..]
  have hθκ : θ ≤ κ / 8 := (min_le_right ..).trans (min_le_left ..)
  have hθ₁ : θ ≤ 1 / 64 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨c, hc, hFit⟩ := primorial_fits hθ
  refine ⟨c, hc, eventually_atTop.mp ?_⟩
  have hLarge := ((tendsto_rpow_atTop (half_pos hε)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 6
  filter_upwards [eventually_ge_atTop (120 : ℕ), hFit, hLarge,
    ChenPowerRows.scale_tendsto.eventually (hBox e he)] with X hX hFitX hSix hRaw
  let z := sieveCut c X
  obtain ⟨D, hD, _, hDsize, hSelect⟩ := rows_for_true_pair (primorial z) (primorial_pos z)
  have hdX : (D : ℝ) ≤ (X : ℝ) ^ θ :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast hDsize).trans hFitX
  have hdN := ChenPowerRows.polynomial_rows_fit hX hθ₁ hdX
  have hThreshold := scale_threshold hX hD he.le he₁ hεsplit hdX hSix
  let bad := fun a b : ℕ => fewTargets (ChenPowerRows.scale X) D a b e
  have hSub : (ChenPowerRows.window X).filter (fun n =>
      ((centralNear X z n).card : ℝ) < (X : ℝ) ^ (1 - ε)) ⊆
        (ChenPowerRows.rows D).biUnion (fun ab => bad ab.1 ab.2) := by
    intro n hn
    obtain ⟨hWin, hFew⟩ := mem_filter.mp hn
    obtain ⟨hR, hLo, hHi, hn₆⟩ := ChenPowerRows.window_in_box hX hWin
    obtain ⟨a, b, hCompat, hSum, hEnd⟩ := hSelect n hn₆
    have hcop : (b.val * (b.val + 2) * a.val * (a.val + 2)).Coprime D := by
      simpa only [ChenResidueTransfer.Compatible, mul_assoc, mul_left_comm, mul_comm] using hCompat
    apply mem_biUnion.mpr
    refine ⟨(b.val, a.val), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr b.isLt, mem_range.mpr a.isLt⟩, hcop⟩, ?_⟩
    exact mem_filter.mpr ⟨hR, hLo, hHi, hn₆, (add_comm a.val b.val) ▸ hSum,
      lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (witnesses_subset (X := X) (a := a) hEnd)))
        (lt_of_lt_of_le hFew hThreshold)⟩
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans
    (row_union_bound hX hκ₁ hθκ hdX bad (fun a b ha hb hc' => hRaw D a b hD hdN ha hb hc'))

end ChenNearRightAbundance

namespace ChenPowerRowsComposite

open ChenPowerRows ChenSquareSample Finset Filter
open scoped Classical Topology

private theorem coprime_congr {m a b : ℕ} (hab : a ≡ b [MOD m]) :
    a.Coprime m ↔ b.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, hab.gcd_eq]

private theorem coprime_of_dvd_add {r a b : ℕ} (hAdd : r ∣ a + b) (hb : b.Coprime r) :
    a.Coprime r := by
  have ha := Nat.gcd_dvd_left a r
  have hr := Nat.gcd_dvd_right a r
  have hab := (Nat.dvd_add_right ha).mp (hr.trans hAdd)
  exact Nat.dvd_one.mp (hb.gcd_eq_one ▸ Nat.dvd_gcd hab hr)

theorem refine_row_forced_divisor {d n a b r : ℕ} (hd : 0 < d) (hr : 7 ≤ r)
    (hdr : d.Coprime r) (h6 : (6 : ℕ).Coprime r) (h4 : (4 : ℕ).Coprime r)
    (hn6 : (n + 6).Coprime r) (hn8 : (n + 8).Coprime r)
    (hRow : admissible d n a b) :
    ∃ A B : ℕ, admissible (d * r ^ 2) n A B ∧ A % d = a ∧ B % d = b ∧
      ∀ p q : ℕ, p % (d * r ^ 2) = A → q % (d * r ^ 2) = B →
        p % d = a ∧ q % d = b ∧ r ∣ q + 6 ∧ r < q + 6 := by
  obtain ⟨ha, hb, hRowC, hRowSum⟩ := hRow
  let R := r ^ 2
  have hR : 0 < R := by dsimp only [R]; positivity
  have hrR : r ∣ R := by dsimp only [R]; exact dvd_pow_self r (by decide)
  have hdrR : d.Coprime R := hdr.pow_right 2
  let b₂ := 2 * r - 6
  let a₂ := n + R - b₂
  let A := Nat.chineseRemainder hdrR a a₂
  let B := Nat.chineseRemainder hdrR b b₂
  have hb₂ : b₂ < R := by
    have hr' : 2 * r < r ^ 2 := by
      simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right (show 2 < r by omega) (show 0 < r by omega)
    exact (Nat.sub_le _ _).trans_lt hr'
  have hb₂six : b₂ + 6 = 2 * r := by dsimp only [b₂]; omega
  have hab₂ : a₂ + b₂ = n + R := Nat.sub_add_cancel (by omega)
  have hSum₁ : (A : ℕ) + B ≡ n [MOD d] :=
    (A.prop.1.add B.prop.1).trans (show n ≡ a + b [MOD d] from hRowSum).symm
  have hSum₂ : (A : ℕ) + B ≡ n [MOD R] := by
    apply (A.prop.2.add B.prop.2).trans
    rw [hab₂]
    exact Nat.add_mod_right n R
  have hSum := (Nat.modEq_and_modEq_iff_modEq_mul hdrR).mp ⟨hSum₁, hSum₂⟩
  have hB6R : (B : ℕ) + 6 ≡ 0 [MOD r] := by
    apply ((B.prop.2.of_dvd hrR).add_right 6).trans
    rw [hb₂six]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left r 2)
  have hAr : (A : ℕ) ≡ n + 6 [MOD r] := by
    calc
      (A : ℕ) ≡ (A : ℕ) + ((B : ℕ) + 6) [MOD r] := by
        simpa only [add_zero] using (hB6R.symm.add_left (A : ℕ))
      _ ≡ n + 6 [MOD r] := by
        rw [← add_assoc]
        exact (hSum₂.of_dvd hrR).add_right 6
  have hA₁ : (A : ℕ) % d = a := Eq.trans A.prop.1 (Nat.mod_eq_of_lt ha)
  have hB₁ : (B : ℕ) % d = b := Eq.trans B.prop.1 (Nat.mod_eq_of_lt hb)
  have hC₁ : Nat.Coprime ((A : ℕ) * (A + 2) * B * (B + 2)) d :=
    (coprime_congr (((A.prop.1.mul (A.prop.1.add_right 2)).mul B.prop.1).mul
      (B.prop.1.add_right 2))).2 hRowC
  have hC₂ : Nat.Coprime ((A : ℕ) * (A + 2) * B * (B + 2)) R := by
    have hBr := Nat.modEq_zero_iff_dvd.mp hB6R
    have hB₄ : r ∣ ((B : ℕ) + 2) + 4 := by simpa only [add_assoc] using hBr
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨(coprime_congr hAr).2 hn6,
      (coprime_congr (hAr.add_right 2)).2 (by simpa only [add_assoc] using hn8)⟩,
      coprime_of_dvd_add hBr h6⟩, coprime_of_dvd_add hB₄ h4⟩
  refine ⟨A, B, ⟨Nat.chineseRemainder_lt_mul hdrR _ _ hd.ne' hR.ne',
    Nat.chineseRemainder_lt_mul hdrR _ _ hd.ne' hR.ne',
    Nat.coprime_mul_iff_right.mpr ⟨hC₁, hC₂⟩, hSum.symm⟩, hA₁, hB₁, ?_⟩
  intro p q hp hq
  have hpm : p ≡ (A : ℕ) [MOD d * R] :=
    hp.trans (Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul hdrR _ _ hd.ne' hR.ne')).symm
  have hqm : q ≡ (B : ℕ) [MOD d * R] :=
    hq.trans (Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul hdrR _ _ hd.ne' hR.ne')).symm
  obtain ⟨hpd, _⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hdrR).mpr hpm
  obtain ⟨hqd, hqR⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hdrR).mpr hqm
  have hValid : q % R = b₂ := Eq.trans (hqR.trans B.prop.2) (Nat.mod_eq_of_lt hb₂)
  have hq6 : q + 6 ≡ 0 [MOD r] := ((hqR.of_dvd hrR).add_right 6).trans hB6R
  have hqBig : b₂ ≤ q := hValid ▸ Nat.mod_le _ _
  exact ⟨Eq.trans hpd hA₁, Eq.trans hqd hB₁, Nat.modEq_zero_iff_dvd.mp hq6, by omega⟩

/-- A hit in the refined row is a genuine old-row representation whose right
    shift by six is composite and contains the prescribed divisor. -/
theorem exists_forced_composite {X d n a b r : ℕ} (hd : 0 < d) (hr : 7 ≤ r)
    (hdr : d.Coprime r) (h6 : (6 : ℕ).Coprime r) (h4 : (4 : ℕ).Coprime r)
    (hn6 : (n + 6).Coprime r) (hn8 : (n + 8).Coprime r)
    (hWin : n ∈ window X) (hGood : n ∉ badTargets X (d * r ^ 2))
    (hRow : admissible d n a b) :
    ∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p + q = n ∧ p % d = a ∧ q % d = b ∧
      r ∣ q + 6 ∧ r < q + 6 ∧ ¬ (q + 6).Prime := by
  obtain ⟨A, B, hAB, _, _, hBack⟩ := refine_row_forced_divisor hd hr hdr h6 h4 hn6 hn8 hRow
  obtain ⟨p, q, hp, hq, hSum, hpAB, hqAB⟩ := represents_of_not_mem_badTargets hWin hGood hAB
  obtain ⟨hpOld, hqOld, hDiv, hLt⟩ := hBack p q hpAB hqAB
  exact ⟨p, q, hp, hq, hSum, hpOld, hqOld, hDiv, hLt, Nat.not_prime_of_dvd_of_lt hDiv (by omega) hLt⟩

private def multiplesOnWindow (X r s : ℕ) : Finset ℕ :=
  (window X).filter (fun n => r ∣ n + s)

private theorem card_multiplesOnWindow (X r s : ℕ) (hs : s ≤ 8) :
    (multiplesOnWindow X r s).card ≤ (2 * X + 8) / r + 1 := by
  rw [← card_range ((2 * X + 8) / r + 1)]
  apply card_le_card_of_injOn (fun n => (n + s) / r)
  · intro n hn
    have hWin := (mem_filter.mp hn).1
    have hHi := (mem_Icc.mp (mem_filter.mp hWin).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro n hn n' hn' he
    have hEq := congrArg (fun m : ℕ => m * r) he
    change (n + s) / r * r = (n' + s) / r * r at hEq
    rw [Nat.div_mul_cancel (mem_filter.mp hn).2, Nat.div_mul_cancel (mem_filter.mp hn').2] at hEq
    omega

private theorem eventually_rpow_large {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C ≤ (X : ℝ) ^ α :=
  ((tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop C

private theorem power_modulus_fits {X d r : ℕ} {ρ θ : ℝ} (hx : 0 < (X : ℝ))
    (hd : (d : ℝ) ≤ (X : ℝ) ^ ρ) (hr : (r : ℝ) ≤ 2 * (X : ℝ) ^ (2 * ρ))
    (hGap : 4 ≤ (X : ℝ) ^ (θ - 5 * ρ)) :
    (↑(d * r ^ 2) : ℝ) ≤ (X : ℝ) ^ θ := by
  push_cast
  calc
    _ ≤ (X : ℝ) ^ ρ * (2 * (X : ℝ) ^ (2 * ρ)) ^ (2 : ℕ) := by
      gcongr
    _ = 4 * (X : ℝ) ^ (5 * ρ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
      calc
        _ = 4 * ((X : ℝ) ^ ρ * (X : ℝ) ^ (2 * ρ * (2 : ℕ))) := by norm_num; ring
        _ = _ := by rw [← Real.rpow_add hx]; congr 2; push_cast; ring
    _ ≤ (X : ℝ) ^ (θ - 5 * ρ) * (X : ℝ) ^ (5 * ρ) :=
      mul_le_mul_of_nonneg_right hGap (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

private theorem fraction_le_power {x y ρ : ℝ} (hx : 0 < x) (hx1 : 1 ≤ x)
    (hρ : 0 ≤ ρ) (hy : x ^ (2 * ρ) ≤ y) :
    x / y ≤ x ^ (1 - ρ) := by
  have hY : 0 < y := (Real.rpow_pos_of_pos hx _).trans_le hy
  apply (div_le_iff₀ hY).2
  calc
    x = x ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ x ^ (1 + ρ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    _ = x ^ (1 - ρ) * x ^ (2 * ρ) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)

private theorem card_multiples_power {X r s : ℕ} {ρ : ℝ} (hX : 8 ≤ X) (hs : s ≤ 8)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hr : (X : ℝ) ^ (2 * ρ) ≤ r) :
    ((multiplesOnWindow X r s).card : ℝ) ≤ 4 * (X : ℝ) ^ (1 - ρ) := by
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hrPos : 0 < (r : ℝ) := (Real.rpow_pos_of_pos hx _).trans_le hr
  have hU' : 2 * X + 8 ≤ 3 * X := by omega
  have hU : ((2 * X + 8 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
    have hUC : (((2 * X + 8 : ℕ) : ℝ)) ≤ ((3 * X : ℕ) : ℝ) := Nat.cast_le.mpr hU'
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hUC
  have hDiv : (X : ℝ) / (r : ℝ) ≤ (X : ℝ) ^ (1 - ρ) := fraction_le_power hx hx1 hρ.le hr
  have hOne : 1 ≤ (X : ℝ) ^ (1 - ρ) := Real.one_le_rpow hx1 (by linarith)
  have hCardNat := card_multiplesOnWindow X r s hs
  have hCardR : ((multiplesOnWindow X r s).card : ℝ) ≤ ((↑((2 * X + 8) / r + 1 : ℕ)) : ℝ) :=
    Nat.cast_le.mpr hCardNat
  have hCastDiv : ((↑((2 * X + 8) / r : ℕ)) : ℝ) ≤ ((2 * X + 8 : ℕ) : ℝ) / (r : ℝ) :=
    Nat.cast_div_le
  calc
    _ ≤ (↑((2 * X + 8) / r : ℕ) : ℝ) + 1 := by simpa only [Nat.cast_add, Nat.cast_one] using hCardR
    _ ≤ ((2 * X + 8 : ℕ) : ℝ) / r + 1 := add_le_add hCastDiv le_rfl
    _ ≤ 3 * (X : ℝ) / r + 1 := add_le_add (div_le_div_of_nonneg_right hU hrPos.le) le_rfl
    _ ≤ _ := by
      rw [mul_div_assoc]
      linarith only [hDiv, hOne]

set_option maxHeartbeats 600000 in
/-- For almost every target in the actual window, every admissible row up to a
    fixed positive power of the scale admits a genuinely represented right
    summand whose shift by six has a specified growing proper prime divisor. -/
theorem eventually_forced_composite_in_every_row :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ X : ℕ in atTop,
      ∃ r : ℕ, r.Prime ∧ 7 ≤ r ∧ (X : ℝ) ^ (2 * ρ) < (r : ℝ) ∧
        (r : ℝ) ≤ 2 * (X : ℝ) ^ (2 * ρ) ∧
        ∃ E : Finset ℕ, (E.card : ℝ) ≤ 12 * (X : ℝ) ^ (1 - ρ) ∧
          ∀ n ∈ window X, n ∉ E →
            ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (X : ℝ) ^ ρ → ∀ a b : ℕ,
              admissible d n a b →
                ∃ p q : ℕ, IsChen p ∧ IsChen q ∧ p + q = n ∧ p % d = a ∧ q % d = b ∧
                  r ∣ q + 6 ∧ r < q + 6 ∧ ¬ (q + 6).Prime := by
  obtain ⟨θ, δ, hθ, hδ, hδ₁, hShared⟩ := eventually_shared_bad_targets_power
  let ρ := min (θ / 8) (δ / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρθ : ρ ≤ θ / 8 := min_le_left _ _
  have hρδ : ρ ≤ δ / 4 := min_le_right _ _
  have hρ₁ : ρ < 1 := by linarith
  have hGap : 0 < θ - 5 * ρ := by linarith
  refine ⟨ρ, hρ, hρ₁, ?_⟩
  filter_upwards [hShared, eventually_ge_atTop (8 : ℕ), eventually_rpow_large (by positivity : 0 < 2 * ρ) 7,
    eventually_rpow_large hGap 4] with X hSharedX hX hR hFit
  obtain ⟨B, hB, hRows⟩ := hSharedX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  let H := ⌊(X : ℝ) ^ (2 * ρ)⌋₊
  have hH : 1 ≤ H := Nat.le_floor (show (1 : ℝ) ≤ (X : ℝ) ^ (2 * ρ) by linarith)
  obtain ⟨r, hr, hHr, hrH⟩ := Nat.bertrand H (by omega)
  have hCastR : (H : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hHr)
  have hRp : (X : ℝ) ^ (2 * ρ) < r := by
    exact (Nat.lt_floor_add_one ((X : ℝ) ^ (2 * ρ))).trans_le hCastR
  have hRup : (r : ℝ) ≤ 2 * (X : ℝ) ^ (2 * ρ) := by
    have hrH' : (r : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hrH
    exact hrH'.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  have hr₇ : 7 ≤ r := by
    exact_mod_cast hR.trans hRp.le
  let E := B ∪ (multiplesOnWindow X r 6 ∪ multiplesOnWindow X r 8)
  refine ⟨r, hr, hr₇, hRp, hRup, E, ?_, ?_⟩
  · have hNat : E.card ≤ B.card + (multiplesOnWindow X r 6).card + (multiplesOnWindow X r 8).card := calc
      _ ≤ B.card + (multiplesOnWindow X r 6 ∪ multiplesOnWindow X r 8).card := card_union_le _ _
      _ ≤ _ := by
        have h := card_union_le (multiplesOnWindow X r 6) (multiplesOnWindow X r 8)
        omega
    have hE : (E.card : ℝ) ≤ (B.card : ℝ) + (multiplesOnWindow X r 6).card +
        (multiplesOnWindow X r 8).card := by exact_mod_cast hNat
    have hB' := hB.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (show 1 - δ ≤ 1 - ρ by linarith)) (by norm_num))
    have h6 := card_multiples_power (s := 6) hX (by decide) hρ hρ₁.le hRp.le
    have h8 := card_multiples_power (s := 8) hX (by decide) hρ hρ₁.le hRp.le
    linarith only [hE, hB', h6, h8]
  · intro n hn hNo d hd hdX a b hRow
    have hdR : (d : ℝ) < r :=
      (hdX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))).trans_lt hRp
    have hN6 : ¬ r ∣ n + 6 := fun hn₆ =>
      hNo (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hn, hn₆⟩)))
    have hN8 : ¬ r ∣ n + 8 := fun hn₈ =>
      hNo (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hn, hn₈⟩)))
    have hC (j : ℕ) (hj : 0 < j) (hjr : j < r) : j.Coprime r :=
      (hr.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt hjr) (Nat.le_of_dvd hj h)).symm
    have hDN : 1 ≤ d * r ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hGood : n ∉ badTargets X (d * r ^ 2) := fun h =>
      hNo (mem_union_left _ (hRows _ hDN (power_modulus_fits hx hdX hRup hFit) h))
    exact exists_forced_composite hd hr₇ (hC d hd (by exact_mod_cast hdR))
      (hC 6 (by decide) (by omega)) (hC 4 (by decide) (by omega))
      (hr.coprime_iff_not_dvd.mpr hN6).symm (hr.coprime_iff_not_dvd.mpr hN8).symm hn hGood hRow


end ChenPowerRowsComposite

namespace ChenNearRightCompositeMultiplicity

open Finset Filter ChenNearRightRows ChenAllResidueRows ChenResidueTransfer
open scoped Classical


noncomputable def compositeNearEndpoints (z n r : ℕ) : Finset ℕ :=
  (ChenNearRightMultiplicity.nearEndpoints z n).filter fun q => r ∣ q + 6 ∧ r < q + 6

theorem mem_compositeNearEndpoints {z n r q : ℕ} :
    q ∈ compositeNearEndpoints z n r ↔
      q ≤ n ∧ Chen (n - q) ∧ Chen q ∧ q % 6 = 5 ∧
        (∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ z → ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ stripFive (q + 8)) ∧
        r ∣ q + 6 ∧ r < q + 6 := by
  simp only [compositeNearEndpoints, ChenNearRightMultiplicity.nearEndpoints, mem_filter,
    mem_range, Nat.lt_succ_iff, and_assoc]

theorem not_prime_of_mem_compositeNearEndpoints {z n r q : ℕ} (hr : 2 ≤ r)
    (hq : q ∈ compositeNearEndpoints z n r) : ¬ (q + 6).Prime := by
  obtain ⟨_, _, _, _, _, hDiv, hLt⟩ := mem_compositeNearEndpoints.mp hq
  exact Nat.not_prime_of_dvd_of_lt hDiv hr hLt

private theorem many_of_refined_rows {D k n z r : ℕ} (hd : 0 < D) (hEven : 2 ∣ D)
    {a b : Fin D} (hCompat : Compatible a b) (hSum : n % D = (a.val + b.val) % D)
    (hEnd : ∀ q : ℕ, q % D = b.val → q % 6 = 5 ∧
      (q + 6).Coprime (primorial z) ∧ (stripFive (q + 8)).Coprime (primorial z))
    (hFind : ∀ A B : ℕ, ChenPowerRows.admissible (D * 2 ^ k) n A B →
      ∃ p q : ℕ, ChenSquareSample.IsChen p ∧ ChenSquareSample.IsChen q ∧ p + q = n ∧
        p % (D * 2 ^ k) = A ∧ q % (D * 2 ^ k) = B ∧ r ∣ q + 6 ∧ r < q + 6 ∧
        ¬ (q + 6).Prime) :
    2 ^ k ≤ (compositeNearEndpoints z n r).card := by
  let R := 2 ^ k
  let M := D * R
  have hM : 0 < M := Nat.mul_pos hd (pow_pos (by decide) k)
  have hDM : D ∣ M := dvd_mul_right D R
  let rightResidue := fun j : ℕ => D * j + b.val
  have hInj : StrictMono rightResidue :=
    fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hd) _
  have hEach (j : ℕ) (hj : j ∈ range R) :
      ∃ q ∈ compositeNearEndpoints z n r, q % M = rightResidue j := by
    let B := rightResidue j
    let A := (n + M - B) % M
    have hBM : B < M := by
      calc
        B < D * j + D := Nat.add_lt_add_left b.isLt _
        _ = D * (j + 1) := (Nat.mul_succ _ _).symm
        _ ≤ M := Nat.mul_le_mul_left _ (mem_range.mp hj)
    have hBd : B ≡ b.val [MOD D] := Nat.ModEq.modulus_mul_add
    have hSumM : A + B ≡ n [MOD M] := by
      have hEqual := (Nat.mod_modEq (n + M - B) M).add_right B
      rw [Nat.sub_add_cancel (by omega : B ≤ n + M)] at hEqual
      exact hEqual.trans (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm
    have hAd : A ≡ a.val [MOD D] := hBd.add_right_cancel
      ((hSumM.of_dvd hDM).trans (show n ≡ a.val + b.val [MOD D] from hSum))
    have hCd := ChenAllResidueRows.coprime_of_congruent
      (ChenNearRightRows.four_congruent hAd hBd) hCompat
    have hCm : (A * (A + 2) * B * (B + 2)).Coprime M :=
      hCd.mul_right ((Nat.Coprime.of_dvd_right hEven hCd).pow_right k)
    have hRow : ChenPowerRows.admissible M n A B :=
      ⟨Nat.mod_lt _ hM, hBM, hCm, hSumM.symm⟩
    obtain ⟨p, q, hp, hq, hPQ, _, hqB, hDiv, hLt, _⟩ := hFind A B hRow
    have hqM : q ≡ B [MOD M] := hqB.trans (Nat.mod_eq_of_lt hBM).symm
    have hqD := (hqM.of_dvd hDM).trans hBd
    obtain ⟨hsix, hRoughSix, hRoughEight⟩ := hEnd q
      ((show q % D = b.val % D from hqD).trans (Nat.mod_eq_of_lt b.isLt))
    refine ⟨q, mem_compositeNearEndpoints.mpr
      ⟨by omega, ?_, hq, hsix, ?_, hDiv, hLt⟩, hqB⟩
    · rw [show n - q = p by omega]
      exact ⟨hp.1, hp.2⟩
    · exact fun ℓ hℓ hZ => ⟨avoids_prime_cut hRoughSix hℓ hZ, avoids_prime_cut hRoughEight hℓ hZ⟩
  have hSub : (range R).image rightResidue ⊆ (compositeNearEndpoints z n r).image (fun q => q % M) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨q, hq, hAddr⟩ := hEach j hj
    exact mem_image.mpr ⟨q, hq, hAddr⟩
  have hCard := (card_le_card hSub).trans card_image_le
  simpa only [card_image_of_injective _ hInj.injective, card_range] using hCard

/-- The right summands are counted as distinct naturals. For fixed X the
    same proper prime divisor works for all these summands and all targets. -/
theorem many_composite_near_pairs_exception_power :
    ∃ c η δ : ℝ, 0 < c ∧ 0 < η ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∃ r : ℕ, r.Prime ∧ sieveCut c X < r ∧
        (X : ℝ) ^ (4 * η) < (r : ℝ) ∧ (r : ℝ) ≤ 2 * (X : ℝ) ^ (4 * η) ∧
        ((((ChenPowerRows.window X).filter fun n =>
          ((compositeNearEndpoints (sieveCut c X) n r).card : ℝ) < (X : ℝ) ^ η / 2).card) : ℝ) ≤
            12 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨ρ, hρ, hρ₁, hComposite⟩ := ChenPowerRowsComposite.eventually_forced_composite_in_every_row
  obtain ⟨c, hc, hCut⟩ := primorial_fits (half_pos hρ)
  refine ⟨c, ρ / 2, ρ, hc, half_pos hρ, hρ, hρ₁, eventually_atTop.mp ?_⟩
  filter_upwards [hComposite, hCut, eventually_ge_atTop (1 : ℕ)] with X hRowsX hModuli hX
  obtain ⟨r, hrPrime, _, hrLow, hrHigh, E, hE, hRows⟩ := hRowsX
  have hx₁ : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have hx := zero_lt_one.trans_le hx₁
  obtain ⟨k, hR, hR'⟩ := ChenNearRightMultiplicity.dyadic_scale
    (Real.one_le_rpow hx₁ (half_pos hρ).le)
  let z := sieveCut c X
  obtain ⟨D, hD, hEven, hSize, hSelect⟩ := rows_for_true_pair (primorial z) (primorial_pos z)
  let M := D * 2 ^ k
  have hdR : (D : ℝ) ≤ (X : ℝ) ^ (ρ / 2) :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast hSize).trans hModuli
  have hRange : (M : ℝ) ≤ (X : ℝ) ^ ρ := by
    have hBoth := mul_le_mul hdR hR (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    change ((D * 2 ^ k : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    exact hBoth.trans_eq (by rw [← Real.rpow_add hx, add_halves])
  have hM : 1 ≤ M := Nat.mul_pos hD (pow_pos (by decide) _)
  have hzPrim : (z : ℝ) ≤ (primorial z : ℝ) := Nat.cast_le.mpr le_primorial_self
  have hPrimNonneg : 0 ≤ (primorial z : ℝ) := Nat.cast_nonneg _
  have hPrimBound : (primorial z : ℝ) ≤ (X : ℝ) ^ (ρ / 2) :=
    (show (primorial z : ℝ) ≤ 150 * (primorial z : ℝ) by linarith).trans hModuli
  have hzR : z < r := Nat.cast_lt.mp (calc
    (z : ℝ) ≤ (primorial z : ℝ) := hzPrim
    _ ≤ (X : ℝ) ^ (ρ / 2) := hPrimBound
    _ ≤ (X : ℝ) ^ (2 * ρ) := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
    _ < (r : ℝ) := hrLow)
  have hSub : ((ChenPowerRows.window X).filter fun n =>
      ((compositeNearEndpoints z n r).card : ℝ) < (X : ℝ) ^ (ρ / 2) / 2) ⊆ E := by
    intro n hn
    obtain ⟨hWindow, hFail⟩ := mem_filter.mp hn
    by_contra hGood
    have hSix : n % 6 = 4 := (mem_filter.mp hWindow).2
    obtain ⟨a, b, hCompat, hSum, hEnd⟩ := hSelect n hSix
    have hCount := many_of_refined_rows (k := k) hD hEven hCompat hSum hEnd
      (hRows n hWindow hGood M hM hRange)
    exact (not_lt_of_ge (hR'.trans (Nat.cast_le.mpr hCount))) hFail
  have hExponent : 4 * (ρ / 2) = 2 * ρ := by ring
  refine ⟨r, hrPrime, hzR, ?_, ?_, (Nat.cast_le.mpr (card_le_card hSub)).trans hE⟩
  · simpa only [hExponent] using hrLow
  · simpa only [hExponent] using hrHigh


end ChenNearRightCompositeMultiplicity

namespace ChenSixLocalDensity

open Finset ChenSquareSample.RoughModel ChenSquareSample.BrunCut ChenSquareSample.WindowModel
open scoped Classical

private noncomputable def factor (m : ℕ) : ℝ :=
  (1 - 6 / (m : ℝ)) * (1 + 1 / ((m : ℝ) - 1)) ^ 6

private noncomputable def constant : ℝ := 720 / 46656

private theorem factor_bounds {m : ℕ} (hm : 6 < m) :
    0 ≤ factor m ∧ factor m ≤ 1 := by
  have hx : (6 : ℝ) < m := by exact_mod_cast hm
  have hM : (0 : ℝ) < m := by linarith
  have hP : 0 < (m : ℝ) - 1 := by linarith
  have hDiv : 1 / (m : ℝ) < 1 := (div_lt_one hM).mpr (by linarith)
  have he : 1 + 1 / ((m : ℝ) - 1) = (1 - 1 / (m : ℝ))⁻¹ := by
    field_simp [hM.ne', hP.ne', (sub_pos.mpr hDiv).ne']
    ring
  have hBern := one_add_mul_le_pow (a := -(1 / (m : ℝ))) (by linarith : -2 ≤ -(1 / (m : ℝ))) 6
  have hB : 1 - 6 / (m : ℝ) ≤ (1 - 1 / (m : ℝ)) ^ 6 := by
    norm_num only [Nat.cast_ofNat] at hBern
    convert hBern using 1
    ring
  refine ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one hM).mpr hx.le)) (by positivity), ?_⟩
  rw [factor, he, inv_pow, ← div_eq_mul_inv]
  exact (div_le_one (pow_pos (sub_pos.mpr hDiv) _)).mpr hB

private theorem factor_step {m : ℕ} (hm : 6 ≤ m) :
    factor (m + 1) * (((m + 1).descFactorial 6 : ℕ) : ℝ) =
      (((m : ℝ) + 1) / m) ^ 6 * ((m.descFactorial 6 : ℕ) : ℝ) := by
  have hx : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hx' : (m : ℝ) + 1 ≠ 0 := by positivity
  have h₁ : (m + 1).descFactorial 6 = (m + 1) * m.descFactorial 5 := Nat.succ_descFactorial_succ m 5
  have h₂ : m.descFactorial 6 = (m - 5) * m.descFactorial 5 := Nat.descFactorial_succ m 5
  rw [h₁, h₂, factor]
  push_cast [Nat.cast_sub (show 5 ≤ m by omega)]
  rw [add_sub_cancel_right]
  field_simp [hx.ne', hx']
  ring

private theorem product_identity (N : ℕ) (hN : 6 ≤ N) :
    (∏ m ∈ Ioc 6 N, factor m) * ((N.descFactorial 6 : ℕ) : ℝ) = constant * (N : ℝ) ^ 6 := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [constant, Nat.descFactorial]
  | succ n hn ih =>
    have hx : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [prod_Ioc_succ_top hn, mul_assoc, factor_step hn]
    calc
      _ = (((n : ℝ) + 1) / n) ^ 6 *
          ((∏ m ∈ Ioc 6 n, factor m) * ((n.descFactorial 6 : ℕ) : ℝ)) := by ring
      _ = constant * ((n + 1 : ℕ) : ℝ) ^ 6 := by
        rw [ih, Nat.cast_add_one]
        field_simp [hx.ne']

private theorem normalized_subset_lower (z : ℕ) (s : Finset ℕ) (hs : s ⊆ Ioc 6 (max 6 z)) :
    constant ≤ ∏ p ∈ s, factor p := by
  let N := max 6 z
  have hn : 6 ≤ N := le_max_left _ _
  have hx : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfloor : constant ≤ ∏ m ∈ Ioc 6 N, factor m := by
    have hdesc : ((N.descFactorial 6 : ℕ) : ℝ) ≤ (N : ℝ) ^ 6 := by
      exact_mod_cast Nat.descFactorial_le_pow N 6
    apply le_of_mul_le_mul_right _ (pow_pos hx 6)
    calc
      _ = (∏ m ∈ Ioc 6 N, factor m) * ((N.descFactorial 6 : ℕ) : ℝ) := (product_identity N hn).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hdesc (prod_nonneg fun m hm => (factor_bounds (mem_Ioc.mp hm).1).1)
  exact hfloor.trans (prod_le_prod_of_subset_of_le_one₀ hs
    (fun m hm => (factor_bounds (mem_Ioc.mp hm).1).1)
    (fun m hm _ => (factor_bounds (mem_Ioc.mp hm).1).2))

/-- The truncated six-dimensional singular series has an explicit uniform lower bound. -/
theorem normalized_six_lower (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ)
    (hSmall : ∀ p, p.Prime → p ≤ 6 → (R p).card = 0)
    (hCard : ∀ p, p.Prime → (R p).card ≤ 6) :
    720 / 46656 ≤ density R z * (primeProduct z.primesLE) ^ 6 := by
  let S := z.primesLE.filter (fun p => 6 < p)
  have hS : S ⊆ Ioc 6 (max 6 z) := by
    intro p hp
    obtain ⟨hpr, h₆⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨h₆, (Nat.mem_primesLE.mp hpr).1.trans (le_max_right _ _)⟩
  have hLower := normalized_subset_lower z S hS
  change constant ≤ ∏ p ∈ z.primesLE.filter (fun p => 6 < p), factor p at hLower
  rw [prod_filter] at hLower
  have hNorm := prod_le_prod₀ (s := z.primesLE)
    (f := fun p => if 6 < p then factor p else 1)
    (g := fun p => (1 - localMass R p) * (1 + 1 / ((p : ℝ) - 1)) ^ 6)
    (fun p _ => by split_ifs with h; exact (factor_bounds h).1; norm_num)
    (fun p hp => by
      have hprime := Nat.prime_of_mem_primesLE hp
      have hx : (1 : ℝ) < p := Nat.cast_lt.mpr hprime.one_lt
      have hM : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
      by_cases hFull : 6 < p
      · rw [ite_eq_left hFull, factor]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hC : ((R p).card : ℝ) ≤ 6 := by exact_mod_cast hCard p hprime
        exact sub_le_sub_left (div_le_div_of_nonneg_right hC (Nat.cast_nonneg p)) 1
      · simp only [ite_eq_right hFull, localMass, hSmall p hprime (by omega), Nat.cast_zero, zero_div, sub_zero, one_mul]
        exact one_le_pow₀ (le_add_of_nonneg_right hM))
  rw [prod_mul_distrib, Finset.prod_pow] at hNorm
  exact hLower.trans hNorm

/-- A single constant works for every balanced row and every sieve cutoff. -/
theorem six_root_density :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ),
      (∀ p, p.Prime → p ≤ 6 → (R p).card = 0) →
      (∀ p, p.Prime → (R p).card ≤ 6) →
      C / (1 + Real.log ((z : ℝ) + 1)) ^ 6 ≤ density R z := by
  obtain ⟨K, hK, hMertens⟩ := prime_product_band
  have hKp := zero_lt_one.trans_le hK
  refine ⟨constant / K ^ 6, div_pos (by norm_num [constant]) (pow_pos hKp _), ?_⟩
  intro R z hSmall hCard
  let L := 1 + Real.log ((z : ℝ) + 1)
  have hL : 0 < L := add_pos_of_pos_of_nonneg one_pos
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg z)))
  have hP : primeProduct z.primesLE ≤ K * L := by simpa [L] using hMertens z 0 (Nat.zero_le _)
  have hP₀ : 0 ≤ primeProduct z.primesLE := by
    apply prod_nonneg
    intro p hp
    have hx : (1 : ℝ) < p := Nat.cast_lt.mpr (Nat.prime_of_mem_primesLE hp).one_lt
    positivity
  have hD₀ : 0 ≤ density R z := by
    apply prod_nonneg
    intro p hp
    have hpr := Nat.prime_of_mem_primesLE hp
    by_cases h : p ≤ 6
    · simp [localMass, hSmall p hpr h]
    · have hx : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hC : (R p).card ≤ p := (hCard p hpr).trans (by omega)
      exact sub_nonneg.mpr ((div_le_one hx).mpr (Nat.cast_le.mpr hC))
  have hProd := (normalized_six_lower R z hSmall hCard).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP₀ hP 6) hD₀)
  change constant / K ^ 6 / L ^ 6 ≤ density R z
  rw [div_div, ← mul_pow]
  exact (div_le_iff₀ (pow_pos (mul_pos hKp hL) _)).mpr hProd

end ChenSixLocalDensity

namespace ChenSixRootDensity

open Finset
open ChenSquareSample.RoughModel ChenSquareSample.WindowModel


def largePrimes (z : ℕ) : Finset ℕ := z.primesLE.filter (fun p => 7 ≤ p)

private theorem normalized_product_lower (z : ℕ) :
    (720 / 46656 : ℝ) ≤
      (∏ p ∈ largePrimes z, (1 - 6 / (p : ℝ))) * primeProduct (largePrimes z) ^ 6 := by
  have hSub : largePrimes z ⊆ Ioc 6 (max 6 z) := by
    intro p hp
    obtain ⟨hPrime, hSeven⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨by omega, (Nat.mem_primesLE.mp hPrime).1.trans (le_max_right _ _)⟩
  have h := ChenSixLocalDensity.normalized_subset_lower z (largePrimes z) hSub
  change (720 / 46656 : ℝ) ≤ ∏ p ∈ largePrimes z,
    (1 - 6 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ^ 6 at h
  rw [prod_mul_distrib, prod_pow] at h
  exact h

private theorem normalized_product_mono (z : ℕ) :
    primeProduct (largePrimes z) ≤ primeProduct z.primesLE := by
  unfold primeProduct
  apply prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _)
  · intro p hp
    have hTwo : (2 : ℝ) ≤ p := Nat.cast_le.mpr
      (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).two_le
    exact add_nonneg zero_le_one (one_div_nonneg.mpr (by linarith))
  · intro p hp _
    have hTwo : (2 : ℝ) ≤ p := Nat.cast_le.mpr (Nat.prime_of_mem_primesLE hp).two_le
    linarith only [one_div_nonneg.mpr (show 0 ≤ (p : ℝ) - 1 by linarith)]

/-- The lower bound holds at every cutoff, including those below seven. -/
theorem six_root_density :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ,
      C / Real.log ((z : ℝ) + 2) ^ 6 ≤ ∏ p ∈ largePrimes z, (1 - 6 / (p : ℝ)) := by
  obtain ⟨K, hK, hMertens⟩ := prime_product_band
  have hKPos : 0 < K := zero_lt_one.trans_le hK
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := 1 + (Real.log 2)⁻¹
  have hA : 0 < A := add_pos one_pos (inv_pos.mpr hLogTwo)
  let C : ℝ := (720 / 46656) / (K * A) ^ 6
  refine ⟨C, div_pos (by norm_num) (pow_pos (mul_pos hKPos hA) 6), ?_⟩
  intro z
  let L := Real.log ((z : ℝ) + 2)
  have hLTwo : Real.log 2 ≤ L := Real.log_le_log (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) z])
  have hL : 0 < L := hLogTwo.trans_le hLTwo
  have hLog : Real.log ((z : ℝ) + 1) ≤ L :=
    Real.log_le_log (by positivity) (by linarith)
  have hOne : 1 ≤ (Real.log 2)⁻¹ * L := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hLogTwo).mpr (by simpa using hLTwo)
  have hScale : 1 + Real.log ((z : ℝ) + 1) ≤ A * L := by
    dsimp only [A]
    rw [add_mul, one_mul]
    linarith only [hLog, hOne]
  have hProd : primeProduct (largePrimes z) ≤ (K * A) * L := by
    calc
      _ ≤ primeProduct z.primesLE := normalized_product_mono z
      _ ≤ K * (1 + Real.log ((z : ℝ) + 1)) := by
        simpa using hMertens z 0 (Nat.zero_le z)
      _ ≤ K * (A * L) := mul_le_mul_of_nonneg_left hScale hKPos.le
      _ = _ := (mul_assoc K A L).symm
  have hProdNonneg : 0 ≤ primeProduct (largePrimes z) :=
    zero_le_one.trans (product_one_le _ (fun _ hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1))
  have hDensityNonneg : 0 ≤ ∏ p ∈ largePrimes z, (1 - 6 / (p : ℝ)) := by
    apply prod_nonneg
    intro p hp
    have hSeven : (7 : ℝ) ≤ p := Nat.cast_le.mpr (mem_filter.mp hp).2
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p : ℝ))).mpr (by linarith))
  change C / L ^ 6 ≤ _
  calc
    _ = (720 / 46656 : ℝ) / ((K * A) * L) ^ 6 := by dsimp only [C]; rw [div_div, ← mul_pow]
    _ ≤ _ := (div_le_iff₀ (pow_pos (mul_pos (mul_pos hKPos hA) hL) 6)).mpr
      ((normalized_product_lower z).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hProdNonneg hProd 6) hDensityNonneg))

/-- The same inequality after clearing the product of the prime moduli. -/
theorem six_root_nat_product_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ,
      C * ((∏ p ∈ largePrimes z, p : ℕ) : ℝ) / Real.log ((z : ℝ) + 2) ^ 6 ≤
        ((∏ p ∈ largePrimes z, (p - 6) : ℕ) : ℝ) := by
  obtain ⟨C, hC, h⟩ := six_root_density
  refine ⟨C, hC, fun z => ?_⟩
  let S := largePrimes z
  have hIdentity : (∏ p ∈ S, (1 - 6 / (p : ℝ))) * ((∏ p ∈ S, p : ℕ) : ℝ) =
      ((∏ p ∈ S, (p - 6) : ℕ) : ℝ) := by
    rw [Nat.cast_prod (fun p : ℕ => p) S, Nat.cast_prod (fun p : ℕ => p - 6) S,
      ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hSeven := (mem_filter.mp hp).2
    have hp₀ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hp₀, Nat.cast_sub (by omega : 6 ≤ p), Nat.cast_ofNat]
  calc
    _ = (C / Real.log ((z : ℝ) + 2) ^ 6) * ((∏ p ∈ S, p : ℕ) : ℝ) := by ring
    _ ≤ (∏ p ∈ S, (1 - 6 / (p : ℝ))) * ((∏ p ∈ S, p : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (h z) (Nat.cast_nonneg _)
    _ = _ := hIdentity


end ChenSixRootDensity

namespace ChenNearRowCRT

open Finset ChenAllResidueRows
open scoped Classical Function


def largePrimes (z : ℕ) : Finset ℕ := z.primesLE.filter (7 ≤ ·)

def rowModulus (z : ℕ) : ℕ := 150 * ∏ ℓ ∈ largePrimes z, ℓ

/-- In terms of the right residue, these are the possible zeros of the six forms. -/
def forbidden (n ℓ : ℕ) : Finset (ZMod ℓ) := {0, -2, -6, -8, (n : ZMod ℓ), (n : ZMod ℓ) + 2}

def localAllowed (n ℓ : ℕ) : Finset ℕ :=
  (range ℓ).filter (fun b => (b : ZMod ℓ) ∉ forbidden n ℓ)

noncomputable def rightRowsInClass (z n b₀ : ℕ) : Finset ℕ :=
  (range (rowModulus z)).filter fun b => b % 150 = b₀ ∧
    ∀ ℓ ∈ largePrimes z, (b : ZMod ℓ) ∉ forbidden n ℓ

def chosenRight150 (n : ℕ) : ℕ := ChenNearRightRows.smallRight (n % 150)

noncomputable def rightRows (z n : ℕ) : Finset ℕ := rightRowsInClass z n (chosenRight150 n)

private theorem prime_of_large {z ℓ : ℕ} (h : ℓ ∈ largePrimes z) : ℓ.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp h).1).2

private theorem size_of_large {z ℓ : ℕ} (h : ℓ ∈ largePrimes z) : 7 ≤ ℓ := (mem_filter.mp h).2

theorem rowModulus_pos (z : ℕ) : 0 < rowModulus z := by
  exact Nat.mul_pos (by decide) (prod_pos (fun ℓ hℓ => (prime_of_large hℓ).pos))

theorem base_dvd_rowModulus (z : ℕ) : 150 ∣ rowModulus z := dvd_mul_right _ _

theorem rowModulus_le_primorial (z : ℕ) : rowModulus z ≤ 150 * primorial z := by
  unfold rowModulus
  apply Nat.mul_le_mul_left 150
  apply Nat.le_of_dvd (primorial_pos z)
  rw [primorial_eq_prod_primesLE]
  exact prod_dvd_prod_of_subset _ _ id (filter_subset _ _)

private theorem prime_dvd_rowModulus {z ℓ : ℕ} (h : ℓ ∈ largePrimes z) : ℓ ∣ rowModulus z :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem id h) _

theorem forbidden_card_le_six (n ℓ : ℕ) : (forbidden n ℓ).card ≤ 6 := by
  unfold forbidden
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right ((card_insert_le _ _).trans _) 1
  apply Nat.add_le_add_right ((card_insert_le _ _).trans _) 1
  apply Nat.add_le_add_right ((card_insert_le _ _).trans _) 1
  apply Nat.add_le_add_right ((card_insert_le _ _).trans _) 1
  simp

theorem localAllowed_card_lower (n ℓ : ℕ) : ℓ - 6 ≤ (localAllowed n ℓ).card := by
  let bad := (range ℓ).filter (fun b : ℕ => (b : ZMod ℓ) ∈ forbidden n ℓ)
  have hBad : bad.card ≤ (forbidden n ℓ).card := by
    apply card_le_card_of_injOn (fun b : ℕ => (b : ZMod ℓ))
    · intro b hb
      exact (mem_filter.mp hb).2
    · intro a ha b hb he
      exact ((ZMod.natCast_eq_natCast_iff a b ℓ).mp he).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  have hTotal : bad.card + (localAllowed n ℓ).card = ℓ := by
    simpa only [bad, localAllowed, card_range] using
      (card_filter_add_card_filter_not (s := range ℓ) (fun b => (b : ZMod ℓ) ∈ forbidden n ℓ))
  have hSix := forbidden_card_le_six n ℓ
  omega

private theorem coprime_base {ℓ : ℕ} (hp : ℓ.Prime) (hℓ : 7 ≤ ℓ) : (150 : ℕ).Coprime ℓ := by
  have h2 : ℓ.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : ℓ.Coprime 3 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h5 : ℓ.Coprime 5 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  exact (((h2.mul_right h3).mul_right h5).mul_right h5).symm

private theorem base_not_mem (z : ℕ) : 150 ∉ largePrimes z := by
  intro hp
  exact (by decide : ¬ Nat.Prime 150) (prime_of_large hp)

private theorem moduli_pairwise (z : ℕ) : Set.Pairwise (↑(insert 150 (largePrimes z)) : Set ℕ) Nat.Coprime := by
  intro a ha b hb hne
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
  · exact (hne rfl).elim
  · exact coprime_base (prime_of_large hb) (size_of_large hb)
  · exact (coprime_base (prime_of_large ha) (size_of_large ha)).symm
  · exact (prime_of_large ha).coprime_iff_not_dvd.mpr (fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq (prime_of_large ha) (prime_of_large hb)).mp h))

/-- Fixing the mod-150 class costs exactly one choice of its residue. The
remaining product counts distinct residues modulo the common modulus. -/
theorem crt_product_le_rightRowsInClass {z n b₀ : ℕ} (hb₀ : b₀ < 150) :
    (∏ ℓ ∈ largePrimes z, (localAllowed n ℓ).card) ≤ (rightRowsInClass z n b₀).card := by
  let S : Finset ℕ := insert 150 (largePrimes z)
  let A (ℓ : ℕ) : Finset ℕ := if ℓ = 150 then {b₀} else localAllowed n ℓ
  let B : Finset (∀ ℓ ∈ S, ℕ) := S.pi A
  have hNonzero : ∀ ℓ ∈ S, ℓ ≠ 0 := by
    intro ℓ hℓ
    rcases mem_insert.mp hℓ with rfl | h
    · decide
    · exact (prime_of_large h).ne_zero
  have hPair : Set.Pairwise (S : Set ℕ) (Nat.Coprime on id) := moduli_pairwise z
  let payload (u : ∀ ℓ ∈ S, ℕ) (ℓ : ℕ) := if h : ℓ ∈ S then u ℓ h else 0
  let pick (u : ∀ ℓ ∈ S, ℕ) : ℕ := Nat.chineseRemainderOfFinset (payload u) id S hNonzero hPair
  have hSpec (u : ∀ ℓ ∈ S, ℕ) (ℓ : ℕ) (hℓ : ℓ ∈ S) : pick u ≡ u ℓ hℓ [MOD ℓ] := by
    have h := (Nat.chineseRemainderOfFinset (payload u) id S hNonzero hPair).property ℓ hℓ
    simpa only [pick, payload, id, dite_eq_left hℓ] using h
  have hBound (u : ∀ ℓ ∈ S, ℕ) (hu : u ∈ B) (ℓ : ℕ) (hℓ : ℓ ∈ S) : u ℓ hℓ < ℓ := by
    have hMem := mem_pi.mp hu ℓ hℓ
    by_cases he : ℓ = 150
    · subst ℓ
      have heq : u 150 hℓ = b₀ := by simpa only [A, ite_eq_left rfl, mem_singleton] using hMem
      exact heq ▸ hb₀
    · have hIn : u ℓ hℓ ∈ localAllowed n ℓ := by simpa only [A, ite_eq_right he] using hMem
      exact mem_range.mp (mem_filter.mp hIn).1
  have hInj : Set.InjOn pick B := by
    intro u hu v hv hEq
    funext ℓ hℓ
    exact ((hSpec u ℓ hℓ).symm.trans (hEq.symm ▸ hSpec v ℓ hℓ)).eq_of_lt_of_lt
      (hBound u hu ℓ hℓ) (hBound v hv ℓ hℓ)
  have hMap : Set.MapsTo pick B (rightRowsInClass z n b₀) := by
    intro u hu
    have hLt := Nat.chineseRemainderOfFinset_lt_prod (payload u) id hNonzero hPair
    have hPickLt : pick u < rowModulus z := by
      simpa only [id, S, prod_insert (base_not_mem z), rowModulus] using hLt
    have hBase : 150 ∈ S := mem_insert_self _ _
    have hAt : u 150 hBase = b₀ := by
      simpa only [A, ite_eq_left rfl, mem_singleton] using mem_pi.mp hu 150 hBase
    have hBaseVal : pick u % 150 = b₀ :=
      (show pick u % 150 = u 150 hBase % 150 from hSpec u _ hBase).trans
        (by rw [hAt, Nat.mod_eq_of_lt hb₀])
    refine mem_filter.mpr ⟨mem_range.mpr hPickLt, hBaseVal, ?_⟩
    intro ℓ hℓ
    have hℓS : ℓ ∈ S := mem_insert_of_mem hℓ
    have hne : ℓ ≠ 150 := fun h => base_not_mem z (h ▸ hℓ)
    have huLoc : u ℓ hℓS ∈ localAllowed n ℓ := by
      simpa only [A, ite_eq_right hne] using mem_pi.mp hu ℓ hℓS
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hSpec u ℓ hℓS)]
    exact (mem_filter.mp huLoc).2
  calc
    _ = B.card := by
      symm
      rw [show B = S.pi A from rfl, card_pi, show S = insert 150 (largePrimes z) from rfl,
        prod_insert (base_not_mem z), show (A 150).card = 1 by simp [A], one_mul]
      exact prod_congr rfl fun ℓ hℓ => by
        have hne : ℓ ≠ 150 := fun h => base_not_mem z (h ▸ hℓ)
        simp only [A, ite_eq_right hne]
    _ ≤ _ := card_le_card_of_injOn pick hMap hInj

theorem product_le_rightRowsInClass {z n b₀ : ℕ} (hb₀ : b₀ < 150) :
    (∏ ℓ ∈ largePrimes z, (ℓ - 6)) ≤ (rightRowsInClass z n b₀).card :=
  (prod_le_prod fun ℓ _ => localAllowed_card_lower n ℓ).trans (crt_product_le_rightRowsInClass hb₀)

theorem product_le_rightRows (z n : ℕ) : (∏ ℓ ∈ largePrimes z, (ℓ - 6)) ≤ (rightRows z n).card := by
  apply product_le_rightRowsInClass
  unfold chosenRight150 ChenNearRightRows.smallRight
  split <;> decide

private theorem paired_coprime_prime {n a b ℓ : ℕ} (hPrime : ℓ.Prime)
    (hSum : a + b ≡ n [MOD ℓ]) (hb : (b : ZMod ℓ) ∉ forbidden n ℓ) :
    (a * (a + 2) * b * (b + 2)).Coprime ℓ := by
  let : Fact ℓ.Prime := ⟨hPrime⟩
  simp only [forbidden, mem_insert, mem_singleton, not_or] at hb
  obtain ⟨hb0, hb2, _, _, hbn, hbn2⟩ := hb
  have he : (a : ZMod ℓ) + (b : ZMod ℓ) = (n : ZMod ℓ) := by
    simpa only [Nat.cast_add] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hSum
  have ha0 : (a : ZMod ℓ) ≠ 0 := by
    intro h
    exact hbn (by simpa only [h, zero_add] using he)
  have ha2 : (a : ZMod ℓ) + 2 ≠ 0 := by
    intro h
    apply hbn2
    linear_combination he - h
  have hb2' : (b : ZMod ℓ) + 2 ≠ 0 := by
    intro h
    apply hb2
    linear_combination h
  refine (hPrime.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 ha2) hb0) hb2') hz

private theorem coprime_primorial_of_avoids {z t : ℕ} (hSmall : t.Coprime 30)
    (hLarge : ∀ ℓ ∈ largePrimes z, ¬ ℓ ∣ t) : t.Coprime (primorial z) := by
  apply Nat.coprime_of_dvd
  intro ℓ hp ht hz
  by_cases h7 : 7 ≤ ℓ
  · have hLe := hp.dvd_primorial_iff.mp hz
    exact hLarge ℓ (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hLe, hp⟩, h7⟩) ht
  · have h30 : ℓ ∣ 30 := by
      have hlo := hp.two_le
      interval_cases ℓ <;> first | decide | norm_num at hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨ℓ, hp, ht, h30⟩) hSmall

/-- The row can be sent directly to `ChenPowerRows`. Each representation in
that same right class retains both shifted roughness conditions. -/
theorem rightRow_certificate {z n b : ℕ} (hn : n % 6 = 4) (hb : b ∈ rightRows z n) :
    let D := rowModulus z
    let a := (n + D - b) % D
    ChenPowerRows.admissible D n a b ∧ ∀ q : ℕ, q % D = b →
      q % 6 = 5 ∧ (q + 6).Coprime (primorial z) ∧ (stripFive (q + 8)).Coprime (primorial z) := by
  dsimp only
  let D := rowModulus z
  let a := (n + D - b) % D
  let i : Fin 150 := ⟨n % 150, Nat.mod_lt _ (by decide)⟩
  have hi : i.val % 6 = 4 := by dsimp [i]; omega
  obtain ⟨hsum₀, hc₀, hc₆, hr₆, hr₂₅⟩ := ChenNearRightRows.small_table i hi
  let u := ChenNearRightRows.smallLeft i.val
  let v := ChenNearRightRows.smallRight i.val
  have hv : v < 150 := by dsimp [v, ChenNearRightRows.smallRight]; split <;> decide
  obtain ⟨hbRange, hbBase, hbAvoid⟩ := mem_filter.mp hb
  have hblt : b < D := mem_range.mp hbRange
  have hb150 : b ≡ v [MOD 150] := by
    change b % 150 = v % 150
    exact hbBase.trans (Nat.mod_eq_of_lt hv).symm
  have hSum : a + b ≡ n [MOD D] := by
    have h := (Nat.mod_modEq (n + D - b) D).add_right b
    rw [Nat.sub_add_cancel (by omega : b ≤ n + D)] at h
    exact h.trans (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm
  have ha150 : a ≡ u [MOD 150] := hb150.add_right_cancel
    ((hSum.of_dvd (base_dvd_rowModulus z)).trans (show n ≡ u + v [MOD 150] from hsum₀))
  have hPairSmall := ChenAllResidueRows.coprime_of_congruent
    (ChenNearRightRows.four_congruent ha150 hb150) hc₀
  have hPairLarge : (a * (a + 2) * b * (b + 2)).Coprime (∏ ℓ ∈ largePrimes z, ℓ) :=
    Nat.Coprime.prod_right (fun ℓ hℓ => paired_coprime_prime (prime_of_large hℓ)
      (hSum.of_dvd (prime_dvd_rowModulus hℓ)) (hbAvoid ℓ hℓ))
  refine ⟨⟨Nat.mod_lt _ (rowModulus_pos z), hblt, hPairSmall.mul_right hPairLarge, hSum.symm⟩, ?_⟩
  intro q hq
  have hqD : q ≡ b [MOD D] := hq.trans (Nat.mod_eq_of_lt hblt).symm
  have hq150 := (hqD.of_dvd (base_dvd_rowModulus z)).trans hb150
  have hqSix : q % 6 = 5 := (show q % 6 = v % 6 from hq150.of_dvd (by decide)).trans hr₆
  have hq25 : (q + 8) % 25 = (v + 8) % 25 := (hq150.add_right 8).of_dvd (by decide)
  have hSmall6 : (q + 6).Coprime 30 := Nat.Coprime.of_dvd_right (by decide : 30 ∣ 150)
    (ChenAllResidueRows.coprime_of_congruent (hq150.add_right 6) hc₆)
  have hSmall8 := ChenAllResidueRows.stripped_small (t := q + 8) (by omega) (hq25 ▸ hr₂₅)
  have hqAvoid (ℓ : ℕ) (hℓ : ℓ ∈ largePrimes z) : (q : ZMod ℓ) ∉ forbidden n ℓ := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hqD.of_dvd (prime_dvd_rowModulus hℓ))]
    exact hbAvoid ℓ hℓ
  have hAvoid (ℓ : ℕ) (hℓ : ℓ ∈ largePrimes z) : ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ stripFive (q + 8) := by
    have h := hqAvoid ℓ hℓ
    simp only [forbidden, mem_insert, mem_singleton, not_or] at h
    obtain ⟨_, _, h6, h8, _, _⟩ := h
    constructor
    · intro hd
      apply h6
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      push_cast at hz
      linear_combination hz
    · intro hd
      apply h8
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans (ChenAllResidueRows.strip_dvd (q + 8)))
      push_cast at hz
      linear_combination hz
  exact ⟨hqSix, coprime_primorial_of_avoids hSmall6 (fun ℓ hℓ => (hAvoid ℓ hℓ).1),
    coprime_primorial_of_avoids hSmall8 (fun ℓ hℓ => (hAvoid ℓ hℓ).2)⟩

end ChenNearRowCRT

namespace ChenNearRowDensity

open Finset ChenNearRowCRT ChenNearRightMultiplicity
open scoped Classical

/-- Every target has a uniformly large set of distinct right classes. -/
theorem rightRows_log_six_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ z n : ℕ,
      c * (rowModulus z : ℝ) / Real.log ((z : ℝ) + 2) ^ 6 ≤ ((rightRows z n).card : ℝ) := by
  obtain ⟨C, hC, hProd⟩ := ChenSixRootDensity.six_root_nat_product_lower
  refine ⟨C / 150, by positivity, fun z n => ?_⟩
  calc
    _ = C * ((∏ ℓ ∈ largePrimes z, ℓ : ℕ) : ℝ) / Real.log ((z : ℝ) + 2) ^ 6 := by
      unfold rowModulus
      push_cast
      ring
    _ ≤ ((∏ ℓ ∈ largePrimes z, (ℓ - 6) : ℕ) : ℝ) := hProd z
    _ ≤ _ := Nat.cast_le.mpr (product_le_rightRows z n)

def rowFiber (S : Finset ℕ) (z b : ℕ) : Finset ℕ :=
  S.filter (fun q => q % rowModulus z = b)

theorem row_fiber_card_sum_le (z n : ℕ) (S : Finset ℕ) :
    (∑ b ∈ rightRows z n, (rowFiber S z b).card) ≤ S.card := by
  have hDisjoint : ((rightRows z n : Finset ℕ) : Set ℕ).PairwiseDisjoint (rowFiber S z) := by
    intro b _ b' _ hne
    apply disjoint_left.mpr
    intro q hq hq'
    exact hne ((mem_filter.mp hq).2.symm.trans (mem_filter.mp hq').2)
  rw [← card_biUnion hDisjoint]
  exact card_le_card (fun q hq => by
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp h).1)

/-- A uniform estimate `T / D` on all certified rows gives the same estimate
after summation with only six logarithms of the small-prime cutoff. -/
theorem card_ge_of_uniform_rows :
    ∃ c : ℝ, 0 < c ∧ ∀ (z n : ℕ) (S : Finset ℕ) (T : ℝ), 0 ≤ T →
      (∀ b ∈ rightRows z n, T / (rowModulus z : ℝ) ≤ ((rowFiber S z b).card : ℝ)) →
      c * T / Real.log ((z : ℝ) + 2) ^ 6 ≤ (S.card : ℝ) := by
  obtain ⟨c, hc, hCount⟩ := rightRows_log_six_lower
  refine ⟨c, hc, fun z n S T hT hRows => ?_⟩
  have hD : 0 < (rowModulus z : ℝ) := Nat.cast_pos.mpr (rowModulus_pos z)
  have hLog : 0 < Real.log ((z : ℝ) + 2) :=
    Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) z])
  calc
    _ = (c * (rowModulus z : ℝ) / Real.log ((z : ℝ) + 2) ^ 6) * (T / (rowModulus z : ℝ)) := by
      field_simp [hD.ne', hLog.ne']
    _ ≤ ((rightRows z n).card : ℝ) * (T / (rowModulus z : ℝ)) :=
      mul_le_mul_of_nonneg_right (hCount z n) (div_nonneg hT hD.le)
    _ = ∑ _b ∈ rightRows z n, T / (rowModulus z : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ rightRows z n, ((rowFiber S z b).card : ℝ) := sum_le_sum hRows
    _ ≤ _ := by exact_mod_cast row_fiber_card_sum_le z n S

theorem nearEndpoints_ge_of_uniform_rows :
    ∃ c : ℝ, 0 < c ∧ ∀ (z n : ℕ) (T : ℝ), 0 ≤ T →
      (∀ b ∈ rightRows z n, T / (rowModulus z : ℝ) ≤ ((rowFiber (nearEndpoints z n) z b).card : ℝ)) →
      c * T / Real.log ((z : ℝ) + 2) ^ 6 ≤ ((nearEndpoints z n).card : ℝ) := by
  obtain ⟨c, hc, h⟩ := card_ge_of_uniform_rows
  exact ⟨c, hc, fun z n => h z n (nearEndpoints z n)⟩

end ChenNearRowDensity

namespace ChenRightWindowLogTwo.Density

open ChenSquareSample ChenSquareSample.ChenMinor

open Finset Filter BrunCut RoughModel WindowModel SieveFourier ChenSieve
open scoped Topology

private theorem triple_nat_tends : Tendsto (fun N : ℕ => 3*N) atTop atTop :=
  tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun a ha => show n ≤ 3 * a by omega))

private theorem log_forbidden_admissible {n : ℕ} (hn : Nat.mod n 6 = 4) (p : ℕ) (hp : p.Prime) :
    (forbidden n p).card ≤ 4 ∧ localMass (forbidden n) p ≤ 4/5 := by
  have hcard : (forbidden n p).card ≤ 4 := by
    have h₁ := card_insert_le (0:ZMod p) ({-2,(n:ZMod p),(n:ZMod p)+2} : Finset (ZMod p))
    have h₂ := card_insert_le (-2:ZMod p) ({(n:ZMod p),(n:ZMod p)+2} : Finset (ZMod p))
    have h₃ := card_insert_le (n:ZMod p) ({(n:ZMod p)+2} : Finset (ZMod p))
    simp only [card_singleton] at h₃
    unfold forbidden
    omega
  refine ⟨hcard,?_⟩
  have hdec : 6*(n/6)+Nat.mod n 6 = n := Nat.div_add_mod n 6
  rw [hn] at hdec
  by_cases h2 : p=2
  · subst p
    have nc : (n:ZMod 2) = 0 := by
      exact (ZMod.natCast_eq_natCast_iff' n 0 2).mpr (by omega)
    have cc : (forbidden n 2).card = 1 := by unfold forbidden; rw [nc]; decide
    norm_num [localMass,cc]
  by_cases h3 : p=3
  · subst p
    have nc : (n:ZMod 3) = 1 := by
      exact (ZMod.natCast_eq_natCast_iff' n 1 3).mpr (by omega)
    have cc : (forbidden n 3).card = 2 := by unfold forbidden; rw [nc]; decide
    norm_num [localMass,cc]
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 5 ≤ p)
  change ((forbidden n p).card:ℝ)/(p:ℝ) ≤ 4/5
  rw [div_le_div_iff₀ (by linarith : (0:ℝ)<p) (by norm_num)]
  have hc : ((forbidden n p).card:ℝ) ≤ 4 := by exact_mod_cast hcard
  linarith


private theorem log_density_nonnegative (R : (p : ℕ) → Finset (ZMod p)) (z : ℕ)
    (hr : ∀ p,p.Prime → localMass R p≤4/5) : 0≤density R z := by
  apply prod_nonneg
  intro p hp
  linarith only [hr p (Nat.prime_of_mem_primesLE hp)]


theorem uniform_log_density :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ B w T : ℕ, w ≤ B → T % 6 = 4 →
      1 / (K * (1 + Real.log ((B : ℝ) + 1))) ^ 20 ≤ density (forbidden T) w := by
  obtain ⟨K, hK, hKbound⟩ := prime_product_band
  refine ⟨K, hK, ?_⟩
  intro B w T hw hT
  have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let V := density (forbidden T) w
  have hV : 0 ≤ V := log_density_nonnegative _ _ (fun p hp => (log_forbidden_admissible hT p hp).2)
  have hzero : density (forbidden T) 0 = 1 := by simp [density]
  have hcut := density_cut (forbidden T) (Nat.zero_le w) (log_forbidden_admissible hT)
  rw [hzero] at hcut
  have hlogB : 0 ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
  have hlogW : Real.log ((w : ℝ) + 1) ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hw 1)
  have hband : primeProduct (w.primesLE \ (0 : ℕ).primesLE) ≤ K * (1 + Real.log ((B : ℝ) + 1)) := by
    have h := hKbound w 0 (Nat.zero_le w)
    simp only [Nat.cast_zero, zero_add, Real.log_one, add_zero, div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have hprod : 0 ≤ primeProduct (w.primesLE \ (0 : ℕ).primesLE) := by
    unfold primeProduct
    apply Finset.prod_nonneg
    intro p hp
    have hp' := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have hpos : 0 < (p : ℝ) - 1 := by linarith
    positivity
  apply (div_le_iff₀ (show 0 < (K * (1 + Real.log ((B : ℝ) + 1))) ^ 20 by positivity)).mpr
  exact hcut.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hprod hband 20) hV)

end ChenRightWindowLogTwo.Density

namespace ChenRightWindowLogTwo.Density

open ChenSquareSample ChenSquareSample.ChenMinor

open Finset BrunCut RoughModel WindowModel SieveFourier ChenSieve

noncomputable section

private def quarticLoss (p : ℕ) : ℝ := 8 / ((p : ℝ) - 1) ^ 2

private theorem quartic_loss_sum_le (w : ℕ) :
    (∑ p ∈ Finset.Icc 20 w, quarticLoss p) ≤ (4 : ℝ) / 9 := by
  by_cases hw : 20 ≤ w
  · let g (p : ℕ) : ℝ := -(8 / ((p : ℝ) - 2))
    calc
      _ ≤ ∑ p ∈ Finset.Icc 20 w, (g (p + 1) - g p) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp20 : (20 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
        have hp₂ : 0 < (p : ℝ) - 2 := by linarith
        have hp₁ : 0 < (p : ℝ) - 1 := by linarith
        have hv : ((p + 1 : ℕ) : ℝ) - 2 = (p : ℝ) - 1 := by push_cast; ring
        have hd : g (p + 1) - g p = 8 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) := by
          simp only [g, hv]
          field_simp [hp₁.ne', hp₂.ne']
          ring
        rw [hd, quarticLoss]
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hp₂ hp₁)
          (by nlinarith only [hp₁])
      _ = g (w + 1) - g 20 := Finset.sum_Icc_sub hw g
      _ ≤ _ := by
        have hw20 : (20 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
        have h := div_nonneg (show (0 : ℝ) ≤ 8 by norm_num)
          (show 0 ≤ ((w + 1 : ℕ) : ℝ) - 2 by push_cast; linarith)
        change -(8 / ((↑(w + 1) : ℝ) - 2)) - -(8 / ((20 : ℝ) - 2)) ≤ (4 : ℝ) / 9
        norm_num
        push_cast at h
        linarith only [h]
  · rw [Finset.Icc_eq_empty_of_lt (by omega : w < 20), Finset.sum_empty]
    norm_num

private theorem one_sub_sum_le_prod (s : Finset ℕ) (g : ℕ → ℝ)
    (h₀ : ∀ p ∈ s, 0 ≤ g p) (h₁ : ∀ p ∈ s, g p ≤ 1) :
    1 - ∑ p ∈ s, g p ≤ ∏ p ∈ s, (1 - g p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp₀ := h₀ p (Finset.mem_insert_self p s)
    have hp₁ := h₁ p (Finset.mem_insert_self p s)
    have hs₀ : ∀ j ∈ s, 0 ≤ g j := fun j hj => h₀ j (Finset.mem_insert_of_mem hj)
    have hs₁ : ∀ j ∈ s, g j ≤ 1 := fun j hj => h₁ j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    calc
      _ ≤ (1 - g p) * (1 - ∑ j ∈ s, g j) := by
        nlinarith only [mul_nonneg hp₀ (Finset.sum_nonneg hs₀)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs₀ hs₁) (sub_nonneg.mpr hp₁)

private theorem quartic_local (T p : ℕ) (hp : 20 ≤ p) :
    1 - quarticLoss p ≤ (1 - localMass (forbidden T) p) * (1 + 1 / ((p : ℝ) - 1)) ^ 4 := by
  have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hp₁ : 0 < (p : ℝ) - 1 := by linarith
  have hc : (forbidden T p).card ≤ 4 := by
    have c₁ := Finset.card_insert_le (0 : ZMod p) ({-2, (T : ZMod p), (T : ZMod p) + 2} : Finset (ZMod p))
    have c₂ := Finset.card_insert_le (-2 : ZMod p) ({(T : ZMod p), (T : ZMod p) + 2} : Finset (ZMod p))
    have c₃ := Finset.card_insert_le (T : ZMod p) ({(T : ZMod p) + 2} : Finset (ZMod p))
    simp only [Finset.card_singleton] at c₃
    unfold forbidden
    omega
  have hm : localMass (forbidden T) p ≤ 4 / (p : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hc) hp₀.le
  let u : ℝ := 1 / ((p : ℝ) - 1)
  have hu₀ : 0 ≤ u := one_div_nonneg.mpr hp₁.le
  have hu : u ≤ (1 : ℝ) / 6 := by
    apply (div_le_iff₀ hp₁).mpr
    linarith
  have hu₂ : u ^ 2 ≤ (1 : ℝ) / 36 := by
    calc
      _ ≤ ((1 : ℝ) / 6) ^ 2 := pow_le_pow_left₀ hu₀ hu 2
      _ = _ := by norm_num
  have hu₃ : u ^ 3 ≤ (1 / 6 : ℝ) * u ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]
  have hu₄ : u ^ 4 ≤ (1 / 36 : ℝ) * u ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu₂ (sq_nonneg u)]
  have hLoss : quarticLoss p = 8 * u ^ 2 := by
    simp only [quarticLoss, u, div_pow, one_pow, mul_one_div]
  have hIdentity : (1 - 4 / (p : ℝ)) * (1 + u) ^ 4 =
      1 - 6 * u ^ 2 - 8 * u ^ 3 - 3 * u ^ 4 := by
    dsimp [u]
    field_simp [hp₀.ne', hp₁.ne']
    ring
  change 1 - quarticLoss p ≤ (1 - localMass (forbidden T) p) * (1 + u) ^ 4
  calc
    _ ≤ (1 - 4 / (p : ℝ)) * (1 + u) ^ 4 := by
      rw [hLoss, hIdentity]
      nlinarith only [hu₃, hu₄, sq_nonneg u]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hm 1) (by positivity)

private theorem uniform_log_density_four_constant :
    ∃ c : ℝ, 0 < c ∧ ∀ B w T : ℕ, w ≤ B → T % 6 = 4 →
      c / (1 + Real.log ((B : ℝ) + 1)) ^ 4 ≤ density (forbidden T) w := by
  obtain ⟨K₀, hK₀, hSmall⟩ := uniform_log_density
  obtain ⟨K, hK, hBand⟩ := prime_product_band
  let c₁ : ℝ := 1 / (K₀ * (1 + Real.log ((19 : ℝ) + 1))) ^ 20
  have hK₀pos : 0 < K₀ := zero_lt_one.trans_le hK₀
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨c₁ / 2 / K ^ 4, by positivity, ?_⟩
  intro B w T hwB hT
  let y := min w 19
  let S := y.primesLE
  let A := w.primesLE \ S
  let ratio (p : ℕ) : ℝ := (1 - localMass (forbidden T) p) * (1 + 1 / ((p : ℝ) - 1)) ^ 4
  have hS : S ⊆ w.primesLE := Nat.primesLE_mono (min_le_left _ _)
  have hA : A ⊆ Finset.Icc 20 w := by
    intro p hp
    obtain ⟨hpw, hpS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpw, hpPrime⟩ := Nat.mem_primesLE.mp hpw
    have hp20 : 20 ≤ p := by
      by_contra! h
      exact hpS (Nat.mem_primesLE.mpr ⟨le_min hpw (by omega), hpPrime⟩)
    exact Finset.mem_Icc.mpr ⟨hp20, hpw⟩
  have hLoss₀ (p : ℕ) : 0 ≤ quarticLoss p := by unfold quarticLoss; positivity
  have hLoss₁ (p : ℕ) (hp : p ∈ A) : quarticLoss p ≤ 1 := by
    have hp20 : (20 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp (hA hp)).1
    have hp₁ : 0 < (p : ℝ) - 1 := by linarith
    apply (div_le_iff₀ (sq_pos_of_pos hp₁)).mpr
    have hSq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19)
      (show (19 : ℝ) ≤ (p : ℝ) - 1 by linarith) 2
    norm_num at hSq ⊢
    linarith
  have hSum : (∑ p ∈ A, quarticLoss p) ≤ (4 : ℝ) / 9 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hA (fun p _ _ => hLoss₀ p)).trans (quartic_loss_sum_le w)
  have hTail : (1 : ℝ) / 2 ≤ ∏ p ∈ A, ratio p := by
    have h := one_sub_sum_le_prod A quarticLoss (fun p _ => hLoss₀ p) hLoss₁
    calc
      _ ≤ ∏ p ∈ A, (1 - quarticLoss p) := by linarith only [hSum, h]
      _ ≤ _ := Finset.prod_le_prod₀ (fun p hp => sub_nonneg.mpr (hLoss₁ p hp))
        (fun p hp => quartic_local T p (Finset.mem_Icc.mp (hA hp)).1)
  have hRatio (s : Finset ℕ) : (∏ p ∈ s, ratio p) =
      (∏ p ∈ s, (1 - localMass (forbidden T) p)) * primeProduct s ^ 4 := by
    simp only [ratio, Finset.prod_mul_distrib, Finset.prod_pow, primeProduct]
  have hPrimeOne (z : ℕ) : 1 ≤ primeProduct z.primesLE := by
    unfold primeProduct
    apply Finset.one_le_prod₀
    intro p hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    linarith only [one_div_nonneg.mpr (show 0 ≤ (p : ℝ) - 1 by linarith)]
  have hSmall₁ : c₁ ≤ density (forbidden T) y := hSmall 19 y T (min_le_right _ _) hT
  have hSmallRatio : c₁ ≤ ∏ p ∈ S, ratio p := by
    rw [hRatio]
    change c₁ ≤ density (forbidden T) y * primeProduct y.primesLE ^ 4
    exact hSmall₁.trans (le_mul_of_one_le_right (hc₁.le.trans hSmall₁)
      (one_le_pow₀ (hPrimeOne y)))
  have hAdjusted : c₁ / 2 ≤ density (forbidden T) w * primeProduct w.primesLE ^ 4 := by
    have hMul := mul_le_mul hTail hSmallRatio hc₁.le ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hTail)
    rw [Finset.prod_sdiff hS, hRatio] at hMul
    calc
      c₁ / 2 = ((1 : ℝ) / 2) * c₁ := by ring
      _ ≤ _ := hMul
  have hDensity : 0 ≤ density (forbidden T) w := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h.le
      (pow_nonneg (zero_le_one.trans (hPrimeOne w)) 4)
    linarith only [hc₁, hAdjusted, hn]
  let L : ℝ := 1 + Real.log ((B : ℝ) + 1)
  have hLpos : 0 < L := by
    have hlog : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by
      linarith only [Nat.cast_nonneg (α := ℝ) B])
    dsimp [L]
    linarith
  have hlog : Real.log ((w : ℝ) + 1) ≤ Real.log ((B : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hwB 1)
  have hW : primeProduct w.primesLE ≤ K * L := by
    have hh := hBand w 0 (Nat.zero_le _)
    simp only [Nat.primesLE_zero, Finset.sdiff_empty, Nat.cast_zero, zero_add,
      Real.log_one, add_zero, div_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (show 1 + Real.log ((w : ℝ) + 1) ≤ L by
      dsimp [L]
      linarith only [hlog]) hKpos.le)
  change c₁ / 2 / K ^ 4 / L ^ 4 ≤ density (forbidden T) w
  rw [div_div, ← mul_pow]
  apply (div_le_iff₀ (show 0 < (K * L) ^ 4 by positivity)).mpr
  exact hAdjusted.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (hPrimeOne w)) hW 4) hDensity)

/-- A direct replacement for the twenty-power logarithmic lower bound. -/
theorem uniform_log_density_four :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ B w T : ℕ, w ≤ B → T % 6 = 4 →
      1 / (K * (1 + Real.log ((B : ℝ) + 1))) ^ 4 ≤ density (forbidden T) w := by
  obtain ⟨c, hc, h⟩ := uniform_log_density_four_constant
  let K := max (1 : ℝ) (1 / c)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K, hK, ?_⟩
  intro B w T hw hT
  have hProd : (1 : ℝ) ≤ c * K := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (le_max_right _ _)
  have hPow : K ≤ K ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hK (by decide : 1 ≤ 4)
  have hcK : (1 : ℝ) / K ^ 4 ≤ c :=
    (div_le_iff₀ (pow_pos hKpos _)).mpr
      (hProd.trans (mul_le_mul_of_nonneg_left hPow hc.le))
  rw [mul_pow, ← div_div]
  exact (div_le_div_of_nonneg_right hcK (pow_nonneg (by
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ (B : ℝ) + 1 by
      linarith only [Nat.cast_nonneg (α := ℝ) B])
    linarith) _)).trans (h B w T hw hT)

end
end ChenRightWindowLogTwo.Density

namespace ChenRightWindowLogTwo

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.WindowModel
open scoped Classical Topology

noncomputable def scaleLog (N : ℕ) : ℝ := 1 + Real.log (((3 * N : ℕ) : ℝ) + 1)

theorem scale_log_pos (N : ℕ) : 0 < scaleLog N := by
  unfold scaleLog
  have h := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (3 * N)))
  linarith

theorem scale_log_ge_block_log (N : ℕ) : Real.log ((3 * N : ℕ) : ℝ) ≤ scaleLog N := by
  by_cases hN : N = 0
  · simp [hN, scaleLog]
  have hPos : 0 < ((3 * N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := Real.log_le_log hPos (show ((3 * N : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) + 1 by linarith)
  unfold scaleLog
  linarith

theorem eventually_scale_log_pow_le (k : ℕ) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, scaleLog N ^ k ≤ c * (N : ℝ) ^ ε := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hSmall := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).bound
    (show 0 < c / (4 : ℝ) ^ k by positivity)
  filter_upwards [hCast.eventually hSmall, hLog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with N hSmallN hLogN hN
  change 1 ≤ Real.log (N : ℝ) at hLogN
  change ‖Real.log (N : ℝ) ^ (k : ℝ)‖ ≤ c / (4 : ℝ) ^ k * ‖(N : ℝ) ^ ε‖ at hSmallN
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hLogN) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hSmallN
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNPos : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hArg : ((3 * N : ℕ) : ℝ) + 1 ≤ 4 * (N : ℝ) := by push_cast; linarith
  have hLogLe := Real.log_le_log (show 0 < ((3 * N : ℕ) : ℝ) + 1 by positivity) hArg
  rw [Real.log_mul (by norm_num) hNPos.ne'] at hLogLe
  have hLog₄ : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have hDen : scaleLog N ≤ 4 * Real.log (N : ℝ) := by
    unfold scaleLog
    linarith only [hLogLe, hLog₄, hLogN]
  calc
    _ ≤ (4 * Real.log (N : ℝ)) ^ k := pow_le_pow_left₀ (scale_log_pos N).le hDen _
    _ = (4 : ℝ) ^ k * Real.log (N : ℝ) ^ k := mul_pow ..
    _ ≤ (4 : ℝ) ^ k * (c / (4 : ℝ) ^ k * (N : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_left hSmallN (by positivity)
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (4 : ℝ) ^ k ≠ 0)]

private def twinRoots (p : ℕ) : Finset (ZMod p) := {0, -2}

private theorem twin_roots_card_two {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    (twinRoots p).card = 2 := by
  have hNe : (0 : ZMod p) ≠ -2 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by
      linear_combination h
    exact h₂ ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp ((ZMod.natCast_eq_zero_iff _ _).mp h'))
  rw [twinRoots, card_insert_of_notMem (by simpa only [mem_singleton] using hNe), card_singleton]

private theorem twin_roots_admissible (p : ℕ) (hp : p.Prime) :
    (twinRoots p).card ≤ 4 ∧ localMass twinRoots p ≤ 4 / 5 := by
  by_cases h₂ : p = 2
  · subst p
    have h : (twinRoots 2).card = 1 := by decide
    norm_num [h, localMass]
  have hCard := twin_roots_card_two hp h₂
  rw [localMass, hCard]
  have h₃ : (3 : ℝ) ≤ p := by exact_mod_cast (by have := hp.two_le; omega : 3 ≤ p)
  refine ⟨by decide, (div_le_iff₀ (show (0 : ℝ) < p by linarith)).mpr ?_⟩
  push_cast
  linarith

private theorem twin_factor_le (p : ℕ) (hp : p.Prime) :
    (1 - localMass twinRoots p) * (1 + 1 / ((p : ℝ) - 1)) ^ 2 ≤ if p = 2 then 2 else 1 := by
  by_cases h₂ : p = 2
  · subst p
    have h : (twinRoots 2).card = 1 := by decide
    norm_num [h, localMass]
  rw [ite_eq_right h₂, localMass, twin_roots_card_two hp h₂]
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hPos : 0 < (p : ℝ) := by linarith
  have hM : 0 < (p : ℝ) - 1 := by linarith
  have hEq : (1 - 2 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ^ 2 =
      1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    field_simp [hPos.ne', hM.ne']
    ring
  change (1 - 2 / (p : ℝ)) * (1 + 1 / ((p : ℝ) - 1)) ^ 2 ≤ 1
  rw [hEq]
  have := one_div_nonneg.mpr (sq_nonneg ((p : ℝ) - 1))
  linarith

private theorem twin_density_le (w : ℕ) (hw : 2 ≤ w) :
    density twinRoots w ≤ 2 / (Real.log ((w : ℝ) + 1)) ^ 2 := by
  have hTwo : (2 : ℕ) ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hw, by decide⟩
  have hProdLe := prod_le_prod₀ (s := w.primesLE)
    (f := fun p => (1 - localMass twinRoots p) * (1 + 1 / ((p : ℝ) - 1)) ^ 2)
    (g := fun p => if p = 2 then 2 else 1) (fun p hp =>
      mul_nonneg (by linarith only [(twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]) (sq_nonneg _))
    (fun p hp => twin_factor_le p (Nat.prime_of_mem_primesLE hp))
  have hTwoProd : (∏ p ∈ w.primesLE, (if p = 2 then (2 : ℝ) else 1)) = 2 := by
    classical
    rw [← insert_erase hTwo, prod_insert (notMem_erase _ _), ite_eq_left rfl]
    have hRest : (∏ p ∈ w.primesLE.erase 2, (if p = 2 then (2 : ℝ) else 1)) = 1 :=
      prod_eq_one fun p hp => ite_eq_right (mem_erase.mp hp).1
    simp [hRest]
  rw [prod_mul_distrib, Finset.prod_pow, hTwoProd] at hProdLe
  change density twinRoots w * primeProduct w.primesLE ^ 2 ≤ 2 at hProdLe
  have hLog : 0 < Real.log ((w : ℝ) + 1) := Real.log_pos (by
    have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
    linarith)
  have hDen : 0 ≤ density twinRoots w := prod_nonneg fun p hp => by
    linarith only [(twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]
  apply (le_div_iff₀ (sq_pos_of_pos hLog)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog.le (log_le_prime_product w) 2) hDen).trans hProdLe

private theorem primes_eq (w : ℕ) : FareyBrun.primes w = w.primesLE := by
  ext p
  simp only [FareyBrun.primes, mem_filter, mem_Icc, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.two_le, h.1⟩, h.2⟩⟩

private theorem clean_pair_card_le (N w : ℕ) (hw : 2 ≤ w) :
    (((Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2))).card : ℝ) ≤
      4 * ((N : ℝ) + 1) * density twinRoots w + ((w : ℝ) ^ 1040) ^ 2 := by
  have hs : (Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2)) ⊆
      sifted twinRoots w N (2 * N) := by
    intro n hn
    obtain ⟨hn, hN, hN₂⟩ := mem_filter.mp hn
    obtain ⟨hLo, hHi⟩ := mem_Ioc.mp hn
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hLo.le, hHi⟩, ?_⟩
    intro p hp hBad
    rw [primes_eq] at hp
    simp only [twinRoots, mem_insert, mem_singleton] at hBad
    rcases hBad with h | h
    · exact hN p hp ((ZMod.natCast_eq_zero_iff n p).mp h)
    · have h' : ((n + 2 : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; ring
      exact hN₂ p hp ((ZMod.natCast_eq_zero_iff _ p).mp h')
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  simpa only [show 2 * N - N + 1 = N + 1 by omega, Nat.cast_add_one, Nat.cast_pow,
    primes_eq, density] using
    (interval_upper twinRoots hw (lo := N) (hi := 2 * N) (by omega) twin_roots_admissible)

private theorem scale_log_le_twice_long_log {N : ℕ} (hL : 1 ≤ Real.log ((3 * N : ℕ) : ℝ)) :
    scaleLog N ≤ 2 * Real.log (((3 * N : ℕ) : ℝ) + 3) := by
  have hB : 0 < ((3 * N : ℕ) : ℝ) := by
    by_contra! hz
    have h := (Nat.cast_nonneg (α := ℝ) (3 * N)).antisymm hz
    rw [← h, Real.log_zero] at hL
    norm_num at hL
  have hLong := Real.log_le_log hB
    (show ((3 * N : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) + 3 by linarith)
  have hShift := Real.log_le_log (show 0 < ((3 * N : ℕ) : ℝ) + 1 by positivity)
    (show ((3 * N : ℕ) : ℝ) + 1 ≤ ((3 * N : ℕ) : ℝ) + 3 by linarith)
  unfold scaleLog
  linarith

/-- The genuine Chen weight keeps only two rough linear forms. Its total mass
in the original block has one full logarithm in the denominator. -/
theorem genuine_block_mass {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ w : ℕ,
      2 ≤ w → w ≤ FareyBrun.cut (2 * N) 131072 →
      ρ * Real.log (((3 * N : ℕ) : ℝ) + 3) ≤ Real.log (w : ℝ) →
      (∑ n ∈ Ioc N (2 * N), genuine (3 * N) w n) ≤ C * (N : ℝ) / scaleLog N := by
  let C : ℝ := 64 / ρ ^ 2 + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with N hN hLogN hPower w hw hCut hRough
  change 1 ≤ Real.log (N : ℝ) at hLogN
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNPos : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hD := scale_log_pos N
  have hBLog : 1 ≤ Real.log ((3 * N : ℕ) : ℝ) :=
    hLogN.trans (Real.log_le_log hNPos (Nat.cast_le.mpr (by omega)))
  have hCutR : (w : ℝ) ≤ (((2 * N : ℕ) : ℝ)) ^ (1 / 131072 : ℝ) :=
    (Nat.cast_le.mpr hCut).trans (Nat.floor_le (by positivity))
  have hErr : ((w : ℝ) ^ 1040) ^ 2 ≤ (N : ℝ) / scaleLog N ^ 2 := by
    have hBase : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N)
    have hBasePos := zero_lt_one.trans_le hBase
    have hError₁ : ((w : ℝ) ^ 1040) ^ 2 ≤ (((2 * N : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← pow_mul]
      refine (pow_le_pow_left₀ (Nat.cast_nonneg w) hCutR _).trans ?_
      rw [← Real.rpow_mul_natCast hBasePos.le]
      exact Real.rpow_le_rpow_of_exponent_le hBase (by norm_num)
    have hError₂ : ((2 * N : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hNPos.le]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      simpa using h
    refine (hError₁.trans hError₂).trans ((le_div_iff₀ (sq_pos_of_pos hD)).mpr ?_)
    calc
      _ ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hPower (by positivity)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ = _ := by rw [← Real.rpow_add hNPos]; norm_num
  have hShortLog : (ρ / 2) * scaleLog N ≤ Real.log ((w : ℝ) + 1) := by
    have hL : Real.log (w : ℝ) ≤ Real.log ((w : ℝ) + 1) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < w)) (by linarith)
    have hRough' := hRough.trans hL
    have h := mul_le_mul_of_nonneg_left (scale_log_le_twice_long_log hBLog) (half_pos hρ).le
    linarith only [hRough', h]
  have hDensity : density twinRoots w ≤ 2 / ((ρ / 2) * scaleLog N) ^ 2 := by
    refine (twin_density_le w hw).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by positivity))
      (pow_le_pow_left₀ (by positivity) hShortLog _)
  let A := (Ioc N (2 * N)).filter (fun n => Clean w n ∧ Clean w (n + 2))
  have hDensityNonneg : 0 ≤ density twinRoots w := prod_nonneg fun p hp => by
    linarith only [(twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]
  have hCard : (A.card : ℝ) ≤ C * (N : ℝ) / scaleLog N ^ 2 := by
    have hSize : 4 * ((N : ℝ) + 1) ≤ 8 * (N : ℝ) := by linarith
    calc
      _ ≤ 4 * ((N : ℝ) + 1) * density twinRoots w + ((w : ℝ) ^ 1040) ^ 2 :=
        clean_pair_card_le N w hw
      _ ≤ 8 * (N : ℝ) * (2 / ((ρ / 2) * scaleLog N) ^ 2) + (N : ℝ) / scaleLog N ^ 2 :=
        by linarith only [mul_le_mul hSize hDensity hDensityNonneg (by positivity), hErr]
      _ = _ := by
        dsimp [C]
        field_simp [hρ.ne', hD.ne']
        ring
  have hLogB : 0 ≤ Real.log ((3 * N : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hWeight : (∑ n ∈ Ioc N (2 * N), genuine (3 * N) w n) ≤ Real.log ((3 * N : ℕ) : ℝ) * (A.card : ℝ) := by
    have hEq : (∑ n ∈ A, genuine (3 * N) w n) = ∑ n ∈ Ioc N (2 * N), genuine (3 * N) w n := by
      apply sum_subset (filter_subset ..)
      intro n hn hn'
      by_contra hNonzero
      have hs := genuine_support hNonzero
      exact hn' (mem_filter.mpr ⟨hn, hs.2.2⟩)
    rw [← hEq]
    calc
      _ ≤ ∑ _n ∈ A, Real.log ((3 * N : ℕ) : ℝ) := sum_le_sum fun n _ => (genuine_bounds hLogB w n).2
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ Real.log ((3 * N : ℕ) : ℝ) * (A.card : ℝ) := hWeight
    _ ≤ scaleLog N * (C * (N : ℝ) / scaleLog N ^ 2) :=
      mul_le_mul (scale_log_ge_block_log N) hCard (by positivity) hD.le
    _ = _ := by field_simp [hD.ne']

end ChenRightWindowLogTwo

namespace ChenRightWindowLogTwo.Progressions

open Finset Filter
open ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open ChenRightWindowLogTwo
open scoped BigOperators Classical Topology

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.physical_presieve_mod
  ChenPrescribedProgressions.model_pair_lower_mod ChenPrescribedProgressions.square_density_mod
  ChenPrescribedProgressions.small_cut_mod_bound ChenPrescribedProgressions.coprime_of_prod
  ChenPrescribedProgressions.density_nonneg ChenPrescribedProgressions.debit_pair_mod
  ChenPrescribedProgressions.ind_nonneg ChenPrescribedProgressions.errorWeight_nonneg
  ChenPrescribedProgressions.tendsto_triple_nat
  ChenPrescribedProgressions.affine_admissible ChenPrescribedProgressions.admissible
  ChenPrescribedProgressions.pair_margin_mod ChenPrescribedProgressions.density_le_affine
  ChenPrescribedProgressions.lower_sieve_pair_asym ChenPrescribedProgressions.l2_conv_bound
  ChenPrescribedProgressions.fourier_mask from Conjectures.Goldbach.ChenPrescribedProgressions
open ChenPrescribedProgressions


set_option maxHeartbeats 800000 in
private theorem masked_logarithmic_block :
    ∃ κ c J G : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < c ∧ 1 ≤ J ∧ 0 < G ∧
      ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop,
        ∃ ν m u v : ℕ → ℝ,
          (∀ n, 0 ≤ ν n ∧ 0 ≤ m n ∧ 0 ≤ v n) ∧
          (∀ n, ν n ≠ 0 → 3 < n ∧ IsChen n) ∧
          (∀ n, m n + u n - v n ≤ ν n) ∧
          (∀ n, n ∉ Ioc N (2 * N) → u n = 0 ∧ ν n = 0 ∧ m n = 0) ∧
          (∀ n ∈ Ioc N (2 * N), |u n| ≤ (N : ℝ) ^ e ∧ |ν n + m n| ≤ (N : ℝ) ^ e) ∧
          FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
          (∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ)) ∧
          (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N ∧
          ∀ d a b T : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
            Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
            5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) →
            T % 6 = 4 → T % d = (a + b) % d →
            c * (Real.log ((3 * N : ℕ) : ℝ)) ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) /
                (J * scaleLog N) ^ 4 +
              pairValue T (ChenPrescribedProgressions.mask d a v) (ChenPrescribedProgressions.mask d b ν) +
              pairValue T (ChenPrescribedProgressions.mask d b v) (ChenPrescribedProgressions.mask d a m) ≤
              pairValue T (ChenPrescribedProgressions.mask d a m) (ChenPrescribedProgressions.mask d b m) := by
  obtain ⟨c₀, η, τ, K, hc₀, hη, hη', hτ, hτ', hpositive⟩ := positive_parameters
  obtain ⟨Cw, c, hCw, hc, hwindows⟩ := physical_block
  obtain ⟨C₀, D, hC₀, hphys⟩ := ChenPrescribedProgressions.physical_presieve_mod 2
  obtain ⟨U, s, hU, hmeans⟩ := mean_parameters
  let σ := τ / 32
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσ' : σ ≤ 1 / 32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ, hκ, hκ', hmedium⟩ := medium_fourier hσ hσ'
  let b := D + 3
  let A := U + Cw
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCw, hU]
  let j := min (κ / 4) (min (η / 16) (τ / 16))
  have hj : 0 < j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨q, rank⟩ := (choose_rank hc hCw hc₀ (show 0 < 2 * C₀ by positivity) hA hj b s D).exists
  obtain ⟨hq, hθ, hθloss, hθ₁, hα, hα', hℓ, hℓγ, hℓj, hC, hδ, hδ', hbudget⟩ := rank
  let θ := rankTheta q
  let α := rankAlpha q
  let ℓ := rankExtent b q
  let C := A * (q : ℝ) ^ s
  let G := 5 * C ^ 3
  let a₀ := c₀ * α ^ 2
  let δ := rankError Cw c q
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hG : 0 < G := by dsimp only [G]; positivity
  have ha : 0 < a₀ := mul_pos hc₀ (sq_pos_of_pos hα)
  have hα₁ : α ≤ 1 := by change 2 * α < 1 / 262144 at hα'; linarith only [hα']
  have hℓκ : ℓ < κ / 4 := hℓj.trans_le (min_le_left ..)
  have hℓη : ℓ < η / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hℓτ : ℓ < τ / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_right ..))
  let ρ := min (α / 2) (min (η / 32) (τ / 32))
  have hρ : 0 < ρ := lt_min (half_pos hα) (lt_min (by positivity) (by positivity))
  have hρα : ρ < α := (min_le_left ..).trans_lt (half_lt_self hα)
  have hρη : ρ ≤ η / 32 := (min_le_right ..).trans (min_le_left ..)
  have hρτ : ρ ≤ τ / 32 := (min_le_right ..).trans (min_le_right ..)
  have hρ' : ρ ≤ 1 / 32 := by linarith only [hρη, hη']
  obtain ⟨W₀, hcore⟩ := hwindows hq hθloss hθ₁
  let W := max W₀ K
  have hW : W₀ ≤ W := le_max_left ..
  have hWK : K ≤ W := le_max_right ..
  have hinc : U * (q : ℝ) ^ s ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw)) (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw ≤ C :=
    (le_add_of_nonneg_left (zero_le_one.trans hU)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hq)))
  have hnum := fourier_scales (q := q) (b := b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ (le_refl σ) hℓ.le hℓη hℓτ
  obtain ⟨k, hk, hk', hrows⟩ := fourier_rows (q := q) (b := b) (η := η) (τ := τ) hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hγ : 0 < arcExponent q := div_pos hθ (by norm_num)
  have hγ' : arcExponent q ≤ 1 / 128 := by
    unfold arcExponent; unfold GoldbachPintzScales.loss at hθloss; linarith only [hθloss]
  have hα₂ : rankAlpha q ≤ 1 / 32 := by linarith only [hα']
  obtain ⟨v, hv, hv', hfour⟩ := block_fourier (q := q) (b := b) (η := η) (τ := τ) hk hk' hC hγ hγ' hα hα₂
  obtain ⟨J, hJ, hDensity⟩ := ChenRightWindowLogTwo.Density.uniform_log_density_four
  obtain ⟨G₁, hG₁, hMass⟩ := genuine_block_mass hα
  refine ⟨v, a₀ ^ 2 / 128, J, G₁, hv, hv', by positivity, hJ, hG₁, ?_⟩
  intro e he
  let ε := a₀ ^ 2 / (512 * (G + 1))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  filter_upwards [small_bounds hq hθ₁ hα' hℓγ W, ChenPrescribedProgressions.tendsto_triple_nat.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q := q) hη hη' hτ hτ' hα' K, hnum, hcore, hrows, hfour,
    block_energy (η := η) (τ := τ) (b := b) (q := q) he hC hδ hδ',
    ChenPrescribedProgressions.tendsto_triple_nat.eventually hphys, ChenPrescribedProgressions.model_pair_lower_mod,
    ChenPrescribedProgressions.tendsto_triple_nat.eventually (ChenPrescribedProgressions.square_density_mod hε),
    ChenPrescribedProgressions.small_cut_mod_bound hα', eventually_ge_atTop (5 : ℕ), hMass]
    with N sm sc sb₀ fs₀ physical rows fft energy hb₀ hm₀ hs₀ hcutm hN mass
  let B := 3 * N
  let w := smallCut B q
  let z := roughCut B η
  let y := middleCut B τ
  let m := modelScalar B q η τ
  let L := Real.log B
  have hB : 1 < B := by dsimp only [B]; omega
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hBN : B ≤ 4 * N := by dsimp only [B]; omega
  have hNB : N ≤ B := by dsimp only [B]; omega
  have hBplus : 2 * N + 2 ≤ B := by dsimp only [B]; omega
  have sb : SieveBounds N B q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hq hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have co : CoreBounds N B q b η τ C δ := physical b W K η τ C hW sm sc sb hCW hδ' hA' hU' hV'
  have hf := fft W K δ sm sb co hA' hU' hV'
    (rows W K C sm sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  have hm : a₀ * L ≤ m := hpositive hB hα sm sc sb
  have hm' := (mul_nonneg ha.le hL).trans hm
  have hegy := energy W sm hm' co
  let ν := onBlock N (genuine B w)
  let gm := fun n => m * roughWeight (2 * N) w n
  let u := onBlock N (fun n => blockRaw B q b η τ n - blockCore B q b η τ n)
  let debit' := onBlock N (debit B z w b q C δ)
  have hw : 2 ≤ w := (show 2 ≤ max W 3 from (by decide : 2 ≤ 3).trans (le_max_right W 3)).trans sm.lower
  have hz : 0 < z := (show 0 < w by omega).trans_le sb.w_z
  refine ⟨ν, gm, u, debit', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, mul_nonneg hm' (rough_weight_bounds ..).1, ?_⟩
    · by_cases hn : n ∈ Ioc N (2 * N)
      · exact (genuine_bounds hL w n).1.trans_eq (show ν n = genuine B w n from ite_eq_left hn).symm
      · change 0 ≤ onBlock N (genuine B w) n; rw [onBlock, ite_eq_right hn]
    · by_cases hn : n ∈ Ioc N (2 * N)
      · rw [show debit' n = debit B z w b q C δ n from ite_eq_left hn]
        unfold debit squares
        exact add_nonneg (mul_nonneg (by positivity) (ChenPrescribedProgressions.errorWeight_nonneg hδ ..)) (mul_nonneg hL (ChenPrescribedProgressions.ind_nonneg _))
      · change 0 ≤ onBlock N (debit B z w b q C δ) n; rw [onBlock, ite_eq_right hn]
  · intro n hn
    have hg : genuine B w n ≠ 0 := by
      intro h; apply hn; by_cases h' : n ∈ Ioc N (2 * N) <;> simp [ν, onBlock, h', h]
    exact ⟨(genuine_support hg).1, (genuine_support hg).2.1⟩
  · intro n
    exact lower_on_block N B z w b q C δ (canonicalMean B q η τ) ((switchSieve B η).mean true w)
      (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·)) (primeProduct w.primesLE) _ _ co.lower co.approx n
  · intro n hn
    have hν : ν n = 0 := ite_eq_right hn
    have hgm : roughWeight (2 * N) w n = 0 := (rough_on_block N w n).trans (ite_eq_right hn)
    exact ⟨ite_eq_right hn, hν, by dsimp only [gm]; rw [hgm, mul_zero]⟩
  · intro n hn
    change |onBlock N _ n| ≤ _ ∧ _
    rw [onBlock, ite_eq_left hn]
    exact hegy n hn
  · exact hf.congr (fun n hn => (ite_eq_left hn).symm)
  · intro n
    change onBlock N (genuine B w) n ≤ L
    by_cases hn : n ∈ Ioc N (2 * N)
    · simpa only [onBlock, ite_eq_left hn] using (genuine_bounds hL w n).2
    · simpa only [onBlock, ite_eq_right hn] using hL
  · refine (le_of_eq ?_).trans (mass w hw sm.cutoff sm.small_log)
    exact sum_congr rfl (fun n hn => ite_eq_left hn)
  · intro d a b' T hd hdN ha' hb' hcop hlow hhigh hT hTd
    obtain ⟨hca, hca2, hcb, hcb2⟩ := ChenPrescribedProgressions.coprime_of_prod hcop
    have hdB32 : (d : ℝ) ≤ (B : ℝ) ^ (1 / 32 : ℝ) :=
      hdN.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hNB) (by norm_num))
    have hdB4 : (d : ℝ) ≤ (B : ℝ) ^ (1 / 4 : ℝ) :=
      hdB32.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num))
    have hdz : d ≤ z := Nat.cast_le.mp ((hdB32.trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by norm_num : (1 : ℝ) / 32 ≤ 1 / 16))).trans sb.z_min)
    obtain ⟨hcut2N, hcutB⟩ := hcutm d hd hdN
    let Vd := density (affineForbidden (forbidden T) a d) w
    have hV : 0 ≤ Vd := ChenPrescribedProgressions.density_nonneg _ _ (fun p hp => (ChenPrescribedProgressions.affine_admissible (forbidden T) a d (ChenPrescribedProgressions.admissible hT) p hp).2)
    have hmodel := hm₀ d a b' T w m hd hdN ha' hb' hcop hcut2N hlow hhigh hT hTd
    have hdebita := hb₀ d a T w b q ((partners B T w).filter (fun n => Nat.mod n d = a)) α δ
      hd hdB4 hca hca2 hT hw hcutB (le_refl b) Subset.rfl hα hα₁ sm.small_log hδ
    have hdebitb := hb₀ d b' T w b q ((partners B T w).filter (fun n => Nat.mod n d = b')) α δ
      hd hdB4 hcb hcb2 hT hw hcutB (le_refl b) Subset.rfl hα hα₁ sm.small_log hδ
    have hsquare := hs₀ d a T z w hd hdB32 hT (sb.w_z.trans sb.z_B) sb.z_min
    have hmargin := ChenPrescribedProgressions.pair_margin_mod (N := N) (B := B) (T := T) (w := w) (z := z) (b := b) (K := q) (D := D)
      (d := d) (a := a) (b' := b') C C₀ G a₀ δ α m
      hBplus hBN hz hd hdz hL hCp.le hC₀.le hG.le ha.le hδ hα hm co.scalar hV hmodel hdebita hdebitb hsquare hbudget
    have hden := hDensity B w T (sb.w_z.trans sb.z_B) hT
    change 1 / (J * scaleLog N) ^ 4 ≤ density (forbidden T) w at hden
    have hden' : 1 / (J * scaleLog N) ^ 4 ≤ Vd :=
      hden.trans (ChenPrescribedProgressions.density_le_affine (forbidden T) a d w (fun p hp => (ChenPrescribedProgressions.admissible hT p hp).2))
    have hgain : a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) / (J * scaleLog N) ^ 4 ≤
        a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) * Vd := by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hden'
          (show 0 ≤ a₀ ^ 2 / 128 * L ^ 2 * ((B : ℝ) / (d : ℝ)) by positivity)
    linarith only [hgain, hmargin]

end ChenRightWindowLogTwo.Progressions

namespace ChenNearRightUniformCut

open Finset Filter ChenNearRightRows ChenNearRightMultiplicity ChenNearRowCRT
open ChenQuantitativeBox39
open scoped Classical

private theorem modulus_le (z : ℕ) : rowModulus z ≤ 150 * primorial z := by
  apply Nat.mul_le_mul_left
  apply Nat.le_of_dvd (primorial_pos z)
  rw [primorial_eq_prod_primesLE]
  exact prod_dvd_prod_of_subset (largePrimes z) z.primesLE id (filter_subset ..)

private theorem fiber_contains_witnesses {X z n b : ℕ} (hn : n % 6 = 4)
    (hb : b ∈ rightRows z n) :
    witnesses (ChenPowerRows.scale X) n (rowModulus z) b ((n + rowModulus z - b) % rowModulus z) ⊆
      ChenNearRowDensity.rowFiber (ChenNearRightAbundance.centralNear X z n) z b := by
  obtain ⟨_, hEnd⟩ := rightRow_certificate hn hb
  intro q hq
  obtain ⟨hR, hBlock, hpBlock, hqChen, hpChen, hqb, _⟩ := mem_filter.mp hq
  obtain ⟨hSix, hSixRough, hEightRough⟩ := hEnd q hqb
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hR, ⟨hpChen.1, hpChen.2⟩,
    ⟨hqChen.1, hqChen.2⟩, hSix, ?_⟩, hBlock, hpBlock⟩, hqb⟩
  intro ℓ hPrime hCut
  exact ⟨avoids_prime_cut hSixRough hPrime hCut, avoids_prime_cut hEightRough hPrime hCut⟩

/-- Both constants are independent of the requested exponent loss. -/
theorem fixed_cut_almost_linear :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (((ChenPowerRows.window X).filter fun n =>
          ((ChenNearRightAbundance.centralNear X (sieveCut c X) n).card : ℝ) < (X : ℝ) ^ (1 - ε)).card : ℝ) ≤
            16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, hκ, hκ₁, hBoxes⟩ := box_few_witnesses
  obtain ⟨A, hA, hFibers⟩ := ChenNearRowDensity.card_ge_of_uniform_rows
  let θ := min (κ / 8) (1 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  obtain ⟨c, hc, hFit⟩ := primorial_fits hθ
  refine ⟨c, κ, hc, hκ, by linarith, ?_⟩
  intro ε hε
  let e := min (ε / 4) (1 / 4)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he₁ : e ≤ 1 := (min_le_right ..).trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hεsplit : e + 0 ≤ ε / 2 / 2 := by linarith only [show e ≤ ε / 4 from min_le_left ..]
  have hLarge := ((tendsto_rpow_atTop (show 0 < ε / 2 / 2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 6
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (120 : ℕ), hFit, hLarge,
    ChenRightWindowLogTwo.eventually_scale_log_pow_le 6 (half_pos hε) hA,
    ChenPowerRows.scale_tendsto.eventually (hBoxes e he)] with X hX hFitX hSix hLogX hRaw
  let z := sieveCut c X
  let D := rowModulus z
  let N := ChenPowerRows.scale X
  let T := (N : ℝ) ^ (1 - e) / 2
  let bad := fun a b : ℕ => fewTargets N D a b e
  let E := (ChenPowerRows.rows D).biUnion (fun ab => bad ab.1 ab.2)
  have hD : 1 ≤ D := rowModulus_pos z
  have hdX : (D : ℝ) ≤ (X : ℝ) ^ θ :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast modulus_le z).trans hFitX
  have hdN := ChenPowerRows.polynomial_rows_fit hX (min_le_right ..) hdX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hZX : (z : ℝ) ≤ X := calc
    (z : ℝ) ≤ (primorial z : ℝ) := Nat.cast_le.mpr le_primorial_self
    _ ≤ 150 * (primorial z : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) (primorial z)]
    _ ≤ (X : ℝ) ^ θ := hFitX
    _ ≤ X := (Real.rpow_le_rpow_of_exponent_le hx₁ ((min_le_right ..).trans
      (by norm_num : (1 / 64 : ℝ) ≤ 1))).trans_eq (Real.rpow_one _)
  have hLogPos : 0 < Real.log ((z : ℝ) + 2) := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) z])
  have hLog : Real.log ((z : ℝ) + 2) ≤ ChenRightWindowLogTwo.scaleLog X := by
    have hMul : ((3 * X : ℕ) : ℝ) = 3 * (X : ℝ) := by norm_num
    have hUpper := Real.log_le_log (by positivity : 0 < (z : ℝ) + 2)
      (show (z : ℝ) + 2 ≤ ((3 * X : ℕ) : ℝ) + 1 by rw [hMul]; linarith only [hx₁, hZX])
    unfold ChenRightWindowLogTwo.scaleLog
    linarith only [hUpper]
  have hDen := (pow_le_pow_left₀ hLogPos.le hLog 6).trans hLogX
  have hT : (X : ℝ) ^ (1 - ε / 2) ≤ T := by
    have hOne : ((1 : ℕ) : ℝ) ≤ (X : ℝ) ^ (0 : ℝ) := by simp
    simpa only [Nat.cast_one, mul_one] using
      ChenNearRightAbundance.scale_threshold hX (le_refl 1) he.le he₁ hεsplit hOne hSix
  have hFinal : (X : ℝ) ^ (1 - ε) ≤ A * T / (Real.log ((z : ℝ) + 2)) ^ 6 := by
    apply (le_div_iff₀ (pow_pos hLogPos 6)).mpr
    calc
      _ ≤ (X : ℝ) ^ (1 - ε) * (A * (X : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hDen (Real.rpow_nonneg hx.le _)
      _ = A * (X : ℝ) ^ (1 - ε / 2) := by
        rw [mul_left_comm, ← Real.rpow_add hx]
        congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hA.le
  have hSub : (ChenPowerRows.window X).filter (fun n =>
      ((ChenNearRightAbundance.centralNear X z n).card : ℝ) < (X : ℝ) ^ (1 - ε)) ⊆ E := by
    intro n hn
    obtain ⟨hWin, hFew⟩ := mem_filter.mp hn
    by_contra hOutside
    obtain ⟨hR, hLo, hHi, hn₆⟩ := ChenPowerRows.window_in_box hX hWin
    have hInFiber (b : ℕ) (hb : b ∈ rightRows z n) :
        T / (D : ℝ) ≤ ((ChenNearRowDensity.rowFiber (ChenNearRightAbundance.centralNear X z n) z b).card : ℝ) := by
      let a := (n + D - b) % D
      obtain ⟨⟨ha, hbD, hCompat, hSum⟩, _⟩ := rightRow_certificate hn₆ hb
      have hcop : (b * (b + 2) * a * (a + 2)).Coprime D := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hCompat
      have hNot : n ∉ bad b a := fun h => hOutside (mem_biUnion.mpr ⟨(b, a),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hbD, mem_range.mpr ha⟩, hcop⟩, h⟩)
      have hCount : (N : ℝ) ^ (1 - e) / (2 * (D : ℝ)) ≤ ((witnesses N n D b a).card : ℝ) := by
        by_contra! h
        exact hNot (mem_filter.mpr ⟨hR, hLo, hHi, hn₆, (add_comm a b) ▸ hSum, h⟩)
      have hSame : T / (D : ℝ) = (N : ℝ) ^ (1 - e) / (2 * (D : ℝ)) := by dsimp [T]; ring
      rw [hSame]
      exact hCount.trans (Nat.cast_le.mpr (card_le_card (fiber_contains_witnesses (X := X) hn₆ hb)))
    exact (not_lt_of_ge (hFinal.trans (hFibers z n _ T (by dsimp [T]; positivity) hInFiber))) hFew
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans
    (ChenNearRightAbundance.row_union_bound hX hκ₁ (min_le_left ..) hdX bad
      (fun a b ha hb hcop => hRaw D a b hD hdN ha hb hcop))

end ChenNearRightUniformCut

namespace ChenLogQuantitativeBox39

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor
open ChenRightWindowLogTwo ChenQuantitativeBox39
open scoped BigOperators Classical

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.lower_sieve_pair_asym
  ChenPrescribedProgressions.l2_conv_bound ChenPrescribedProgressions.fourier_mask
  from Conjectures.Goldbach.ChenPrescribedProgressions

/-- Targets on one row with fewer than the logarithmic number of genuine pairs. -/
noncomputable def logFewTargets (N d a b : ℕ) (C : ℝ) : Finset ℕ :=
  (range (4 * N + 1)).filter (fun T =>
    5 * (2 * N) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * N) ∧
    T % 6 = 4 ∧ T % d = (a + b) % d ∧
    ((witnesses N T d a b).card : ℝ) < C * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 4))

set_option maxHeartbeats 800000 in
/-- A power-saving exceptional set for the unweighted two-Chen representation
count at the natural four-logarithm scale, uniformly in one prescribed row. -/
theorem box_few_log_witnesses :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∀ d a b : ℕ,
        1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ (1 / 32 : ℝ) → a < d → b < d →
        Nat.Coprime (a * (a + 2) * b * (b + 2)) d →
        ((logFewTargets N d a b C).card : ℝ) ≤
          16 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
  obtain ⟨κ, c, J, _, hκ, hκquarter, hc, hJ, _, hblock⟩ :=
    ChenRightWindowLogTwo.Progressions.masked_logarithmic_block
  let C := 3 * c / (2 * J ^ 4)
  let e := κ / 8
  have hJpos : 0 < J := zero_lt_one.trans_le hJ
  have hC : 0 < C := by dsimp only [C]; positivity
  have he : 0 < e := by dsimp only [e]; positivity
  have heκ : e ≤ κ / 8 := le_rfl
  have hK : 0 < 3 * c / J ^ 4 := by positivity
  refine ⟨κ, C, hκ, hκquarter, hC, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hblock e he, eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 4 he hK] with N hN hN1nat hlogN hscale d a b hd hdN ha hb hcop
  obtain ⟨ν, m, u, v, hpos, htrue, hlower, hout, hin, hF, hν_cap, _, hmain⟩ := hN
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1nat
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1nat
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let I := Ioc N (2 * N)
  let E := logFewTargets N d a b C
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let H := c * L ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) / (J * scaleLog N) ^ 4
  let H₀ := (N : ℝ) ^ (1 - e) / (d : ℝ)
  let M := (N : ℝ) ^ e
  let F := (N : ℝ) ^ (1 - κ)
  let err₁ (T : ℕ) := pairValue T (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d b ν)
  let err₂ (T : ℕ) := pairValue T (ChenPrescribedProgressions.mask d b u) (ChenPrescribedProgressions.mask d a m)
  have hH₀pos : 0 < H₀ := div_pos (Real.rpow_pos_of_pos hNpos _) hdpos
  have hFnonneg : 0 ≤ F := Real.rpow_nonneg hNpos.le _
  have hν (n : ℕ) : 0 ≤ ν n := (hpos n).1
  have hm (n : ℕ) : 0 ≤ m n := (hpos n).2.1
  have hsum_le (n : ℕ) (hn : n ∈ I) : ν n + m n ≤ M := by
    exact le_trans (le_abs_self _) (hin n hn).2
  have hν_in (n : ℕ) (hn : n ∈ I) : 0 ≤ ν n ∧ ν n ≤ M :=
    ⟨hν n, (le_add_of_nonneg_right (hm n)).trans (hsum_le n hn)⟩
  have hm_in (n : ℕ) (hn : n ∈ I) : 0 ≤ m n ∧ m n ≤ M :=
    ⟨hm n, (le_add_of_nonneg_left (hν n)).trans (hsum_le n hn)⟩
  have hν_supp (n : ℕ) (hn : ν n ≠ 0) : n ∈ I ∧ IsChen n := by
    exact ⟨by by_contra h; exact hn (hout n h).2.1, (htrue n hn).2⟩
  have hL : 1 ≤ L := hlogN.trans
    (Real.log_le_log hNpos (Nat.cast_le.mpr (by omega : N ≤ 3 * N)))
  have hLsquared : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hS : 0 < scaleLog N := scale_log_pos N
  have hdenpos : 0 < (J * scaleLog N) ^ 4 := by positivity
  have hden : (J * scaleLog N) ^ 4 ≤ 3 * c * M := by
    rw [mul_pow]
    calc
      _ ≤ J ^ 4 * ((3 * c / J ^ 4) * M) :=
        mul_le_mul_of_nonneg_left hscale (pow_nonneg hJpos.le _)
      _ = _ := by field_simp
  have hH₀ : H₀ ≤ H := by
    dsimp only [H]
    apply (le_div_iff₀ hdenpos).mpr
    have hmul : (N : ℝ) ^ (1 - e) * M = (N : ℝ) := by
      dsimp only [M]
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    calc
      H₀ * (J * scaleLog N) ^ 4 ≤ H₀ * (3 * c * M) :=
        mul_le_mul_of_nonneg_left hden hH₀pos.le
      _ = c * (((3 * N : ℕ) : ℝ) / (d : ℝ)) := by
        dsimp only [H₀]
        push_cast
        calc
          _ = (3 * c / (d : ℝ)) * ((N : ℝ) ^ (1 - e) * M) := by ring
          _ = _ := by rw [hmul]; ring
      _ ≤ c * L ^ 2 * (((3 * N : ℕ) : ℝ) / (d : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left hLsquared hc.le)
  have hcutoff : (C * (N : ℝ) / ((d : ℝ) * scaleLog N ^ 4)) * L ^ 2 = H / 2 := by
    dsimp only [C, H]
    push_cast
    rw [mul_pow]
    field_simp
  have hpoint (T : ℕ) (hT : T ∈ E) : (H₀ / 2) ^ 2 ≤ 2 * err₁ T ^ 2 + 2 * err₂ T ^ 2 := by
    obtain ⟨h1, h2, h6, hdT, hsmall⟩ := (mem_filter.mp hT).2
    have hsmallMass : pairValue T (ChenPrescribedProgressions.mask d a ν)
        (ChenPrescribedProgressions.mask d b ν) ≤ H / 2 := by
      refine (ChenQuantitativeBox39.convolution_le_card (zero_le_one.trans hL) hν
        (fun n _ => hν_cap n) hν_supp).trans ?_
      exact (mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg L)).trans_eq hcutoff
    have hpair := ChenPrescribedProgressions.lower_sieve_pair_asym T d a b ν m u v hν hm hlower
    have hmainT := hmain d a b T hd hdN ha hb hcop h1 h2 h6 hdT
    have hsub : H / 2 ≤ -err₁ T - err₂ T := by
      dsimp only [H, err₁, err₂]
      dsimp only [H] at hsmallMass
      linarith only [hsmallMass, hpair, hmainT]
    have habs : H₀ / 2 ≤ |err₁ T| + |err₂ T| := by
      linarith only [hH₀, hsub, neg_le_abs (err₁ T), neg_le_abs (err₂ T)]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ H₀ / 2) habs 2
    refine hsq.trans ?_
    nlinarith only [sq_nonneg (|err₁ T| - |err₂ T|), sq_abs (err₁ T), sq_abs (err₂ T)]
  have hsum : (H₀ / 2) ^ 2 * (E.card : ℝ) ≤
      2 * (∑ T ∈ range (4 * N + 1), err₁ T ^ 2) +
      2 * (∑ T ∈ range (4 * N + 1), err₂ T ^ 2) := by
    have hE : E ⊆ range (4 * N + 1) := filter_subset _ _
    calc
      _ = ∑ _T ∈ E, (H₀ / 2) ^ 2 := by simp [mul_comm]
      _ ≤ ∑ T ∈ E, (2 * err₁ T ^ 2 + 2 * err₂ T ^ 2) := sum_le_sum hpoint
      _ = 2 * (∑ T ∈ E, err₁ T ^ 2) + 2 * (∑ T ∈ E, err₂ T ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE
          (fun _ _ _ => sq_nonneg _)) (by norm_num))
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hE
          (fun _ _ _ => sq_nonneg _)) (by norm_num))
  have hmask_out (r : ℕ) (f : ℕ → ℝ) (hf : ∀ n, n ∉ I → f n = 0) (n : ℕ) (hn : n ∉ I) :
      ChenPrescribedProgressions.mask d r f n = 0 := by
    simp [ChenPrescribedProgressions.mask, hf n hn]
  have hl2a := ChenPrescribedProgressions.l2_conv_bound N (ChenPrescribedProgressions.mask d a u) (ChenPrescribedProgressions.mask d b ν) hFnonneg
    (hmask_out a u (fun n hn => (hout n hn).1))
    (hmask_out b ν (fun n hn => (hout n hn).2.1))
    (ChenPrescribedProgressions.fourier_mask hd ha hF)
  have hl2b := ChenPrescribedProgressions.l2_conv_bound N (ChenPrescribedProgressions.mask d b u) (ChenPrescribedProgressions.mask d a m) hFnonneg
    (hmask_out b u (fun n hn => (hout n hn).1))
    (hmask_out a m (fun n hn => (hout n hn).2.2))
    (ChenPrescribedProgressions.fourier_mask hd hb hF)
  have henergy₁ : (∑ T ∈ range (4 * N + 1), err₁ T ^ 2) ≤ F ^ 2 * ((N : ℝ) * M ^ 2) :=
    hl2a.trans (mul_le_mul_of_nonneg_left (ChenQuantitativeBox39.mask_energy (d := d) b ν hν_in) (sq_nonneg _))
  have henergy₂ : (∑ T ∈ range (4 * N + 1), err₂ T ^ 2) ≤ F ^ 2 * ((N : ℝ) * M ^ 2) :=
    hl2b.trans (mul_le_mul_of_nonneg_left (ChenQuantitativeBox39.mask_energy (d := d) a m hm_in) (sq_nonneg _))
  have htotal : (H₀ / 2) ^ 2 * (E.card : ℝ) ≤ 4 * (F ^ 2 * ((N : ℝ) * M ^ 2)) := by
    linarith only [hsum, henergy₁, henergy₂]
  have hexp : F ^ 2 * ((N : ℝ) * M ^ 2) ≤
      ((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2) := by
    dsimp only [F, M]
    have hpow1 : (N : ℝ) ^ (1 : ℝ) = (N : ℝ) := Real.rpow_one _
    calc
      _ = (N : ℝ) ^ ((1 - κ) * (2 : ℕ) + (1 + e * (2 : ℕ))) := by
        rw [Real.rpow_add hNpos, Real.rpow_add hNpos, hpow1]
        rw [Real.rpow_mul_natCast hNpos.le, Real.rpow_mul_natCast hNpos.le]
      _ ≤ (N : ℝ) ^ ((1 - e) * (2 : ℕ) + (1 - 3 * κ / 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le hN1
        push_cast
        linarith only [heκ]
      _ = _ := by rw [Real.rpow_add hNpos, Real.rpow_mul_natCast hNpos.le]
  change (E.card : ℝ) ≤ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (half_pos hH₀pos))
  calc
    _ ≤ 4 * (F ^ 2 * ((N : ℝ) * M ^ 2)) := htotal
    _ ≤ 4 * (((N : ℝ) ^ (1 - e)) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) :=
      mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ = (H₀ / 2) ^ 2 * (16 * (d : ℝ) ^ 2 * (N : ℝ) ^ (1 - 3 * κ / 2)) := by
      dsimp only [H₀]
      field_simp
      ring


end ChenLogQuantitativeBox39

namespace ChenNearRightLogCount

open Finset Filter ChenNearRightRows ChenNearRowCRT ChenQuantitativeBox39
open ChenLogQuantitativeBox39
open scoped Classical

private theorem scale_log_mono {M X : ℕ} (h : M ≤ X) :
    ChenRightWindowLogTwo.scaleLog M ≤ ChenRightWindowLogTwo.scaleLog X := by
  unfold ChenRightWindowLogTwo.scaleLog
  apply add_le_add_right
  apply Real.log_le_log (by positivity)
  exact add_le_add_left (Nat.cast_le.mpr (Nat.mul_le_mul_left _ h)) 1

/-- Almost every target admits many distinct actual Chen pairs with both
additional sifted shifts. All constants and both logarithmic scales are uniform. -/
theorem near_pairs_logarithmic :
    ∃ c K δ : ℝ, 0 < c ∧ 0 < K ∧ 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let z := sieveCut c X
      (((ChenPowerRows.window X).filter fun n =>
        ((ChenNearRightAbundance.centralNear X z n).card : ℝ) <
          K * X / ((1 + Real.log (((3 * X : ℕ) : ℝ) + 1)) ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)).card : ℝ) ≤
          16 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, C, hκ, hκ₁, hC, hBoxes⟩ := box_few_log_witnesses
  obtain ⟨A, hA, hFibers⟩ := ChenNearRowDensity.card_ge_of_uniform_rows
  let θ := min (κ / 8) (1 / 64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  obtain ⟨c, hc, hFit⟩ := primorial_fits hθ
  refine ⟨c, A * C / 3, κ, hc, by positivity, hκ, by linarith, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (120 : ℕ), hFit,
    ChenPowerRows.scale_tendsto.eventually hBoxes] with X hX hFitX hRaw
  dsimp only
  let z := sieveCut c X
  let D := rowModulus z
  let N := ChenPowerRows.scale X
  let T := C * (N : ℝ) / ChenRightWindowLogTwo.scaleLog N ^ 4
  let bad := fun a b : ℕ => logFewTargets N D a b C
  let E := (ChenPowerRows.rows D).biUnion (fun ab => bad ab.1 ab.2)
  have hD : 1 ≤ D := rowModulus_pos z
  have hdX : (D : ℝ) ≤ (X : ℝ) ^ θ :=
    (show (D : ℝ) ≤ 150 * (primorial z : ℝ) by exact_mod_cast ChenNearRightUniformCut.modulus_le z).trans hFitX
  have hdN := ChenPowerRows.polynomial_rows_fit hX (min_le_right ..) hdX
  have hNX : N ≤ X := by dsimp [N, ChenPowerRows.scale]; omega
  have hXN : (X : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast (show X ≤ 3 * N by dsimp [N, ChenPowerRows.scale]; omega)
  have hLogZ : 0 < Real.log ((z : ℝ) + 2) := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) z])
  have hPower := pow_le_pow_left₀ (ChenRightWindowLogTwo.scale_log_pos N).le (scale_log_mono hNX) 4
  have hT : C * (X : ℝ) / (3 * ChenRightWindowLogTwo.scaleLog X ^ 4) ≤ T := by
    have hNumer : C * X / 3 ≤ C * N := by linarith only [mul_le_mul_of_nonneg_left hXN hC.le]
    calc
      _ = (C * X / 3) / ChenRightWindowLogTwo.scaleLog X ^ 4 := by ring
      _ ≤ (C * N) / ChenRightWindowLogTwo.scaleLog N ^ 4 :=
        div_le_div₀ (mul_nonneg hC.le (Nat.cast_nonneg N)) hNumer
          (pow_pos (ChenRightWindowLogTwo.scale_log_pos N) 4) hPower
  have hGoal : (A * C / 3) * X / (ChenRightWindowLogTwo.scaleLog X ^ 4 * Real.log ((z : ℝ) + 2) ^ 6) ≤
      A * T / Real.log ((z : ℝ) + 2) ^ 6 := by
    calc
      _ = A * (C * (X : ℝ) / (3 * ChenRightWindowLogTwo.scaleLog X ^ 4)) / Real.log ((z : ℝ) + 2) ^ 6 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hA.le) (pow_pos hLogZ 6).le
  have hSub : (ChenPowerRows.window X).filter (fun n =>
      ((ChenNearRightAbundance.centralNear X z n).card : ℝ) <
        (A * C / 3) * X / (ChenRightWindowLogTwo.scaleLog X ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)) ⊆ E := by
    intro n hn
    obtain ⟨hWin, hFew⟩ := mem_filter.mp hn
    by_contra hOutside
    obtain ⟨hR, hLo, hHi, hn₆⟩ := ChenPowerRows.window_in_box hX hWin
    have hInFiber (b : ℕ) (hb : b ∈ rightRows z n) : T / (D : ℝ) ≤
        ((ChenNearRowDensity.rowFiber (ChenNearRightAbundance.centralNear X z n) z b).card : ℝ) := by
      let a := (n + D - b) % D
      obtain ⟨⟨ha, hbD, hCompat, hSum⟩, _⟩ := rightRow_certificate hn₆ hb
      have hcop : (b * (b + 2) * a * (a + 2)).Coprime D := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hCompat
      have hNot : n ∉ bad b a := fun h => hOutside (mem_biUnion.mpr ⟨(b, a),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hbD, mem_range.mpr ha⟩, hcop⟩, h⟩)
      have hCount : C * (N : ℝ) / ((D : ℝ) * ChenRightWindowLogTwo.scaleLog N ^ 4) ≤
          ((witnesses N n D b a).card : ℝ) := by
        by_contra! h
        exact hNot (mem_filter.mpr ⟨hR, hLo, hHi, hn₆, (add_comm a b) ▸ hSum, h⟩)
      have hSame : T / (D : ℝ) = C * (N : ℝ) / ((D : ℝ) * ChenRightWindowLogTwo.scaleLog N ^ 4) := by
        dsimp [T]; ring
      rw [hSame]
      exact hCount.trans (Nat.cast_le.mpr (card_le_card (ChenNearRightUniformCut.fiber_contains_witnesses
        (X := X) hn₆ hb)))
    exact (not_lt_of_ge (hGoal.trans (hFibers z n _ T (div_nonneg (mul_nonneg hC.le (Nat.cast_nonneg N))
      (pow_pos (ChenRightWindowLogTwo.scale_log_pos N) 4).le) hInFiber))) hFew
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans
    (ChenNearRightAbundance.row_union_bound hX hκ₁ (min_le_left ..) hdX bad
      (fun a b ha hb hcop => hRaw D a b hD hdN ha hb hcop))

end ChenNearRightLogCount
