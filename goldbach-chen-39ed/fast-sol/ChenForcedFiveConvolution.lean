import Mathlib

namespace ChenForcedFiveConvolution

open Finset

abbrev P2 (m : ℕ) : Prop := m.primeFactorsList.length ≤ 2

abbrev Chen (p : ℕ) : Prop := p.Prime ∧ P2 (p + 2)

private theorem factors_length_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  simpa only [List.length_append] using (Nat.perm_primeFactorsList_mul ha hb).length_eq

/-- Once the cofactor exceeds one, a fixed factor five uses one of the two slots. -/
theorem five_mul_p2_iff {u : ℕ} (hu : 1 < u) : P2 (5 * u) ↔ u.Prime := by
  have hmul := factors_length_mul (a := 5) (by decide) (show u ≠ 0 by omega)
  rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at hmul
  change (5 * u).primeFactorsList.length = 1 + u.primeFactorsList.length at hmul
  constructor
  · intro h
    have hpos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil u).mpr hu)
    obtain ⟨p, hlist⟩ := List.length_eq_one_iff.mp
      (show u.primeFactorsList.length = 1 by dsimp only [P2] at h; omega)
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := u) (by simp [hlist])
    have heq : p = u := by
      simpa [hlist] using Nat.prod_primeFactorsList (show u ≠ 0 by omega)
    exact heq ▸ hp
  · intro hp
    rw [Nat.primeFactorsList_prime hp] at hmul
    change (5 * u).primeFactorsList.length ≤ 2
    simpa using le_of_eq hmul

private theorem eq_of_dvd_of_two_factors {f m : ℕ} (hf : f.primeFactorsList.length = 2)
    (hm : 0 < m) (hdiv : f ∣ m) (hp2 : P2 m) : m = f := by
  obtain ⟨u, rfl⟩ := hdiv
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hm
  have hmul := factors_length_mul hf0 hu0
  have hlen : u.primeFactorsList.length = 0 := by dsimp only [P2] at hp2; omega
  have hsmall : ¬ 1 < u := by
    rw [← Nat.primeFactorsList_ne_nil, List.length_eq_zero_iff.mp hlen]
    simp
  have hu : u = 1 := by omega
  simp [hu]

def Stripped (m : ℕ) : Prop :=
  if m % 5 = 0 then (m / 5).Prime else P2 m

def StrippedChen (p : ℕ) : Prop := p.Prime ∧ Stripped (p + 2)

theorem stripped_iff {m : ℕ} (hm : 5 < m) : Stripped m ↔ P2 m := by
  by_cases h : m % 5 = 0
  · have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
    have hu : 1 < m / 5 := by omega
    unfold Stripped
    rw [ite_eq_left h, ← five_mul_p2_iff hu, hmul]
  · simp [Stripped, h]

theorem strippedChen_iff {p : ℕ} (hp : 5 < p) : StrippedChen p ↔ Chen p := by
  unfold StrippedChen
  rw [stripped_iff (show 5 < p + 2 by omega)]

/-- Read the stripped condition using the affine integer index and the fixed remainder. -/
theorem strippedChen_affine (b r : ℕ) :
    StrippedChen (30 * b + r) ↔ (30 * b + r).Prime ∧
      (if (r + 2) % 5 = 0 then (6 * b + (r + 2) / 5).Prime else P2 (30 * b + (r + 2))) := by
  unfold StrippedChen Stripped
  rw [show 30 * b + r + 2 = 30 * b + (r + 2) by omega,
    show (30 * b + (r + 2)) % 5 = (r + 2) % 5 by omega,
    show (30 * b + (r + 2)) / 5 = 6 * b + (r + 2) / 5 by omega]

private theorem prime_of_divisor_eq {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h : r % p = 0) :
    r = p :=
  ((Nat.prime_dvd_prime_iff_eq hp hr).mp (Nat.dvd_of_mod_eq_zero h)).symm

private theorem prime_mod_ne_zero {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (h : p < r) :
    r % p ≠ 0 := fun hzero => (Nat.ne_of_gt h) (prime_of_divisor_eq hp hr hzero)

private theorem large_endpoints {n p q : ℕ} (hsum : p + q = n) (hn : 16 < n)
    (hsix : n % 6 = 4) (hseven : n % 7 = 5) (hsmall : n % 5 = 1 ∨ n % 9 = 4)
    (hp : Chen p) (hq : Chen q) (hqSix : Chen (q + 6)) : 5 < p ∧ 5 < q := by
  have prime_two_three_five {x : ℕ} (hx : x.Prime) (h : x ≤ 5) : x = 2 ∨ x = 3 ∨ x = 5 := by
    interval_cases x <;> norm_num at *
  have ht : Nat.Prime 2 := by decide
  have h7 : Nat.Prime 7 := by decide
  constructor
  · by_contra! h
    rcases prime_two_three_five hp.1 h with rfl | rfl | rfl
    · have hqTwo := prime_of_divisor_eq ht hq.1 (by omega)
      omega
    · rcases hsmall with hfive | hnine
      · have hdiv : 15 ∣ q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
        have h15 : (15 : ℕ).primeFactorsList.length = 2 := by
          change (3 * 5 : ℕ).primeFactorsList.length = 2
          rw [factors_length_mul (by decide) (by decide),
            Nat.primeFactorsList_prime (by decide : Nat.Prime 3),
            Nat.primeFactorsList_prime (by decide : Nat.Prime 5)]
          rfl
        have hqEq := eq_of_dvd_of_two_factors h15 (by omega) hdiv hq.2
        omega
      · have hdiv : 9 ∣ q + 6 + 2 := Nat.dvd_of_mod_eq_zero (by omega)
        have h9 : (9 : ℕ).primeFactorsList.length = 2 := by
          change (3 * 3 : ℕ).primeFactorsList.length = 2
          rw [factors_length_mul (by decide) (by decide)]
          simp only [Nat.primeFactorsList_prime (by decide : Nat.Prime 3)]
          rfl
        have hqEq := eq_of_dvd_of_two_factors h9 (by omega) hdiv hqSix.2
        omega
    · have hqSeven := prime_of_divisor_eq h7 hq.1 (by omega)
      omega
  · by_contra! h
    rcases prime_two_three_five hq.1 h with rfl | rfl | rfl
    · have hpTwo := prime_of_divisor_eq ht hp.1 (by omega)
      omega
    · exact (by decide : ¬ Nat.Prime 9) hqSix.1
    · have hpSeven := prime_of_divisor_eq h7 hp.1 (by omega)
      omega

inductive TargetClass where
  | sixteen
  | four

def offset : TargetClass → ℕ
  | .sixteen => 16
  | .four => 4

def target (c : TargetClass) (k : ℕ) : ℕ := 30 * k + offset c

/-- The first coordinate is the residue of the right endpoint and the second that of the left. -/
def rows : TargetClass → Finset (ℕ × ℕ)
  | .sixteen => {(17, 29), (23, 23)}
  | .four => {(11, 23), (17, 17), (23, 11)}

def cleanIndex : TargetClass → ℕ → Prop
  | .sixteen, k => k % 7 = 5
  | .four, k => k % 21 = 18

private theorem row_arithmetic {c : TargetClass} {rs : ℕ × ℕ} (h : rs ∈ rows c) :
    5 < rs.1 ∧ rs.1 < 30 ∧ 5 < rs.2 ∧ rs.2 < 30 ∧ rs.1 + rs.2 = 30 + offset c := by
  cases c <;> simp [rows, offset] at h ⊢
  all_goals rcases h with rfl | h
  · decide
  · subst rs
    decide
  · decide
  · rcases h with rfl | rfl <;> decide

private theorem clean_target {c : TargetClass} {k : ℕ} (hk : cleanIndex c k) :
    16 < target c k ∧ target c k % 6 = 4 ∧ target c k % 7 = 5 ∧
      (target c k % 5 = 1 ∨ target c k % 9 = 4) := by
  cases c <;> simp [target, offset, cleanIndex] at * <;> omega

private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (hpLarge : 5 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hp2 := prime_mod_ne_zero (by decide : Nat.Prime 2) hp (by omega)
  have hp3 := prime_mod_ne_zero (by decide : Nat.Prime 3) hp (by omega)
  have h2 := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
  have h3 := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
  omega

private theorem residues_of_witness {c : TargetClass} {k p q : ℕ}
    (hsum : p + q = target c k) (hp : p.Prime) (hq : q.Prime) (hqSix : (q + 6).Prime)
    (hpLarge : 5 < p) (hqLarge : 5 < q) : (q % 30, p % 30) ∈ rows c := by
  have hsumSix : (p % 6 + q % 6) % 6 = 4 := by
    rw [← Nat.add_mod, hsum]
    cases c <;> dsimp [target, offset] <;> omega
  have ⟨hp6, hq6⟩ : p % 6 = 5 ∧ q % 6 = 5 := by
    rcases prime_mod_six hp hpLarge with hp | hp <;>
      rcases prime_mod_six hq hqLarge with hq | hq <;> simp_all
  have hp5 := prime_mod_ne_zero (by decide : Nat.Prime 5) hp hpLarge
  have hq5 := prime_mod_ne_zero (by decide : Nat.Prime 5) hq hqLarge
  have hqSix5 := prime_mod_ne_zero (by decide : Nat.Prime 5) hqSix (by omega)
  have hpSix := (Nat.mod_mod_of_dvd p (by decide : 6 ∣ 30)).trans hp6
  have hqSix' := (Nat.mod_mod_of_dvd q (by decide : 6 ∣ 30)).trans hq6
  have hpFive := Nat.mod_mod_of_dvd p (by decide : 5 ∣ 30)
  have hqFive := Nat.mod_mod_of_dvd q (by decide : 5 ∣ 30)
  have hqShift : (q + 6) % 5 = (q % 5 + 1) % 5 := by omega
  have hpCases : p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29 := by omega
  have hqCases : q % 30 = 11 ∨ q % 30 = 17 ∨ q % 30 = 23 := by omega
  have hsumThirty : (p % 30 + q % 30) % 30 = offset c := by
    rw [← Nat.add_mod, hsum]
    cases c <;> dsimp [target, offset] <;> omega
  cases c <;> dsimp [offset] at hsumThirty <;>
    rcases hpCases with hp | hp | hp | hp <;> rcases hqCases with hq | hq | hq
  all_goals norm_num [hp, hq] at hsumThirty
  all_goals simp [hp, hq, rows]

def leftAt (k : ℕ) (z : (ℕ × ℕ) × ℕ) : ℕ := 30 * (k - 1 - z.2) + z.1.2

def rightAt (z : (ℕ × ℕ) × ℕ) : ℕ := 30 * z.2 + z.1.1

/-- The tag records the residue pair. Distinct branches at the same index count separately. -/
noncomputable def strippedWitnesses (c : TargetClass) (k : ℕ) : Finset ((ℕ × ℕ) × ℕ) := by
  classical
  exact (rows c ×ˢ range k).filter fun z =>
    StrippedChen (leftAt k z) ∧ StrippedChen (rightAt z) ∧ StrippedChen (rightAt z + 6)

private theorem mem_strippedWitnesses {c : TargetClass} {k : ℕ} {z : (ℕ × ℕ) × ℕ} :
    z ∈ strippedWitnesses c k ↔ (z.1 ∈ rows c ∧ z.2 < k) ∧
      StrippedChen (leftAt k z) ∧ StrippedChen (rightAt z) ∧ StrippedChen (rightAt z + 6) := by
  classical
  rcases z with ⟨rs, a⟩
  simp only [strippedWitnesses, mem_filter, mem_product, mem_range]

/-- This is the first-addend set counted by the frozen 39ed statement. -/
noncomputable def sharedWitnesses (n : ℕ) : Finset ℕ := by
  classical
  exact (range (n + 1)).filter fun p => Chen p ∧ Chen (n - p) ∧ Chen (n - p + 6)

theorem witness_finset_eq {c : TargetClass} {k : ℕ} (hk : cleanIndex c k) :
    sharedWitnesses (target c k) = (strippedWitnesses c k).image (leftAt k) := by
  classical
  obtain ⟨hn, h6, h7, hSmall⟩ := clean_target hk
  ext p
  simp only [sharedWitnesses, mem_filter, mem_range, mem_image, mem_strippedWitnesses]
  constructor
  · rintro ⟨hpLe, hp, hq, hqSix⟩
    let q := target c k - p
    change Chen q at hq
    change Chen (q + 6) at hqSix
    have hsum : p + q = target c k := by dsimp [q]; omega
    have ⟨hpLarge, hqLarge⟩ := large_endpoints hsum hn h6 h7 hSmall hp hq hqSix
    let z := ((q % 30, p % 30), q / 30)
    have hrow : z.1 ∈ rows c := residues_of_witness hsum hp.1 hq.1 hqSix.1 hpLarge hqLarge
    have hres := (row_arithmetic hrow).2.2.2.2
    have hidx : z.2 < k := by dsimp [z] at hres ⊢; dsimp [target] at hsum; omega
    have hleft : leftAt k z = p := by
      dsimp [leftAt, z]
      dsimp [z] at hres
      dsimp [target] at hsum
      omega
    have hright : rightAt z = q := by dsimp [rightAt, z]; omega
    refine ⟨z, ⟨⟨hrow, hidx⟩, ?_⟩, hleft⟩
    rw [hleft, hright]
    exact ⟨(strippedChen_iff hpLarge).mpr hp, (strippedChen_iff hqLarge).mpr hq,
      (strippedChen_iff (by omega : 5 < q + 6)).mpr hqSix⟩
  · rintro ⟨z, ⟨⟨hrow, hidx⟩, hleft, hright, hrightSix⟩, rfl⟩
    obtain ⟨hr, _, hs, _, hsum⟩ := row_arithmetic hrow
    have hPL : 5 < leftAt k z := by dsimp [leftAt]; omega
    have hQR : 5 < rightAt z := by dsimp [rightAt]; omega
    have heq : target c k - leftAt k z = rightAt z := by
      dsimp [target, leftAt, rightAt]
      omega
    refine ⟨?_, (strippedChen_iff hPL).mp hleft, ?_⟩
    · dsimp [target, leftAt]
      omega
    · rw [heq]
      exact ⟨(strippedChen_iff hQR).mp hright,
        (strippedChen_iff (by omega : 5 < rightAt z + 6)).mp hrightSix⟩

/-- The normalization preserves the full number of witnesses, not just existence. -/
theorem witness_count_eq {c : TargetClass} {k : ℕ} (hk : cleanIndex c k) :
    (sharedWitnesses (target c k)).card = (strippedWitnesses c k).card := by
  classical
  rw [witness_finset_eq hk]
  apply card_image_of_injOn
  intro z hz w hw heq
  obtain ⟨hzRow, hzIdx⟩ := (mem_strippedWitnesses.mp hz).1
  obtain ⟨hwRow, hwIdx⟩ := (mem_strippedWitnesses.mp hw).1
  obtain ⟨_, _, _, hzRem, hzSum⟩ := row_arithmetic hzRow
  obtain ⟨_, _, _, hwRem, hwSum⟩ := row_arithmetic hwRow
  dsimp [leftAt] at heq
  have hleft : z.1.2 = w.1.2 := by omega
  exact Prod.ext (Prod.ext (by omega : z.1.1 = w.1.1) hleft) (by omega)

def window (X : ℕ) : Finset ℕ := Icc (X + X / 2 + 1) (2 * X)

noncomputable def frozenFailures (X : ℕ) : Finset ℕ := by
  classical
  exact (window X).filter fun n => n % 6 = 4 ∧ (sharedWitnesses n).card = 0

noncomputable def strippedFailures (X : ℕ) : Finset ℕ := by
  classical
  exact (window X).filter fun n =>
    (n % 210 = 166 ∧ (strippedWitnesses .sixteen (n / 30)).card = 0) ∨
    (n % 630 = 544 ∧ (strippedWitnesses .four (n / 30)).card = 0)

theorem frozenFailures_def (X : ℕ) :
    frozenFailures X = ((Icc (X + X / 2 + 1) (2 * X)).filter fun n =>
      n % 6 = 4 ∧ ¬ ∃ p ∈ range (n + 1),
        (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
        ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
        (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2) := by
  classical
  ext n
  simp [frozenFailures, window, sharedWitnesses, and_assoc]

/-- On the two progressions, the stripped failure test equals the frozen failure test. -/
theorem strippedFailures_eq (X : ℕ) :
    strippedFailures X = (frozenFailures X).filter fun n => n % 210 = 166 ∨ n % 630 = 544 := by
  classical
  ext n
  simp only [strippedFailures, frozenFailures, mem_filter]
  by_cases h16 : n % 210 = 166
  · have hn : target .sixteen (n / 30) = n := by dsimp [target, offset]; omega
    have hk : cleanIndex .sixteen (n / 30) := by dsimp [cleanIndex]; omega
    have hR := witness_count_eq hk
    rw [hn] at hR
    have h4 : n % 630 ≠ 544 := by omega
    have h6 : n % 6 = 4 := by omega
    simp [h16, h4, h6, hR]
  · by_cases h4 : n % 630 = 544
    · have hn : target .four (n / 30) = n := by dsimp [target, offset]; omega
      have hk : cleanIndex .four (n / 30) := by dsimp [cleanIndex]; omega
      have hR := witness_count_eq hk
      rw [hn] at hR
      have h6 : n % 6 = 4 := by omega
      simp [h16, h4, h6, hR]
    · simp [h16, h4]

theorem strippedFailures_card_le (X : ℕ) :
    (strippedFailures X).card ≤ (frozenFailures X).card := by
  rw [strippedFailures_eq]
  exact card_filter_le _ _

/-- A bound in the frozen window transfers to the two normalized progressions with the same parameters. -/
theorem transfer_frozen_power_saving {δ C : ℝ} {X₀ : ℕ}
    (h : ∀ X ≥ X₀, ((frozenFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)) :
    ∀ X ≥ X₀, ((strippedFailures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
  intro X hX
  exact (Nat.cast_le.mpr (strippedFailures_card_le X)).trans (h X hX)

private def shiftCoefficients (r : ℕ) : ℕ × ℕ :=
  if (r + 2) % 5 = 0 then (6, (r + 2) / 5) else (30, r + 2)

private def shiftValue (r a : ℕ) : ℕ :=
  (shiftCoefficients r).1 * a + (shiftCoefficients r).2

/-- The six values are the three prime endpoints and their three normalized shifts. -/
def rowValues (rs : ℕ × ℕ) (k a : ℕ) : Fin 6 → ℕ :=
  let b := k - 1 - a
  ![30 * a + rs.1, shiftValue rs.1 a, 30 * a + (rs.1 + 6), shiftValue (rs.1 + 6) a,
    30 * b + rs.2, shiftValue rs.2 b]

private def rowForms {R : Type*} [Ring R] (rs : ℕ × ℕ) (k : R) : Fin 6 → R × R :=
  let u := shiftCoefficients rs.1
  let v := shiftCoefficients (rs.1 + 6)
  let w := shiftCoefficients rs.2
  ![(30, (rs.1 : R)), ((u.1 : R), (u.2 : R)), (30, ((rs.1 + 6 : ℕ) : R)),
    ((v.1 : R), (v.2 : R)), (-30, 30 * (k - 1) + (rs.2 : R)),
    (-(w.1 : R), (w.1 : R) * (k - 1) + (w.2 : R))]

private abbrev rowGood {R : Type*} [Ring R] (rs : ℕ × ℕ) (k a : R) : Prop :=
  ∀ i : Fin 6, (rowForms rs k i).1 * a + (rowForms rs k i).2 ≠ 0

private theorem row_good_at_large_prime {l : ℕ} (hl : l.Prime) (hlarge : 7 ≤ l)
    (rs : ℕ × ℕ) (k : ZMod l) : ∃ a : ZMod l, rowGood rs k a := by
  classical
  let : NeZero l := ⟨hl.ne_zero⟩
  let : Fact l.Prime := ⟨hl⟩
  have h6 : (6 : ZMod l) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 6 l).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 6) hdiv
    omega
  have h5 : (5 : ZMod l) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 5 l).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 5) hdiv
    omega
  have h30 : (30 : ZMod l) ≠ 0 := by
    rw [show (30 : ZMod l) = 5 * 6 by ring]
    exact mul_ne_zero h5 h6
  have hShift (r : ℕ) : ((shiftCoefficients r).1 : ZMod l) ≠ 0 := by
    unfold shiftCoefficients
    split <;> assumption
  have hSlope (i : Fin 6) : (rowForms rs k i).1 ≠ 0 := by
    fin_cases i <;> simp [rowForms, h30, hShift]
  let roots : Finset (ZMod l) := univ.image fun i : Fin 6 => -(rowForms rs k i).2 / (rowForms rs k i).1
  have hcard : roots.card ≤ 6 := by
    simpa [roots] using
      (card_image_le (s := (univ : Finset (Fin 6)))
        (f := fun i => -(rowForms rs k i).2 / (rowForms rs k i).1))
  have hlt : roots.card < (univ : Finset (ZMod l)).card := by
    simpa only [card_univ, ZMod.card] using (show roots.card < l by omega)
  obtain ⟨a, _, hAvoid⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun i hzero => hAvoid (mem_image.mpr ⟨i, mem_univ i, ?_⟩)⟩
  apply (div_eq_iff (hSlope i)).mpr
  linear_combination -hzero

private theorem row_good_at_prime {l : ℕ} (hl : l.Prime) {c : TargetClass}
    {rs : ℕ × ℕ} (hrs : rs ∈ rows c) (k : ZMod l) : ∃ a : ZMod l, rowGood rs k a := by
  by_cases hlarge : 7 ≤ l
  · exact row_good_at_large_prime hl hlarge rs k
  · have hsmall : l = 2 ∨ l = 3 ∨ l = 5 := by
      interval_cases l <;> norm_num at *
    rcases hsmall with rfl | rfl | rfl
    all_goals
      cases c
      · simp [rows] at hrs
        rcases hrs with rfl | rfl <;> revert k <;> decide
      · simp [rows] at hrs
        rcases hrs with rfl | rfl | rfl <;> revert k <;> decide

private theorem row_good_modulus {d : ℕ} (hd : 0 < d) {c : TargetClass} {rs : ℕ × ℕ}
    (hrs : rs ∈ rows c) (k : ℕ) : ∃ a < d, ∀ l : ℕ, l.Prime → l ∣ d →
      rowGood rs (k : ZMod l) (a : ZMod l) := by
  classical
  have hlocal (l : ℕ) (hl : l ∈ d.primeFactors) : ∃ a : ℕ, rowGood rs (k : ZMod l) (a : ZMod l) := by
    have hPrime := Nat.prime_of_mem_primeFactors hl
    let : NeZero l := ⟨hPrime.ne_zero⟩
    obtain ⟨a, ha⟩ := row_good_at_prime hPrime hrs (k : ZMod l)
    exact ⟨a.val, by simpa only [ZMod.natCast_zmod_val] using ha⟩
  choose a ha using hlocal
  let residues (l : ℕ) := if hl : l ∈ d.primeFactors then a l hl else 0
  let solution := Nat.chineseRemainderOfFinset residues id d.primeFactors
    (fun l hl => (Nat.prime_of_mem_primeFactors hl).ne_zero)
    (fun p hp q hq hne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  refine ⟨solution.val % d, Nat.mod_lt _ hd, ?_⟩
  intro l hl hdiv
  have hm := hl.mem_primeFactors hdiv hd.ne'
  have hprojection : solution.val ≡ a l hm [MOD l] := by
    have hp := solution.property l hm
    change solution.val ≡ residues l [MOD l] at hp
    simpa only [residues, dite_eq_left hm] using hp
  have hr := ((Nat.mod_modEq solution.val d).of_dvd hdiv).trans hprojection
  rw [(ZMod.natCast_eq_natCast_iff' _ _ l).mpr hr]
  exact ha l hm

private theorem form_eq_value {l k a : ℕ} (ha : a < k) (rs : ℕ × ℕ) (i : Fin 6) :
    (rowForms rs (k : ZMod l) i).1 * (a : ZMod l) + (rowForms rs (k : ZMod l) i).2 =
      (rowValues rs k a i : ZMod l) := by
  have hb : ((k - 1 - a : ℕ) : ZMod l) = (k : ZMod l) - 1 - (a : ZMod l) := by
    rw [Nat.cast_sub (show a ≤ k - 1 by omega), Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  fin_cases i <;> simp [rowForms, rowValues, shiftValue, Nat.cast_add, Nat.cast_mul, hb] <;> ring

/-- Every normalized row can avoid all prime factors of a modulus simultaneously.
The bound on the modulus places the chosen index in the actual finite convolution. -/
theorem exists_coprime_row {c : TargetClass} {rs : ℕ × ℕ} (hrs : rs ∈ rows c)
    {d k : ℕ} (hd : 0 < d) (hdk : d ≤ k) :
    ∃ a < d, ∀ i : Fin 6, (rowValues rs k a i).Coprime d := by
  obtain ⟨a, ha, hlocal⟩ := row_good_modulus hd hrs k
  refine ⟨a, ha, fun i => Nat.coprime_of_dvd fun l hl hform hdvd => ?_⟩
  apply hlocal l hl hdvd i
  rw [form_eq_value (ha.trans_le hdk)]
  exact (ZMod.natCast_eq_zero_iff _ l).mpr hform

private theorem p2_of_prime {p : ℕ} (hp : p.Prime) : P2 p := by
  simp [P2, Nat.primeFactorsList_prime hp]

private theorem p2_of_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : P2 (p * q) := by
  simp [P2, factors_length_mul hp.ne_zero hq.ne_zero,
    Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]

private theorem shared_pair {p q : ℕ} (hp : Chen p) (hq : Chen q) (hSix : Chen (q + 6)) :
    p ∈ sharedWitnesses (p + q) := by
  classical
  rw [sharedWitnesses, mem_filter, mem_range, show p + q - p = q by omega]
  exact ⟨by omega, hp, hq, hSix⟩

/-- A checked positive instance from each of the five residue rows. -/
theorem sample_witnesses :
    149 ∈ sharedWitnesses 166 ∧ 113 ∈ sharedWitnesses 166 ∧
      503 ∈ sharedWitnesses 544 ∧ 317 ∈ sharedWitnesses 544 ∧ 521 ∈ sharedWitnesses 544 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact shared_pair (q := 17) ⟨by norm_num, p2_of_prime (by norm_num)⟩
      ⟨by norm_num, p2_of_prime (by norm_num)⟩
      ⟨by norm_num, p2_of_two_primes (p := 5) (q := 5) (by norm_num) (by norm_num)⟩
  · exact shared_pair (q := 53)
      ⟨by norm_num, p2_of_two_primes (p := 5) (q := 23) (by norm_num) (by norm_num)⟩
      ⟨by norm_num, p2_of_two_primes (p := 5) (q := 11) (by norm_num) (by norm_num)⟩
      ⟨by norm_num, p2_of_prime (by norm_num)⟩
  · exact shared_pair (q := 41)
      ⟨by norm_num, p2_of_two_primes (p := 5) (q := 101) (by norm_num) (by norm_num)⟩
      ⟨by norm_num, p2_of_prime (by norm_num)⟩
      ⟨by norm_num, p2_of_two_primes (p := 7) (q := 7) (by norm_num) (by norm_num)⟩
  · exact shared_pair (q := 227)
      ⟨by norm_num, p2_of_two_primes (p := 11) (q := 29) (by norm_num) (by norm_num)⟩
      ⟨by norm_num, p2_of_prime (by norm_num)⟩
      ⟨by norm_num, p2_of_two_primes (p := 5) (q := 47) (by norm_num) (by norm_num)⟩
  · exact shared_pair (q := 23) ⟨by norm_num, p2_of_prime (by norm_num)⟩
      ⟨by norm_num, p2_of_two_primes (p := 5) (q := 5) (by norm_num) (by norm_num)⟩
      ⟨by norm_num, p2_of_prime (by norm_num)⟩

end ChenForcedFiveConvolution
