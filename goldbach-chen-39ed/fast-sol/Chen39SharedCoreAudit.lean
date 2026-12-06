import Chen39HardUnion

namespace Chen39SharedCoreAudit

open Finset

def rightAdmissible (q : ℕ) : Prop :=
  q.Prime ∧ (q + 6).Prime ∧
    (q + 2).primeFactorsList.length ≤ 2 ∧ (q + 8).primeFactorsList.length ≤ 2

def rawRightRow : List ℕ := (List.range 403).map (fun j => 48341 + 6 * j)

private def divisorsToTry : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
    149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227]

private def passesPrimeTrial (n : ℕ) : Bool :=
  divisorsToTry.all fun d => decide (n % d ≠ 0)

private def passesTwoFactorTrial (n : ℕ) : Bool :=
  match divisorsToTry.find? (fun d => n % d == 0) with
  | none => true
  | some d => divisorsToTry.all fun e => decide (n / d % e ≠ 0 ∨ n / d / e ≤ 1)

def rightRowCheck (q : ℕ) : Bool :=
  passesPrimeTrial q && passesPrimeTrial (q + 6) &&
  passesTwoFactorTrial (q + 2) && passesTwoFactorTrial (q + 8)

private theorem trial_bounds {d : ℕ} (hd : d ∈ divisorsToTry) : 2 ≤ d ∧ d ≤ 227 := by
  have h : divisorsToTry.all (fun d => decide (2 ≤ d ∧ d ≤ 227)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h d hd)

private theorem passesPrimeTrial_of_prime {n : ℕ} (hn : 227 < n) (hp : n.Prime) :
    passesPrimeTrial n = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  intro hz
  obtain ⟨hd2, hd227⟩ := trial_bounds hd
  have he := (hp.dvd_iff_eq (by omega : d ≠ 1)).mp (Nat.dvd_of_mod_eq_zero hz)
  omega

private theorem three_factors_exceed_two {a b c : ℕ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    ¬(a * b * c).primeFactorsList.length ≤ 2 := by
  have h₁ := (Nat.perm_primeFactorsList_mul (by omega : a ≠ 0) (by omega : b ≠ 0)).length_eq
  have hab : a * b ≠ 0 := mul_ne_zero (by omega) (by omega)
  have h₂ := (Nat.perm_primeFactorsList_mul hab (by omega : c ≠ 0)).length_eq
  simp only [List.length_append] at h₁ h₂
  have ha' := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil a).mpr ha)
  have hb' := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil b).mpr hb)
  have hc' := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil c).mpr hc)
  omega

private theorem passesTwoFactorTrial_of_length {n : ℕ} (hn : n.primeFactorsList.length ≤ 2) :
    passesTwoFactorTrial n = true := by
  unfold passesTwoFactorTrial
  split
  next => rfl
  next d hFind =>
    have hd := (trial_bounds (List.mem_of_find?_eq_some hFind)).1
    have hFound := List.find?_some hFind
    have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hFound)
    apply List.all_eq_true.mpr
    intro e he
    have he2 := (trial_bounds he).1
    apply decide_eq_true
    by_contra! h
    have heD : e ∣ n / d := Nat.dvd_of_mod_eq_zero h.1
    have heMul : e * (n / d / e) = n / d := Nat.mul_div_cancel' heD
    have hdMul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hm : d * e * (n / d / e) = n := by rw [Nat.mul_assoc, heMul, hdMul]
    exact three_factors_exceed_two (by omega) (by omega) h.2 (hm ▸ hn)

theorem rightAdmissible_imp_check {q : ℕ} (hq : 227 < q) (h : rightAdmissible q) :
    rightRowCheck q = true := by
  rcases h with ⟨h₀, h₆, h₂, h₈⟩
  simp [rightRowCheck, passesPrimeTrial_of_prime hq h₀,
    passesPrimeTrial_of_prime (by omega : 227 < q + 6) h₆,
    passesTwoFactorTrial_of_length h₂, passesTwoFactorTrial_of_length h₈]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem raw_right_whitelist : rawRightRow.filter rightRowCheck =
    [48491, 48947, 49193, 49871, 50411] := by
  decide

private theorem mem_rawRightRow {q : ℕ} (hL : 48336 < q) (hU : q ≤ 50753)
    (h6 : q % 6 = 5) : q ∈ rawRightRow := by
  have h := Nat.mod_add_div q 6
  have hq : q = 48341 + 6 * (q / 6 - 8056) := by omega
  have hj : q / 6 - 8056 < 403 := by omega
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr hj, hq.symm⟩

private theorem prime_mod_three_ne_zero {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    p % 3 ≠ 0 := by
  intro h
  exact hp3 ((hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp (Nat.dvd_of_mod_eq_zero h))

private theorem whitelist_left_composite {q : ℕ}
    (hq : q ∈ ([48491, 48947, 49193, 49871, 50411] : List ℕ)) :
    ¬(88396 - q).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The entire original right window is tested, including classes outside both fixed wheels. -/
theorem no_original_witness : ∀ p q, ¬Chen39HardUnion.rawWitness 58004 88396 p q := by
  intro p q h
  rcases h with ⟨_, _, hqWin, hpWin, hpq, hp, hq, hq6, _, hq2, hq8⟩
  have hqw : 48336 < q ∧ q ≤ 50753 := Finset.mem_Ioc.mp hqWin
  have hpw : 34802 < p ∧ p ≤ 69604 := Finset.mem_Ioc.mp hpWin
  have hq2' : q % 2 = 1 := (hq.mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hp3 := prime_mod_three_ne_zero hp (by omega)
  have hq3 := prime_mod_three_ne_zero hq (by omega)
  have hpq3 : (p % 3 + q % 3) % 3 = 1 := by rw [← Nat.add_mod, hpq]
  have hq3' : q % 3 = 2 := by omega
  have hqMod2 := Nat.mod_mod_of_dvd q (by decide : 2 ∣ 6)
  have hqMod3 := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 6)
  have hmod : q % 6 = 5 := by omega
  have hw : q ∈ rawRightRow.filter rightRowCheck := List.mem_filter.mpr
    ⟨mem_rawRightRow hqw.1 hqw.2 hmod,
      rightAdmissible_imp_check (by omega) ⟨hq, hq6, hq2, hq8⟩⟩
  rw [raw_right_whitelist] at hw
  exact whitelist_left_composite hw (by rwa [show 88396 - q = p by omega])

def twoPrimeProduct (n : ℕ) : Prop :=
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ n = r * s

/-- Both relaxed arms are genuinely physical at the same target and core.
Each optional prime test is here replaced by an actual product of two primes. -/
theorem actual_shared_core_relaxed_only :
    let X := 58004
    let n := 88396
    let u := 10151
    let qA := 5 * u - 8
    let qB := 5 * u - 2
    let pA := n - qA
    let pB := n - qB
    n ∈ Ioc (X + X / 2) (2 * X) ∧ n % 6 = 4 ∧ n % 5 = 1 ∧
    n % 7 = 0 ∧ qA % 1050 = 347 ∧
    qA ∈ Ioc (5 * X / 6) (7 * X / 8) ∧ qB ∈ Ioc (5 * X / 6) (7 * X / 8) ∧
    pA ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧ pB ∈ Ioc (3 * X / 5) (2 * (3 * X / 5)) ∧
    pA + qA = n ∧ pB + qB = n ∧ u.Prime ∧ qB.Prime ∧ pA.Prime ∧ pB.Prime ∧
    qA + 6 = qB ∧ qA + 8 = 5 * u ∧ qB + 2 = 5 * u ∧
    twoPrimeProduct qA ∧ twoPrimeProduct (qB + 6) ∧
    twoPrimeProduct (pA + 2) ∧ twoPrimeProduct (pB + 2) ∧
    twoPrimeProduct (qA + 2) ∧ twoPrimeProduct (qB + 8) := by
  have hA : twoPrimeProduct 50747 := ⟨31, 1637, by norm_num, by norm_num, by decide⟩
  have hB : twoPrimeProduct 50759 := ⟨193, 263, by norm_num, by norm_num, by decide⟩
  have hpA : twoPrimeProduct 37651 := ⟨23, 1637, by norm_num, by norm_num, by decide⟩
  have hpB : twoPrimeProduct 37645 := ⟨5, 7529, by norm_num, by norm_num, by decide⟩
  have hqA : twoPrimeProduct 50749 := ⟨19, 2671, by norm_num, by norm_num, by decide⟩
  have hqB : twoPrimeProduct 50761 := ⟨23, 2207, by norm_num, by norm_num, by decide⟩
  dsimp
  norm_num [Finset.mem_Ioc, hA, hB, hpA, hpB, hqA, hqB]

#print axioms raw_right_whitelist
#print axioms no_original_witness
#print axioms actual_shared_core_relaxed_only

end Chen39SharedCoreAudit
