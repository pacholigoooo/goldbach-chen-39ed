import Chen39TrueChenShiftTransfer

namespace Chen39HardPairGeometry

open Finset

abbrev P2 (a : ℕ) : Prop := a.primeFactorsList.length ≤ 2
abbrev Chen (a : ℕ) : Prop := a.Prime ∧ P2 (a + 2)

def Witness (n q : ℕ) : Prop :=
  q ≤ n ∧ Chen (n - q) ∧ Chen q ∧ Chen (q + 6)

theorem exists_iff_frozen (n : ℕ) :
    (∃ q, Witness n q) ↔
      ∃ p ∈ range (n + 1), Chen p ∧ Chen (n - p) ∧ Chen (n - p + 6) := by
  constructor
  · rintro ⟨q, hq, hp, h, ht⟩
    refine ⟨n - q, mem_range.mpr (by omega), hp, ?_, ?_⟩
    · rwa [show n - (n - q) = q by omega]
    · rwa [show n - (n - q) = q by omega]
  · rintro ⟨p, hp, hc, hq, hqt⟩
    have hp' := mem_range.mp hp
    refine ⟨n - p, by omega, ?_, hq, hqt⟩
    rwa [show n - (n - p) = p by omega]

private theorem prime_nonzero_mod {l p : ℕ} (hl : l.Prime) (hp : p.Prime)
    (hLt : l < p) : p % l ≠ 0 := by
  intro h
  exact hLt.ne ((Nat.prime_dvd_prime_iff_eq hl hp).mp (Nat.dvd_of_mod_eq_zero h))

private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (hLt : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h₂ := prime_nonzero_mod (by decide : Nat.Prime 2) hp (by omega)
  have h₃ := prime_nonzero_mod (by decide : Nat.Prime 3) hp hLt
  omega

private theorem mul_prime_p2_iff {l u : ℕ} (hl : l.Prime) (hu : 1 < u) :
    P2 (l * u) ↔ u.Prime := by
  have hLen := (Nat.perm_primeFactorsList_mul hl.ne_zero (show u ≠ 0 by omega)).length_eq
  rw [Nat.primeFactorsList_prime hl] at hLen
  simp only [List.length_append, List.length_cons, List.length_nil] at hLen
  change (l * u).primeFactorsList.length ≤ 2 ↔ u.Prime
  rw [hLen]
  constructor
  · intro h
    have hPos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil u).mpr hu)
    obtain ⟨r, hr⟩ := List.length_eq_one_iff.mp (show u.primeFactorsList.length = 1 by omega)
    have hPrime := Nat.prime_of_mem_primeFactorsList (n := u) (p := r) (by simp [hr])
    have hEq : r = u := by
      simpa [hr] using Nat.prod_primeFactorsList (show u ≠ 0 by omega)
    exact hEq ▸ hPrime
  · intro hp
    simp [Nat.primeFactorsList_prime hp]

private theorem cofactor_prime {l a : ℕ} (hl : l.Prime) (hLt : l < a)
    (hd : l ∣ a) (hP : P2 a) : ∃ u, u.Prime ∧ a = l * u := by
  obtain ⟨u, hu⟩ := hd
  have hu1 : 1 < u := by
    by_contra! h
    have hCase : u = 0 ∨ u = 1 := by omega
    rcases hCase with hCase | hCase <;> simp [hCase] at hu <;> omega
  exact ⟨u, (mul_prime_p2_iff hl hu1).mp (hu ▸ hP), hu⟩

theorem forced_five_square {a : ℕ} (ha : 5 < a) (h5 : 5 ∣ a) (hP : P2 a) :
    ∃ u, u.Prime ∧ a = 5 * u ∧ (25 ∣ a ↔ u = 5) := by
  obtain ⟨u, hu, hA⟩ := cofactor_prime (by decide : Nat.Prime 5) ha h5 hP
  refine ⟨u, hu, hA, ?_⟩
  constructor
  · rintro ⟨v, hv⟩
    have hd : 5 ∣ u := ⟨v, by omega⟩
    exact ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hu).mp hd).symm
  · intro hv
    simpa only [hA, hv] using (dvd_rfl : (25 : ℕ) ∣ 25)

theorem prime_square_p2 {r : ℕ} (hr : r.Prime) : P2 (r * r) :=
  (mul_prime_p2_iff hr hr.one_lt).mpr hr

theorem right_ge_five {n q : ℕ} (h : Witness n q) : 5 ≤ q := by
  obtain ⟨_, _, hQ, hT⟩ := h
  by_contra! hLo
  have hQ0 := hQ.1.two_le
  have hp := hQ.1
  have ht := hT.1
  interval_cases q <;> norm_num at hp <;> norm_num at ht

theorem right_five_iff (n : ℕ) : Witness n 5 ↔ 5 ≤ n ∧ Chen (n - 5) := by
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hn, hp⟩
    have h₇ : Nat.Prime 7 := by norm_num
    have h₁₃ : Nat.Prime 13 := by norm_num
    refine ⟨hn, hp, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
    · change (7 : ℕ).primeFactorsList.length ≤ 2
      simp [Nat.primeFactorsList_prime h₇]
    · change (13 : ℕ).primeFactorsList.length ≤ 2
      simp [Nat.primeFactorsList_prime h₁₃]

theorem small_or_regular {n q : ℕ} (hn : n % 6 = 4) (h : Witness n q) :
    q = 5 ∨ n - q = 3 ∨ n - q = 5 ∨ (5 < n - q ∧ 5 < q) := by
  have h5 := right_ge_five h
  have hQ := prime_nonzero_mod (by decide : Nat.Prime 2) h.2.2.1.1 (by omega)
  have hP := h.2.1.1.two_le
  have hNot4 : ¬ Nat.Prime 4 := by norm_num
  have hFour : n - q ≠ 4 := fun hh => hNot4 (hh ▸ h.2.1.1)
  have hSum := Nat.sub_add_cancel h.1
  omega

theorem left_five_forces_target_one {n q : ℕ} (hn : n % 5 = 1 ∨ n % 5 = 4)
    (h : Witness n q) (hFive : n - q = 5) : n % 5 = 1 ∧ q % 5 = 1 := by
  have ht := prime_nonzero_mod (by decide : Nat.Prime 5) h.2.2.2.1 (by omega)
  have hSum := Nat.sub_add_cancel h.1
  omega

theorem left_five_complete {n q : ℕ} (h : Witness n q) (hFive : n - q = 5) :
    n % 5 = q % 5 ∧ (q = 5 ∨ q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3) := by
  have hSum := Nat.sub_add_cancel h.1
  refine ⟨by omega, ?_⟩
  by_cases hq : q = 5
  · exact Or.inl hq
  · have hMin := right_ge_five h
    have hQ5 := prime_nonzero_mod (by decide : Nat.Prime 5) h.2.2.1.1 (by omega)
    have hT5 := prime_nonzero_mod (by decide : Nat.Prime 5) h.2.2.2.1 (by omega)
    exact Or.inr (by omega)

theorem left_three_cofactor {n q : ℕ} (hn₆ : n % 6 = 4)
    (h : Witness n q) (hp : n - q = 3) :
    ∃ u, u.Prime ∧ (u + 2).Prime ∧ q + 2 = 3 * u := by
  have hSum := Nat.sub_add_cancel h.1
  have hQ := right_ge_five h
  have hd : 3 ∣ q + 2 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨u, hu, hq⟩ := cofactor_prime (by decide : Nat.Prime 3) (by omega) hd h.2.2.1.2
  have h8 : q + 8 = 3 * (u + 2) := by omega
  have hu₂ : (u + 2).Prime := (mul_prime_p2_iff (by decide : Nat.Prime 3) (by omega)).mp
    (show P2 (3 * (u + 2)) from h8 ▸ h.2.2.2.2)
  exact ⟨u, hu, hu₂, hq⟩

theorem left_three_complete {n q : ℕ} (hn₆ : n % 6 = 4)
    (h : Witness n q) (hp : n - q = 3) :
    ∃ u, u.Prime ∧ (u + 2).Prime ∧ q + 2 = 3 * u ∧
      ((n = 10 ∧ q = 7 ∧ u = 3) ∨ (n = 16 ∧ q = 13 ∧ u = 5) ∨
        (n % 5 = 4 ∧ q % 5 = 1 ∧ u % 5 = 1)) := by
  obtain ⟨u, hu, hu₂, he⟩ := left_three_cofactor hn₆ h hp
  have hSum := Nat.sub_add_cancel h.1
  have hMin := right_ge_five h
  have hQ5 := prime_nonzero_mod (by decide : Nat.Prime 5) h.2.2.1.1 (by omega)
  have hT5 := prime_nonzero_mod (by decide : Nat.Prime 5) h.2.2.2.1 (by omega)
  have hQ : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 := by omega
  refine ⟨u, hu, hu₂, he, ?_⟩
  rcases hQ with h1 | h2 | h3
  · exact Or.inr (Or.inr ⟨by omega, h1, by omega⟩)
  · have h5 : 5 ∣ u + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hu₂).mp h5
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · have h5 : 5 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hu).mp h5
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)

theorem left_three_normalization {n q : ℕ}
    (hn₆ : n % 6 = 4) (hn₅ : n % 5 = 1 ∨ n % 5 = 4)
    (h : Witness n q) (hp : n - q = 3) :
    ∃ u, u.Prime ∧ (u + 2).Prime ∧ q + 2 = 3 * u ∧
      ((n % 5 = 1 ∧ q = 13 ∧ n = 16 ∧ u = 5) ∨
        (n % 5 = 4 ∧ q % 5 = 1 ∧ u % 5 = 1)) := by
  obtain ⟨u, hu, hu₂, he, hh⟩ := left_three_complete hn₆ h hp
  refine ⟨u, hu, hu₂, he, ?_⟩
  rcases hh with ⟨hN, _, _⟩ | ⟨hN, hQ, hU⟩ | hh
  · omega
  · exact Or.inl ⟨by omega, hQ, hN, hU⟩
  · exact Or.inr hh

theorem left_three_witness_iff {n q u : ℕ} (hp : n - q = 3) (hu : 1 < u)
    (he : q + 2 = 3 * u) :
    Witness n q ↔ q.Prime ∧ (q + 6).Prime ∧ u.Prime ∧ (u + 2).Prime := by
  have hLe : q ≤ n := by omega
  have h8 : q + 8 = 3 * (u + 2) := by omega
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hChen : Chen 3 := ⟨h3, by simp [Nat.primeFactorsList_prime h5]⟩
  change q ≤ n ∧ Chen (n - q) ∧ (q.Prime ∧ P2 (q + 2)) ∧
    ((q + 6).Prime ∧ P2 (q + 8)) ↔ _
  rw [hp, he, h8, mul_prime_p2_iff h3 hu, mul_prime_p2_iff h3 (by omega)]
  tauto

theorem regular_five_geometry {n q : ℕ} (hn₆ : n % 6 = 4) (h : Witness n q)
    (hp₅ : 5 < n - q) (hq₅ : 5 < q) :
    let p := n - q
    p % 6 = 5 ∧ q % 6 = 5 ∧ (q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3) ∧
      q % 5 ≠ n % 5 ∧ (5 ∣ q + 2 ↔ q % 5 = 3) ∧ (5 ∣ q + 8 ↔ q % 5 = 2) ∧
      (5 ∣ p + 2 ↔ q % 5 = (n + 2) % 5) := by
  dsimp only
  obtain ⟨hqN, hp, hq, ht⟩ := h
  have hSum := Nat.sub_add_cancel hqN
  have hP6 := prime_mod_six hp.1 (by omega)
  have hQ6 := prime_mod_six hq.1 (by omega)
  have hP5 := prime_nonzero_mod (by decide : Nat.Prime 5) hp.1 hp₅
  have hQ5 := prime_nonzero_mod (by decide : Nat.Prime 5) hq.1 hq₅
  have hT5 := prime_nonzero_mod (by decide : Nat.Prime 5) ht.1 (by omega)
  have hMods : (n - q) % 6 = 5 ∧ q % 6 = 5 := by
    rcases hP6 with hP | hP <;> rcases hQ6 with hQ | hQ <;> omega
  have hSum5 : n % 5 = ((n - q) % 5 + q % 5) % 5 := by
    calc
      _ = (n - q + q) % 5 := congrArg (· % 5) hSum.symm
      _ = _ := Nat.add_mod ..
  have hLeft5 : (n + 2) % 5 = ((n - q + 2) % 5 + q % 5) % 5 := by
    calc
      _ = (n - q + 2 + q) % 5 := by congr 1; omega
      _ = _ := Nat.add_mod ..
  refine ⟨hMods.1, hMods.2, by omega, by omega, ?_, ?_, ?_⟩ <;>
    simp only [Nat.dvd_iff_mod_eq_zero] <;> omega

theorem regular_residue_table {n q : ℕ} (hn₆ : n % 6 = 4)
    (hn₅ : n % 5 = 1 ∨ n % 5 = 4) (h : Witness n q)
    (hp₅ : 5 < n - q) (hq₅ : 5 < q) :
    let p := n - q
    p % 6 = 5 ∧ q % 6 = 5 ∧
      ((q % 5 = 2 ∧ 5 ∣ q + 8 ∧ ¬ 5 ∣ q + 2 ∧ ¬ 5 ∣ p + 2) ∨
       (q % 5 = 3 ∧ 5 ∣ q + 2 ∧ ¬ 5 ∣ q + 8 ∧ (5 ∣ p + 2 ↔ n % 5 = 1)) ∨
       (n % 5 = 4 ∧ q % 5 = 1 ∧ 5 ∣ p + 2 ∧ ¬ 5 ∣ q + 2 ∧ ¬ 5 ∣ q + 8)) := by
  dsimp only
  obtain ⟨hP6, hQ6, hChoices, hNo, hM, hT, hP⟩ := regular_five_geometry hn₆ h hp₅ hq₅
  refine ⟨hP6, hQ6, ?_⟩
  simp only [hM, hT, hP]
  rcases hn₅ with h1 | h4 <;> rcases hChoices with hq₁ | hq₂ | hq₃ <;> omega

def farRight (u : ℕ) : ℕ := 5 * u - 8
def nearRight (u : ℕ) : ℕ := 5 * u - 2

theorem far_right_witness_iff {n u : ℕ} (hu : 5 ≤ u) :
    Witness n (farRight u) ↔ farRight u ≤ n ∧ Chen (n - farRight u) ∧
      u.Prime ∧ (farRight u).Prime ∧ (nearRight u).Prime ∧ P2 (5 * u - 6) := by
  have h₂ : farRight u + 2 = 5 * u - 6 := by unfold farRight; omega
  have h₆ : farRight u + 6 = nearRight u := by unfold farRight nearRight; omega
  have h₈ : farRight u + 8 = 5 * u := by unfold farRight; omega
  change farRight u ≤ n ∧ Chen (n - farRight u) ∧
      ((farRight u).Prime ∧ P2 (farRight u + 2)) ∧
        ((farRight u + 6).Prime ∧ P2 (farRight u + 8)) ↔ _
  rw [h₂, h₆, h₈, mul_prime_p2_iff (by decide : Nat.Prime 5) (by omega)]
  tauto

theorem near_right_witness_iff {n u : ℕ} (hu : 5 ≤ u) :
    Witness n (nearRight u) ↔ nearRight u ≤ n ∧ Chen (n - nearRight u) ∧
      u.Prime ∧ (nearRight u).Prime ∧ (5 * u + 4).Prime ∧ P2 (5 * u + 6) := by
  have h₂ : nearRight u + 2 = 5 * u := by unfold nearRight; omega
  have h₆ : nearRight u + 6 = 5 * u + 4 := by unfold nearRight; omega
  have h₈ : nearRight u + 8 = 5 * u + 6 := by unfold nearRight; omega
  change nearRight u ≤ n ∧ Chen (n - nearRight u) ∧
      ((nearRight u).Prime ∧ P2 (nearRight u + 2)) ∧
        ((nearRight u + 6).Prime ∧ P2 (nearRight u + 8)) ↔ _
  rw [h₂, h₆, h₈, mul_prime_p2_iff (by decide : Nat.Prime 5) (by omega)]
  tauto

theorem left_five_witness_iff {n q v : ℕ} (hLe : q ≤ n) (hv : 1 < v)
    (h5 : n - q + 2 = 5 * v) :
    Witness n q ↔ (n - q).Prime ∧ v.Prime ∧ Chen q ∧ Chen (q + 6) := by
  change q ≤ n ∧ ((n - q).Prime ∧ P2 (n - q + 2)) ∧ Chen q ∧ Chen (q + 6) ↔ _
  rw [h5, mul_prime_p2_iff (by decide : Nat.Prime 5) hv]
  tauto

theorem regular_affine_cover {n q : ℕ} (hn₆ : n % 6 = 4)
    (hn₅ : n % 5 = 1 ∨ n % 5 = 4) (h : Witness n q)
    (hp₅ : 5 < n - q) (hq₅ : 5 < q) :
    let p := n - q
    (q % 5 = 2 ∧ ∃ u, u.Prime ∧ u % 6 = 5 ∧ q = farRight u ∧ ¬ 5 ∣ p + 2) ∨
    (q % 5 = 3 ∧ ∃ u, u.Prime ∧ u % 6 = 5 ∧ q = nearRight u ∧
      ((n % 5 = 1 ∧ ∃ v, v.Prime ∧ v % 6 = 5 ∧ p = nearRight v ∧
        5 * (u + v) = n + 4) ∨
       (n % 5 = 4 ∧ ¬ 5 ∣ p + 2))) ∨
    (n % 5 = 4 ∧ q % 5 = 1 ∧ ∃ v, v.Prime ∧ v % 6 = 5 ∧ p = nearRight v) := by
  dsimp only
  obtain ⟨hp₆, hq₆, hTable⟩ := regular_residue_table hn₆ hn₅ h hp₅ hq₅
  have hSum := Nat.sub_add_cancel h.1
  have hFive : Nat.Prime 5 := by decide
  rcases hTable with ⟨hq₂, hd, _, hp2⟩ | ⟨hq₃, hd, _, hP⟩ | ⟨hn₄, hq₁, hd, _, _⟩
  · obtain ⟨u, hu, he⟩ := cofactor_prime hFive (by omega) hd h.2.2.2.2
    exact Or.inl ⟨hq₂, u, hu, by omega, by unfold farRight; omega, hp2⟩
  · obtain ⟨u, hu, he⟩ := cofactor_prime hFive (by omega) hd h.2.2.1.2
    refine Or.inr (Or.inl ⟨hq₃, u, hu, by omega, by unfold nearRight; omega, ?_⟩)
    rcases hn₅ with h1 | h4
    · obtain ⟨v, hv, hvEq⟩ := cofactor_prime hFive (by omega) (hP.mpr h1) h.2.1.2
      exact Or.inl ⟨h1, v, hv, by omega, by unfold nearRight; omega, by omega⟩
    · exact Or.inr ⟨h4, fun hd => by have := hP.mp hd; omega⟩
  · obtain ⟨v, hv, he⟩ := cofactor_prime hFive (by omega) hd h.2.1.2
    exact Or.inr (Or.inr ⟨hn₄, hq₁, v, hv, by omega, by unfold nearRight; omega⟩)

theorem right_affine_residues {u : ℕ} (hu : 5 ≤ u) (hSix : u % 6 = 5) :
    farRight u % 30 = 17 ∧ nearRight u % 30 = 23 := by
  unfold farRight nearRight
  omega

theorem far_right_window {L U u : ℕ} (hu : 5 ≤ u) :
    farRight u ∈ Ioc L U ↔ u ∈ Ioc ((L + 8) / 5) ((U + 8) / 5) := by
  simp only [farRight, mem_Ioc]
  omega

theorem near_right_window {L U u : ℕ} (hu : 5 ≤ u) :
    nearRight u ∈ Ioc L U ↔ u ∈ Ioc ((L + 2) / 5) ((U + 2) / 5) := by
  simp only [nearRight, mem_Ioc]
  omega

theorem common_right_window {L U u : ℕ} (hu : 5 ≤ u) :
    (farRight u ∈ Ioc L U ∧ nearRight u ∈ Ioc L U) ↔
      u ∈ Ioc ((L + 8) / 5) ((U + 2) / 5) := by
  rw [far_right_window hu, near_right_window hu]
  simp only [mem_Ioc]
  omega

theorem reflected_left_window {L U n v : ℕ} (hL : L ≤ U) (hU : U ≤ n)
    (hv : 5 * v ≤ n + 2) :
    n + 2 - 5 * v ∈ Ioc L U ↔ v ∈ Icc ((n + 6 - U) / 5) ((n + 1 - L) / 5) := by
  simp only [mem_Ioc, mem_Icc]
  omega

theorem same_cofactor_shift {u : ℕ} (hu : 5 ≤ u) (n : ℕ) :
    nearRight u = farRight u + 6 ∧
    (farRight u + 8) / 5 = u ∧ (nearRight u + 2) / 5 = u ∧
    n - nearRight u = (n - farRight u) - 6 := by
  unfold farRight nearRight
  omega

theorem same_target_shift_iff {u n : ℕ} (hu : 5 ≤ u) (h : Witness n (farRight u)) :
    Witness n (nearRight u) ↔
      nearRight u ≤ n ∧ Chen (n - nearRight u) ∧ Chen (farRight u + 12) := by
  have hShift := (same_cofactor_shift hu n).1
  have hRight : Chen (nearRight u) := by rw [hShift]; exact h.2.2.2
  have hNext : nearRight u + 6 = farRight u + 12 := by omega
  constructor
  · intro hB
    refine ⟨hB.1, hB.2.1, ?_⟩
    rw [← hNext]
    exact hB.2.2.2
  · rintro ⟨hLe, hP, hT⟩
    exact ⟨hLe, hP, hRight, by rwa [hNext]⟩

theorem same_left_on_shift_iff {u n : ℕ} (hu : 5 ≤ u) (h : Witness n (farRight u)) :
    Witness (n + 6) (nearRight u) ↔ Chen (farRight u + 12) := by
  have hShift := (same_cofactor_shift hu n).1
  have hLeft : n + 6 - nearRight u = n - farRight u := by omega
  have hNext : nearRight u + 6 = farRight u + 12 := by omega
  have hL : nearRight u ≤ n + 6 := by have := h.1; omega
  have hRight : Chen (nearRight u) := by rw [hShift]; exact h.2.2.2
  constructor
  · intro hB
    rw [← hNext]
    exact hB.2.2.2
  · intro hT
    exact ⟨hL, by rw [hLeft]; exact h.2.1, hRight, by rwa [hNext]⟩

theorem selected_far_wheel_shift {u : ℕ} (hu : 5 ≤ u)
    (h : farRight u % 1050 = 347 ∨ farRight u % 1050 = 647) :
    (u % 210 = 71 ∧ nearRight u % 1050 = 353) ∨
      (u % 210 = 131 ∧ nearRight u % 1050 = 653) := by
  unfold farRight nearRight at *
  omega

theorem near_left_twenty_five_iff {n u : ℕ} (hu : 5 ≤ u)
    (hLe : nearRight u ≤ n) (hU : u % 5 = 1) :
    25 ∣ n - nearRight u + 2 ↔ n % 25 = 1 := by
  simp only [Nat.dvd_iff_mod_eq_zero, nearRight] at hLe ⊢
  omega

theorem selected_pair_prime_boundary {n u : ℕ} (hu : 5 ≤ u)
    (hn : n % 25 = 1) (hU : u % 5 = 1) (h : Witness n (nearRight u)) :
    n - nearRight u = 23 := by
  have h25 := (near_left_twenty_five_iff hu h.1 hU).mpr hn
  have h5 : 5 ∣ n - nearRight u + 2 := dvd_trans (by decide : 5 ∣ 25) h25
  have hLeft := h.2.1.1.two_le
  have hLarge : 5 < n - nearRight u + 2 := by
    obtain ⟨b, hb⟩ := h25
    omega
  obtain ⟨v, _, he, hSq⟩ := forced_five_square hLarge h5 h.2.1.2
  have hv := hSq.mp h25
  omega

theorem selected_pair_mod25_fails_in_narrow_window {X n u : ℕ} (hX : 64 ≤ X)
    (hn : n ∈ ChenPowerRows.window X) (hN25 : n % 25 = 1) (hu : 5 ≤ u)
    (hR : farRight u % 1050 = 347 ∨ farRight u % 1050 = 647)
    (hWin : nearRight u ∈ Ioc (5 * X / 6) (7 * X / 8)) :
    ¬ Witness n (nearRight u) := by
  intro h
  have hU : u % 5 = 1 := by
    rcases selected_far_wheel_shift hu hR with h | h <;> omega
  have hBoundary := selected_pair_prime_boundary hu hN25 hU h
  have hLow := (mem_Icc.mp (mem_filter.mp hn).1).1
  have hUp := (mem_Ioc.mp hWin).2
  omega

theorem mod25_lift_escape {n u : ℕ} (hu : 5 ≤ u) (hN : n % 25 = 1)
    (hU : u % 5 = 1) (hLe : nearRight (u + 42) ≤ n) :
    farRight (u + 42) = farRight u + 210 ∧
      (u + 42) % 5 = 3 ∧ ¬ 25 ∣ n - nearRight (u + 42) + 2 := by
  simp only [farRight, nearRight, Nat.dvd_iff_mod_eq_zero] at hLe ⊢
  omega

private theorem chen_of_prime_companion {a : ℕ} (ha : a.Prime) (h₂ : (a + 2).Prime) :
    Chen a := by
  exact ⟨ha, by simp [Nat.primeFactorsList_prime h₂]⟩

private theorem chen_of_factored_companion {a r s : ℕ} (ha : a.Prime) (hr : r.Prime)
    (hs : s.Prime) (hEq : a + 2 = r * s) : Chen a := by
  refine ⟨ha, ?_⟩
  rw [hEq]
  exact (mul_prime_p2_iff hr hs.one_lt).mpr hs

theorem common_narrow_window_with_square :
    616 ∈ Chen39CofactorChenCore.hardTargets 404 ∧
    Witness 616 (farRight 71) ∧ Witness 616 (nearRight 71) ∧
    farRight 71 ∈ Ioc (5 * 404 / 6) (7 * 404 / 8) ∧
    nearRight 71 ∈ Ioc (5 * 404 / 6) (7 * 404 / 8) ∧
    farRight 71 % 1050 = Chen39TrueChenShiftTransfer.rightWheel 616 ∧
    nearRight 71 + 8 = 19 ^ 2 := by
  have hA : Witness 616 347 := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · change Chen 269
      exact chen_of_prime_companion (by norm_num) (by norm_num)
    · exact chen_of_prime_companion (by norm_num) (by norm_num)
    · exact chen_of_factored_companion (r := 5) (s := 71)
        (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hB : Witness 616 353 := by
    refine ⟨by decide, ?_, ?_, ?_⟩
    · change Chen 263
      exact chen_of_factored_companion (r := 5) (s := 53)
        (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact chen_of_factored_companion (r := 5) (s := 71)
        (by norm_num) (by norm_num) (by norm_num) (by decide)
    · exact chen_of_factored_companion (r := 19) (s := 19)
        (by norm_num) (by norm_num) (by norm_num) (by decide)
  refine ⟨?_, hA, hB, ?_, ?_, ?_, ?_⟩
  · norm_num [Chen39CofactorChenCore.hardTargets, ChenPowerRows.window, mem_Icc]
  all_goals norm_num [farRight, nearRight, mem_Ioc, Chen39TrueChenShiftTransfer.rightWheel]

theorem legal_twenty_five_examples :
    Witness 46 (farRight 5) ∧ Witness 46 (nearRight 5) ∧ Witness 64 41 := by
  have h17 : Chen 17 := chen_of_prime_companion (by norm_num) (by norm_num)
  have h23 : Chen 23 := chen_of_factored_companion (r := 5) (s := 5)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h29 : Chen 29 := chen_of_prime_companion (by norm_num) (by norm_num)
  have h41 : Chen 41 := chen_of_prime_companion (by norm_num) (by norm_num)
  have h47 : Chen 47 := chen_of_factored_companion (r := 7) (s := 7)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  exact ⟨⟨by decide, h29, h17, h23⟩, ⟨by decide, h23, h23, h29⟩, ⟨by decide, h23, h41, h47⟩⟩

theorem legal_small_three_examples : Witness 10 7 ∧ Witness 16 13 ∧ Witness 34 31 := by
  refine ⟨(left_three_witness_iff (u := 3) (by decide) (by decide) (by decide)).2 ?_,
    (left_three_witness_iff (u := 5) (by decide) (by decide) (by decide)).2 ?_,
    (left_three_witness_iff (u := 11) (by decide) (by decide) (by decide)).2 ?_⟩ <;>
    norm_num

theorem selected_pair_legal_mod25_example :
    376 % 25 = 1 ∧ Witness 376 (farRight 71) ∧ Witness 376 (nearRight 71) ∧
      376 - nearRight 71 + 2 = 25 := by
  have hA := common_narrow_window_with_square.2.1
  have hB := common_narrow_window_with_square.2.2.1
  have h29 : Chen 29 := chen_of_prime_companion (by norm_num) (by norm_num)
  have h23 : Chen 23 := chen_of_factored_companion (r := 5) (s := 5)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  exact ⟨by decide, ⟨by decide, h29, hA.2.2.1, hA.2.2.2⟩,
    ⟨by decide, h23, hB.2.2.1, hB.2.2.2⟩, by decide⟩

theorem common_mod_four_narrow_window :
    1474 ∈ Chen39CofactorChenCore.hardTargets 747 ∧ 1474 % 5 = 4 ∧
      Witness 1474 (farRight 131) ∧ Witness 1474 (nearRight 131) ∧
      farRight 131 ∈ Ioc (5 * 747 / 6) (7 * 747 / 8) ∧
      nearRight 131 ∈ Ioc (5 * 747 / 6) (7 * 747 / 8) := by
  have hQ₀ : Chen 647 := chen_of_factored_companion (r := 11) (s := 59)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hQ₁ : Chen 653 := chen_of_factored_companion (r := 5) (s := 131)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hQ₂ : Chen 659 := chen_of_prime_companion (by norm_num) (by norm_num)
  have hP₀ : Chen 827 := chen_of_prime_companion (by norm_num) (by norm_num)
  have hP₁ : Chen 821 := chen_of_prime_companion (by norm_num) (by norm_num)
  refine ⟨?_, by decide, ⟨by decide, hP₀, hQ₀, hQ₁⟩,
    ⟨by decide, hP₁, hQ₁, hQ₂⟩, ?_, ?_⟩
  · norm_num [Chen39CofactorChenCore.hardTargets, ChenPowerRows.window, mem_Icc]
  all_goals norm_num [farRight, nearRight, mem_Ioc]

theorem lifted_twenty_five_narrow_window :
    1126 ∈ Chen39CofactorChenCore.hardTargets 644 ∧ 1126 % 25 = 1 ∧
    farRight 113 = Chen39TrueChenShiftTransfer.rightWheel 1126 + 210 ∧
    Witness 1126 (farRight 113) ∧ Witness 1126 (nearRight 113) ∧
    farRight 113 ∈ Ioc (5 * 644 / 6) (7 * 644 / 8) ∧
    nearRight 113 ∈ Ioc (5 * 644 / 6) (7 * 644 / 8) := by
  have hQ₀ : Chen 557 := chen_of_factored_companion (r := 13) (s := 43)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hQ₁ : Chen 563 := chen_of_factored_companion (r := 5) (s := 113)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hQ₂ : Chen 569 := chen_of_prime_companion (by norm_num) (by norm_num)
  refine ⟨?_, by decide, ?_, ⟨by decide, hQ₂, hQ₀, hQ₁⟩,
    ⟨by decide, hQ₁, hQ₁, hQ₂⟩, ?_, ?_⟩
  · norm_num [Chen39CofactorChenCore.hardTargets, ChenPowerRows.window, mem_Icc]
  all_goals norm_num [farRight, nearRight, mem_Ioc, Chen39TrueChenShiftTransfer.rightWheel]

#print axioms exists_iff_frozen
#print axioms forced_five_square
#print axioms small_or_regular
#print axioms left_five_forces_target_one
#print axioms left_five_complete
#print axioms left_three_complete
#print axioms left_three_normalization
#print axioms left_three_witness_iff
#print axioms regular_five_geometry
#print axioms regular_affine_cover
#print axioms far_right_witness_iff
#print axioms near_right_witness_iff
#print axioms left_five_witness_iff
#print axioms common_right_window
#print axioms reflected_left_window
#print axioms same_target_shift_iff
#print axioms same_left_on_shift_iff
#print axioms selected_far_wheel_shift
#print axioms near_left_twenty_five_iff
#print axioms selected_pair_mod25_fails_in_narrow_window
#print axioms mod25_lift_escape
#print axioms common_narrow_window_with_square
#print axioms legal_twenty_five_examples
#print axioms legal_small_three_examples
#print axioms selected_pair_legal_mod25_example
#print axioms common_mod_four_narrow_window
#print axioms lifted_twenty_five_narrow_window

end Chen39HardPairGeometry
