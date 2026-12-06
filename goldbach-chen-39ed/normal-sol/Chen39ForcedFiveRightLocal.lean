import Chen39FixedCofactor

/-! Local support and genuine shifts for the row with `q + 8 = 5 * b`. -/

namespace Chen39ForcedFiveRightLocal

open ChenForcedFiveConvolution (Chen P2 five_mul_p2_iff)
open Chen39FixedCofactor (two_factors_iff minFac_of_sorted_primes)
open Finset

def rightAt (b : ℕ) : ℕ := 5 * b - 8

def RightFive (b : ℕ) : Prop :=
  b % 6 = 5 ∧ b.Prime ∧ (rightAt b).Prime ∧ (5 * b - 2).Prime ∧ P2 (5 * b - 6)

def WitnessFive (n b : ℕ) : Prop :=
  rightAt b ≤ n ∧ Chen (n - rightAt b) ∧ RightFive b

def RawWitnessFive (n b : ℕ) : Prop :=
  ∃ q ≤ n, q + 8 = 5 * b ∧ Chen (n - q) ∧ Chen q ∧ Chen (q + 6)

theorem small_right_only {b : ℕ} (h : RightFive b) (hb : b ≤ 7) :
    b = 5 ∧ rightAt b = 17 := by
  have hm := h.1
  unfold rightAt
  omega

private theorem prime_eq_of_mod_zero {l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (he : r % l = 0) : r = l :=
  ((Nat.prime_dvd_prime_iff_eq hl hr).mp (Nat.dvd_of_mod_eq_zero he)).symm

private theorem prime_not_zero_mod {l r : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hle : l < r) : r % l ≠ 0 :=
  fun he => hle.ne' (prime_eq_of_mod_zero hl hr he)

private theorem prime_mod6 {r : ℕ} (hr : r.Prime) (hlarge : 3 < r) :
    r % 6 = 1 ∨ r % 6 = 5 := by
  have h2 := prime_not_zero_mod (by decide : Nat.Prime 2) hr (by omega)
  have h3 := prime_not_zero_mod (by decide : Nat.Prime 3) hr hlarge
  omega

/-- This row covers exactly the actual three Chen marks with the factor five on the far shift. -/
theorem witness_five_iff {n b : ℕ} (hn₆ : n % 6 = 4) (hn₅ : n % 5 = 1 ∨ n % 5 = 4) :
    RawWitnessFive n b ↔ WitnessFive n b := by
  constructor
  · rintro ⟨q, hqn, hmul, hLeft, hRight, hSix⟩
    have hb : b.Prime := (five_mul_p2_iff (show 1 < b by omega)).mp (by
      rw [← hmul]
      exact hSix.2)
    have hb₂ : b ≠ 2 := by
      intro he
      have hq : q + 6 = 8 := by omega
      exact (by decide : ¬ Nat.Prime 8) (hq ▸ hSix.1)
    have hb₃ : b ≠ 3 := by
      intro he
      have hq : q = 7 := by omega
      have hp₀ : (n - q) % 3 = 0 := by omega
      have hp := prime_eq_of_mod_zero (by decide : Nat.Prime 3) hLeft.1 hp₀
      omega
    have hbL : 3 < b := by have h := hb.two_le; omega
    have hb₆ : b % 6 = 5 := by
      rcases prime_mod6 hb hbL with h | h
      · have hq₀ : q % 3 = 0 := by omega
        have he := prime_eq_of_mod_zero (by decide : Nat.Prime 3) hRight.1 hq₀
        omega
      · exact h
    have hq : rightAt b = q := by unfold rightAt; omega
    have hs : 5 * b - 2 = q + 6 := by omega
    have ht : 5 * b - 6 = q + 2 := by omega
    exact ⟨hq ▸ hqn, hq ▸ hLeft, hb₆, hb, hq ▸ hRight.1,
      by rw [hs]; exact hSix.1, by rw [ht]; exact hRight.2⟩
  · rintro ⟨hLe, hLeft, hb₆, hb, hq, hs, ht⟩
    have hge : 5 ≤ b := by omega
    have hmul : rightAt b + 8 = 5 * b := by unfold rightAt; omega
    have h6 : rightAt b + 6 = 5 * b - 2 := by unfold rightAt; omega
    have h2 : rightAt b + 2 = 5 * b - 6 := by unfold rightAt; omega
    refine ⟨rightAt b, hLe, hmul, hLeft, ⟨hq, by rwa [h2]⟩, ⟨by rwa [h6], ?_⟩⟩
    rw [hmul]
    exact (five_mul_p2_iff hb.one_lt).mpr hb

theorem witness_residues {n b : ℕ} (hn₆ : n % 6 = 4) (hn₅ : n % 5 = 1 ∨ n % 5 = 4)
    (h : WitnessFive n b) :
    rightAt b % 30 = 17 ∧ (n - rightAt b) % 30 = (if n % 5 = 1 then 29 else 17) := by
  obtain ⟨hle, _, hb₆, _, _, _, _⟩ := h
  unfold rightAt at *
  rcases hn₅ with hn | hn
  · rw [ite_eq_left hn]
    constructor <;> omega
  · rw [ite_eq_right (by omega : n % 5 ≠ 1)]
    constructor <;> omega

/-- At scale at least the square of a prime, a divisor of a P2 input is its least factor. -/
theorem least_factor_p2_iff_divides {l t : ℕ} (hl : l.Prime) (hp2 : P2 t)
    (hsize : l ^ 2 ≤ t) : t.minFac = l ↔ t % l = 0 := by
  constructor
  · intro ht
    have hd := t.minFac_dvd
    rw [ht] at hd
    exact Nat.mod_eq_zero_of_dvd hd
  · intro ht
    have hlT : l < t := by
      have hsq : l < l ^ 2 := by
        simpa only [pow_two, mul_one] using Nat.mul_lt_mul_of_pos_left hl.one_lt hl.pos
      exact hsq.trans_le hsize
    have hnp : ¬ t.Prime := fun hp => hlT.ne' (prime_eq_of_mod_zero hl hp ht)
    obtain ⟨⟨a, u⟩, ⟨ha, hu, hau, hmul⟩, _⟩ :=
      (two_factors_iff (hl.one_lt.trans hlT)).mp ⟨hp2, hnp⟩
    have hmin := minFac_of_sorted_primes ha hu hau
    rw [hmul] at hmin
    have hdiv : l ∣ a * u := hmul.symm ▸ Nat.dvd_of_mod_eq_zero ht
    rcases hl.dvd_mul.mp hdiv with hd | hd
    · exact hmin.trans ((Nat.prime_dvd_prime_iff_eq hl ha).mp hd).symm
    · have heq := (Nat.prime_dvd_prime_iff_eq hl hu).mp hd
      have hmulLe : l * l ≤ a * l := by
        rw [heq, hmul]
        rw [← heq]
        simpa only [pow_two] using hsize
      have hle := Nat.le_of_mul_le_mul_right hmulLe hl.pos
      have haeq : a = l := by omega
      exact hmin.trans haeq

theorem least_factor_iff_divides {l b : ℕ} (hl : l.Prime) (h : RightFive b)
    (hsize : l ^ 2 ≤ 5 * b - 6) :
    (5 * b - 6).minFac = l ↔ (5 * b - 6) % l = 0 :=
  least_factor_p2_iff_divides hl h.2.2.2.2 hsize

theorem exceptional_seven_iff {b : ℕ} (h : RightFive b) (hb : 7 < b) :
    (5 * b - 6).minFac = 7 ↔ b % 7 = 4 := by
  have hb₆ := h.1
  have hsize : 7 ^ 2 ≤ 5 * b - 6 := by norm_num; omega
  rw [least_factor_iff_divides (by decide : Nat.Prime 7) h hsize]
  omega

theorem right_residues_seven {b : ℕ} (h : RightFive b) (hb : 7 < b) :
    b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 4 ∨ b % 7 = 5 := by
  have hl : Nat.Prime 7 := by decide
  have r₀ := prime_not_zero_mod hl h.2.1 hb
  have r₁ := prime_not_zero_mod hl h.2.2.1 (by unfold rightAt; omega)
  have r₂ := prime_not_zero_mod hl h.2.2.2.1 (by omega)
  unfold rightAt at r₁
  omega

theorem right_residues_seven_all {b : ℕ} (h : RightFive b) :
    b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 4 ∨ b % 7 = 5 := by
  by_cases hb : 7 < b
  · exact right_residues_seven h hb
  · obtain ⟨rfl, _⟩ := small_right_only h (by omega)
    decide

theorem exceptional_seven_iff_all {b : ℕ} (h : RightFive b) :
    (5 * b - 6).minFac = 7 ↔ b % 7 = 4 := by
  by_cases hb : 7 < b
  · exact exceptional_seven_iff h hb
  · obtain ⟨rfl, _⟩ := small_right_only h (by omega)
    refine iff_of_false ?_ (by decide)
    intro he
    have hd := Nat.minFac_dvd (5 * 5 - 6)
    rw [he] at hd
    exact (by decide : ¬ (7 : ℕ) ∣ 19) hd

theorem ordinary_residues_seven {b : ℕ} (h : RightFive b) (hb : 7 < b)
    (hOrd : (5 * b - 6).minFac ≠ 7) : b % 7 = 1 ∨ b % 7 = 2 ∨ b % 7 = 5 := by
  have hRes := right_residues_seven h hb
  have hn : b % 7 ≠ 4 := fun h4 => hOrd ((exceptional_seven_iff h hb).mpr h4)
  omega

theorem shift_two_only {b k : ℕ} (h : RightFive b) (h' : RightFive (b + k)) (hb : 7 < b)
    (hk : k % 7 = 2) : b % 7 = 2 ∧ (b + k) % 7 = 4 := by
  have hRes := right_residues_seven h hb
  have hRes' := right_residues_seven h' (by omega)
  omega

theorem shift_five_only {b k : ℕ} (h : RightFive b) (h' : RightFive (b + k)) (hb : 7 < b)
    (hk : k % 7 = 5) : b % 7 = 4 ∧ (b + k) % 7 = 2 := by
  have hRes := right_residues_seven h hb
  have hRes' := right_residues_seven h' (by omega)
  omega

theorem shift_two_only_all {b k : ℕ} (h : RightFive b) (h' : RightFive (b + k))
    (hk : k % 7 = 2) : b % 7 = 2 ∧ (b + k) % 7 = 4 := by
  have hRes := right_residues_seven_all h
  have hRes' := right_residues_seven_all h'
  omega

theorem shift_five_only_all {b k : ℕ} (h : RightFive b) (h' : RightFive (b + k))
    (hk : k % 7 = 5) : b % 7 = 4 ∧ (b + k) % 7 = 2 := by
  have hRes := right_residues_seven_all h
  have hRes' := right_residues_seven_all h'
  omega

theorem physical_shift {b k : ℕ} (hb : 2 ≤ b) :
    rightAt (b + k) - rightAt b = 5 * k := by unfold rightAt; omega

theorem physical_shift_seven {b k : ℕ} (h : RightFive b) (h' : RightFive (b + k))
    (hb : 7 < b) :
    ((rightAt (b + k) - rightAt b) % 7 = 3 →
      rightAt b % 7 = 2 ∧ rightAt (b + k) % 7 = 5) ∧
    ((rightAt (b + k) - rightAt b) % 7 = 4 →
      rightAt b % 7 = 5 ∧ rightAt (b + k) % 7 = 2) := by
  rw [physical_shift (by omega : 2 ≤ b)]
  constructor
  · intro hk
    have hr := shift_two_only h h' hb (by omega)
    unfold rightAt
    omega
  · intro hk
    have hr := shift_five_only h h' hb (by omega)
    unfold rightAt
    omega

theorem shared_left_shift {n n' b b' : ℕ} (hn : n ≤ n') (h : WitnessFive n b)
    (h' : WitnessFive n' b') (hLeft : n - rightAt b = n' - rightAt b') :
    n' - n = 5 * (b' - b) ∧ n' % 30 = n % 30 := by
  obtain ⟨hle, _, hd, _, _, _, _⟩ := h
  obtain ⟨hle', _, hd', _, _, _, _⟩ := h'
  unfold rightAt at *
  omega

theorem shared_left_mixed_slots {n n' b b' : ℕ} (hn : n ≤ n') (h : WitnessFive n b)
    (h' : WitnessFive n' b') (hb : 7 < b)
    (hLeft : n - rightAt b = n' - rightAt b') :
    ((n' - n) % 210 = 150 → b % 7 = 2 ∧ b' % 7 = 4) ∧
    ((n' - n) % 210 = 60 → b % 7 = 4 ∧ b' % 7 = 2) := by
  obtain ⟨hDiff, _⟩ := shared_left_shift hn h h' hLeft
  have hW := h.2.2
  have hW' := h'.2.2
  have hC : b ≤ b' := by
    have hle := h.1
    have hle' := h'.1
    have hb₆ := hW.1
    have hb₆' := hW'.1
    unfold rightAt at *
    omega
  have heq : b + (b' - b) = b' := Nat.add_sub_of_le hC
  rw [← heq] at hW'
  constructor
  · intro hs
    have hk : (b' - b) % 7 = 2 := by omega
    simpa only [heq] using shift_two_only hW hW' hb hk
  · intro hs
    have hk : (b' - b) % 7 = 5 := by omega
    simpa only [heq] using shift_five_only hW hW' hb hk

/-- For the indicated target residues the entire shared-left term vanishes at a large
left summand, including the exceptional factor-seven right row. -/
theorem shared_left_zero_on_target_slots {n n' b b' : ℕ} (hn : n ≤ n')
    (h : WitnessFive n b) (h' : WitnessFive n' b') (hb : 7 < b)
    (hP : 7 < n - rightAt b)
    (hslot : ((n' - n) % 210 = 150 ∧ n % 7 = 2) ∨
      ((n' - n) % 210 = 60 ∧ n % 7 = 5)) :
    n - rightAt b ≠ n' - rightAt b' := by
  intro hs
  have hshape := shared_left_mixed_slots hn h h' hb hs
  have hle := h.1
  apply prime_not_zero_mod (by decide : Nat.Prime 7) h.2.1.1 hP
  unfold rightAt at *
  rcases hslot with ⟨hd, hm⟩ | ⟨hd, hm⟩
  · have hz := (hshape.1 hd).1
    omega
  · have hz := (hshape.2 hd).1
    omega

theorem shared_left_forces_second_factor_seven {n n' b b' : ℕ} (hn : n ≤ n')
    (h : WitnessFive n b) (h' : WitnessFive n' b') (hb : 7 < b)
    (hsize : 7 ^ 2 ≤ n - rightAt b + 2) (hs : n - rightAt b = n' - rightAt b')
    (hslot : ((n' - n) % 210 = 150 ∧ n % 7 = 0) ∨
      ((n' - n) % 210 = 60 ∧ n % 7 = 3)) :
    (n - rightAt b + 2).minFac = 7 := by
  have hshape := shared_left_mixed_slots hn h h' hb hs
  have hle := h.1
  apply (least_factor_p2_iff_divides (by decide : Nat.Prime 7) h.2.1.2 hsize).mpr
  unfold rightAt at *
  rcases hslot with ⟨hd, hm⟩ | ⟨hd, hm⟩
  · have hz := (hshape.1 hd).1
    omega
  · have hz := (hshape.2 hd).1
    omega

theorem shared_left_mixed_slots_all {n n' b b' : ℕ} (hn : n ≤ n') (h : WitnessFive n b)
    (h' : WitnessFive n' b') (hLeft : n - rightAt b = n' - rightAt b') :
    ((n' - n) % 210 = 150 → b % 7 = 2 ∧ b' % 7 = 4) ∧
    ((n' - n) % 210 = 60 → b % 7 = 4 ∧ b' % 7 = 2) := by
  by_cases hb : 7 < b
  · exact shared_left_mixed_slots hn h h' hb hLeft
  · obtain ⟨h5, _⟩ := small_right_only h.2.2 (by omega)
    have hRes' := right_residues_seven_all h'.2.2
    have hdiff := (shared_left_shift hn h h' hLeft).1
    constructor <;> intro hslot <;> omega

private theorem left_residue_choice {n b : ℕ} (hn₆ : n % 6 = 4)
    (hn₅ : n % 5 = 1 ∨ n % 5 = 4) (h : WitnessFive n b) :
    (n - rightAt b) % 30 = 29 ∨ (n - rightAt b) % 30 = 17 := by
  have hp := (witness_residues hn₆ hn₅ h).2
  rcases hn₅ with hn | hn
  · rw [ite_eq_left hn] at hp
    exact Or.inl hp
  · rw [ite_eq_right (by omega : n % 5 ≠ 1)] at hp
    exact Or.inr hp

theorem shared_left_zero_on_target_slots_all {n n' b b' : ℕ} (hn : n ≤ n')
    (hn₆ : n % 6 = 4) (hn₅ : n % 5 = 1 ∨ n % 5 = 4)
    (h : WitnessFive n b) (h' : WitnessFive n' b')
    (hslot : ((n' - n) % 210 = 150 ∧ n % 7 = 2) ∨
      ((n' - n) % 210 = 60 ∧ n % 7 = 5)) :
    n - rightAt b ≠ n' - rightAt b' := by
  intro hs
  have hshape := shared_left_mixed_slots_all hn h h' hs
  have hp := left_residue_choice hn₆ hn₅ h
  have hlarge : 7 < n - rightAt b := by omega
  have hle := h.1
  apply prime_not_zero_mod (by decide : Nat.Prime 7) h.2.1.1 hlarge
  unfold rightAt at *
  rcases hslot with ⟨hd, hm⟩ | ⟨hd, hm⟩
  · have hz := (hshape.1 hd).1
    have hb₆ := h.2.2.1
    omega
  · have hz := (hshape.2 hd).1
    have hb₆ := h.2.2.1
    omega

theorem shared_left_forces_second_factor_seven_all {n n' b b' : ℕ} (hn : n ≤ n')
    (hn₆ : n % 6 = 4) (hn₅ : n % 5 = 1 ∨ n % 5 = 4)
    (h : WitnessFive n b) (h' : WitnessFive n' b') (hs : n - rightAt b = n' - rightAt b')
    (hslot : ((n' - n) % 210 = 150 ∧ n % 7 = 0) ∨
      ((n' - n) % 210 = 60 ∧ n % 7 = 3)) :
    (n - rightAt b + 2).minFac = 7 := by
  have hshape := shared_left_mixed_slots_all hn h h' hs
  have hle := h.1
  have hb₆ := h.2.2.1
  have hLoc : (n - rightAt b + 2) % 7 = 0 := by
    unfold rightAt at *
    rcases hslot with ⟨hd, hm⟩ | ⟨hd, hm⟩
    · have hz := (hshape.1 hd).1
      omega
    · have hz := (hshape.2 hd).1
      omega
  have hp := left_residue_choice hn₆ hn₅ h
  have hsize : 7 ^ 2 ≤ n - rightAt b + 2 := by norm_num; omega
  exact (least_factor_p2_iff_divides (by decide : Nat.Prime 7) h.2.1.2 hsize).mpr hLoc

noncomputable def trueWeight (f : ℕ → ℝ) (b : ℕ) : ℝ := by
  classical
  exact if RightFive b then f b else 0

noncomputable def residueWeight (r : ℕ) (f : ℕ → ℝ) (b : ℕ) : ℝ :=
  if b % 7 = r then trueWeight f b else 0

private theorem weighted_of_slots (f g : ℕ → ℝ) (b k r s : ℕ)
    (hSlot : RightFive b → RightFive (b + k) → b % 7 = r ∧ (b + k) % 7 = s) :
    trueWeight f b * trueWeight g (b + k) = residueWeight r f b * residueWeight s g (b + k) := by
  classical
  by_cases hb : RightFive b
  · by_cases hk : RightFive (b + k)
    · obtain ⟨hr, hs⟩ := hSlot hb hk
      simp [residueWeight, hr, hs]
    · simp [residueWeight, trueWeight, hk]
  · simp [residueWeight, trueWeight, hb]

/-- The two forbidden ordinary shifts each keep precisely one oriented mixed term. -/
theorem weighted_shift_exact (f g : ℕ → ℝ) (b k : ℕ) (hk : k % 7 = 2 ∨ k % 7 = 5) :
    trueWeight f b * trueWeight g (b + k) =
      if k % 7 = 2 then residueWeight 2 f b * residueWeight 4 g (b + k)
      else residueWeight 4 f b * residueWeight 2 g (b + k) := by
  rcases hk with h | h
  · rw [ite_eq_left h]
    exact weighted_of_slots f g b k 2 4 (fun hb hb' => shift_two_only_all hb hb' h)
  · rw [ite_eq_right (by omega : k % 7 ≠ 2)]
    exact weighted_of_slots f g b k 4 2 (fun hb hb' => shift_five_only_all hb hb' h)

def RegularRight {l : ℕ} (x : ZMod l) : Prop :=
  x ≠ 0 ∧ 5 * x - 8 ≠ 0 ∧ 5 * x - 2 ≠ 0 ∧ 5 * x - 6 ≠ 0

def RegularFull {l : ℕ} (n x : ZMod l) : Prop :=
  RegularRight x ∧ n + 8 - 5 * x ≠ 0 ∧ n + 10 - 5 * x ≠ 0

private theorem shift_cast (l b k : ℕ) (hk : k ≤ 5 * b) :
    ((5 * b - k : ℕ) : ZMod l) = 5 * (b : ZMod l) - (k : ZMod l) := by
  simp only [Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]

private theorem cast_nonzero_of_mod {l q : ℕ} (h : q % l ≠ 0) : (q : ZMod l) ≠ 0 := by
  intro he
  exact h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff q l).mp he))

private theorem free_shift_zero_iff_divides {l b : ℕ} (hb : 5 ≤ b) :
    5 * (b : ZMod l) - 6 = 0 ↔ l ∣ 5 * b - 6 := by
  have hcast := shift_cast l b 6 (by omega)
  simp only [Nat.cast_ofNat] at hcast
  rw [← hcast]
  exact ZMod.natCast_eq_zero_iff _ _

/-- Every actual input larger than the modulus has the ordinary local profile
exactly when its free Chen shift belongs to a different factor row. -/
theorem regular_iff_not_least_factor {l b : ℕ} (hl : l.Prime) (h : RightFive b)
    (hb : l < b) (hsize : l ^ 2 ≤ 5 * b - 6) :
    RegularRight (b : ZMod l) ↔ (5 * b - 6).minFac ≠ l := by
  have hb₆ := h.1
  have hb₅ : 5 ≤ b := by omega
  have h0 := cast_nonzero_of_mod (prime_not_zero_mod hl h.2.1 hb)
  have h1 := cast_nonzero_of_mod (prime_not_zero_mod hl h.2.2.1 (by unfold rightAt; omega))
  have h2 := cast_nonzero_of_mod (prime_not_zero_mod hl h.2.2.2.1 (by omega))
  have hcast1 := shift_cast l b 8 (by omega)
  have hcast2 := shift_cast l b 2 (by omega)
  simp only [Nat.cast_ofNat] at hcast1 hcast2
  unfold rightAt at h1
  rw [hcast1] at h1
  rw [hcast2] at h2
  have hlast : 5 * (b : ZMod l) - 6 = 0 ↔ (5 * b - 6).minFac = l :=
    (free_shift_zero_iff_divides hb₅).trans <|
      (Iff.intro Nat.mod_eq_zero_of_dvd Nat.dvd_of_mod_eq_zero).trans
        (least_factor_iff_divides hl h hsize).symm
  constructor
  · rintro ⟨_, _, _, hz⟩ he
    exact hz (hlast.mpr he)
  · intro he
    exact ⟨h0, h1, h2, fun hz => he (hlast.mp hz)⟩

private theorem five_ne_zero {l : ℕ} (hl : 5 < l) : (5 : ZMod l) ≠ 0 := by
  intro hz
  have hn := Nat.le_of_dvd (by decide : 0 < 5) ((ZMod.natCast_eq_zero_iff 5 l).mp hz)
  omega

theorem exceptional_residue {l b : ℕ} (hl : l.Prime) (hl₅ : 5 < l) (h : RightFive b)
    (hsize : l ^ 2 ≤ 5 * b - 6) :
    (5 * b - 6).minFac = l ↔ (b : ZMod l) = (6 : ZMod l) * (5 : ZMod l)⁻¹ := by
  let : Fact l.Prime := ⟨hl⟩
  have hb₆ := h.1
  have hb₅ : 5 ≤ b := by omega
  rw [least_factor_iff_divides hl h hsize,
    ← (Iff.intro Nat.mod_eq_zero_of_dvd Nat.dvd_of_mod_eq_zero :
      l ∣ 5 * b - 6 ↔ (5 * b - 6) % l = 0),
    ← free_shift_zero_iff_divides hb₅, sub_eq_zero, ← div_eq_mul_inv, eq_div_iff (five_ne_zero hl₅)]
  exact ⟨fun he => by rwa [mul_comm], fun he => by rwa [mul_comm]⟩

private theorem avoids_finite_roots {l r : ℕ} (hl : l.Prime) (hr : r < l)
    (F : Fin r → ZMod l × ZMod l) (hs : ∀ i, (F i).1 ≠ 0) :
    ∃ x : ZMod l, ∀ i, (F i).1 * x + (F i).2 ≠ 0 := by
  classical
  let : Fact l.Prime := ⟨hl⟩
  let : NeZero l := ⟨hl.ne_zero⟩
  let Z := (univ : Finset (Fin r)).image fun i => -(F i).2 / (F i).1
  have hZ : Z.card ≤ r := by
    simpa only [Z, card_univ, Fintype.card_fin] using
      (card_image_le (s := (univ : Finset (Fin r))) (f := fun i => -(F i).2 / (F i).1))
  have hZ' : Z.card < (univ : Finset (ZMod l)).card := by rw [card_univ, ZMod.card]; omega
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hZ'
  refine ⟨x, fun i hz => hx (mem_image.mpr ⟨i, mem_univ i, ?_⟩)⟩
  exact (div_eq_iff (hs i)).mpr (by linear_combination -hz)

/-- The two full ordinary rows with a common left input have at most ten local roots. -/
theorem ordinary_shared_left_local_large {l : ℕ} (hl : l.Prime) (hl₁₁ : 11 ≤ l)
    (n k : ZMod l) : ∃ x : ZMod l, RegularFull n x ∧ RegularFull (n + 5 * k) (x + k) := by
  let : Fact l.Prime := ⟨hl⟩
  have h5 := five_ne_zero (by omega : 5 < l)
  let F : Fin 10 → ZMod l × ZMod l :=
    ![(1, 0), (5, -8), (5, -2), (5, -6),
      (1, k), (5, 5 * k - 8), (5, 5 * k - 2), (5, 5 * k - 6),
      (-5, n + 8), (-5, n + 10)]
  have hs (i : Fin 10) : (F i).1 ≠ 0 := by
    fin_cases i <;> first | exact one_ne_zero | exact h5 | exact neg_ne_zero.mpr h5
  obtain ⟨x, hx⟩ := avoids_finite_roots hl (by omega : 10 < l) F hs
  have hx₀ : RegularRight x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [F] using hx 0
    · simpa [F, sub_eq_add_neg] using hx 1
    · simpa [F, sub_eq_add_neg] using hx 2
    · simpa [F, sub_eq_add_neg] using hx 3
  have hx₁ : RegularRight (x + k) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [F] using hx 4
    · simpa [F, mul_add, sub_eq_add_neg, add_assoc] using hx 5
    · simpa [F, mul_add, sub_eq_add_neg, add_assoc] using hx 6
    · simpa [F, mul_add, sub_eq_add_neg, add_assoc] using hx 7
  have hp : n + 8 - 5 * x ≠ 0 := by
    simpa [F, sub_eq_add_neg, neg_mul, add_comm] using hx 8
  have hp₂ : n + 10 - 5 * x ≠ 0 := by
    simpa [F, sub_eq_add_neg, neg_mul, add_comm] using hx 9
  refine ⟨x, ⟨hx₀, hp, hp₂⟩, ⟨hx₁, ?_, ?_⟩⟩
  · rwa [show n + 5 * k + 8 - 5 * (x + k) = n + 8 - 5 * x by ring]
  · rwa [show n + 5 * k + 10 - 5 * (x + k) = n + 10 - 5 * x by ring]

theorem ordinary_pair_has_local_class_large {l : ℕ} (hl : l.Prime) (hl₁₁ : 11 ≤ l)
    (k : ZMod l) : ∃ x : ZMod l, RegularRight x ∧ RegularRight (x + k) := by
  obtain ⟨x, hx, hx'⟩ := ordinary_shared_left_local_large hl hl₁₁ 0 k
  exact ⟨x, hx.1, hx'.1⟩

theorem ordinary_pair_seven :
    ∀ k : ZMod 7, (∃ x : ZMod 7, RegularRight x ∧ RegularRight (x + k)) ↔
      k ≠ 2 ∧ k ≠ 5 := by
  unfold RegularRight
  decide

theorem ordinary_pair_five :
    ∀ k : ZMod 5, ∃ x : ZMod 5, RegularRight x ∧ RegularRight (x + k) := by
  unfold RegularRight
  decide

private theorem is_regular_seven : ∀ b : ZMod 7, RegularRight b ↔ b = 1 ∨ b = 2 ∨ b = 5 := by
  unfold RegularRight
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem ordinary_shared_left_seven_table :
    ∀ n k : ZMod 7,
      (∃ x : ZMod 7, RegularFull n x ∧ RegularRight (x + k)) ↔
        (k = 0 ∨ k = 3 ∨ k = 4) ∨
        (k = 1 ∧ n ≠ 2 ∧ n ≠ 4) ∨ (k = 6 ∧ n ≠ 0 ∧ n ≠ 2) := by
  unfold RegularFull
  simp_rw [is_regular_seven]
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem ordinary_prime_forms_with_p2_allowed_seven_table :
    ∀ n k : ZMod 7,
      (∃ x : ZMod 7,
        x ≠ 0 ∧ 5 * x - 8 ≠ 0 ∧ 5 * x - 2 ≠ 0 ∧
        x + k ≠ 0 ∧ 5 * (x + k) - 8 ≠ 0 ∧ 5 * (x + k) - 2 ≠ 0 ∧
        n + 8 - 5 * x ≠ 0) ↔ (k ≠ 2 ∨ n ≠ 2) ∧ (k ≠ 5 ∨ n ≠ 5) := by
  decide

/-- The six prime forms, including the two free Chen shifts, have a local class
at every prime on these target progressions. -/
theorem full_local_admissibility {n : ℕ} (hn₆ : n % 6 = 4) (hn₅ : n % 5 = 1 ∨ n % 5 = 4)
    (l : ℕ) (hl : l.Prime) : ∃ x : ZMod l, RegularFull (n : ZMod l) x := by
  by_cases hlarge : 7 ≤ l
  · let : Fact l.Prime := ⟨hl⟩
    have h5 := five_ne_zero (by omega : 5 < l)
    let F : Fin 6 → ZMod l × ZMod l :=
      ![(1, 0), (5, -8), (5, -2), (5, -6), (-5, (n : ZMod l) + 8), (-5, (n : ZMod l) + 10)]
    have hs (i : Fin 6) : (F i).1 ≠ 0 := by
      fin_cases i <;> first | exact one_ne_zero | exact h5 | exact neg_ne_zero.mpr h5
    obtain ⟨x, hx⟩ := avoids_finite_roots hl (by omega : 6 < l) F hs
    refine ⟨x, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simpa [F] using hx 0
    · simpa [F, sub_eq_add_neg] using hx 1
    · simpa [F, sub_eq_add_neg] using hx 2
    · simpa [F, sub_eq_add_neg] using hx 3
    · simpa [F, sub_eq_add_neg, neg_mul, add_comm] using hx 4
    · simpa [F, sub_eq_add_neg, neg_mul, add_comm] using hx 5
  · have hc : l = 2 ∨ l = 3 ∨ l = 5 := by
      interval_cases l <;> norm_num at *
    rcases hc with rfl | rfl | rfl
    · have hn : (n : ZMod 2) = 0 :=
        (ZMod.natCast_eq_natCast_iff' n 0 2).mpr (by omega)
      rw [hn]
      exact ⟨1, by unfold RegularFull RegularRight; decide⟩
    · have hn : (n : ZMod 3) = 1 :=
        (ZMod.natCast_eq_natCast_iff' n 1 3).mpr (by omega)
      rw [hn]
      exact ⟨2, by unfold RegularFull RegularRight; decide⟩
    · rcases hn₅ with hm | hm
      · have hn : (n : ZMod 5) = 1 := (ZMod.natCast_eq_natCast_iff' n 1 5).mpr hm
        rw [hn]
        exact ⟨1, by unfold RegularFull RegularRight; decide⟩
      · have hn : (n : ZMod 5) = 4 := (ZMod.natCast_eq_natCast_iff' n 4 5).mpr hm
        rw [hn]
        exact ⟨1, by unfold RegularFull RegularRight; decide⟩

#print axioms witness_five_iff
#print axioms least_factor_iff_divides
#print axioms exceptional_seven_iff
#print axioms shift_two_only
#print axioms shift_five_only
#print axioms physical_shift_seven
#print axioms shared_left_mixed_slots
#print axioms shared_left_zero_on_target_slots
#print axioms shared_left_forces_second_factor_seven
#print axioms shared_left_zero_on_target_slots_all
#print axioms shared_left_forces_second_factor_seven_all
#print axioms weighted_shift_exact
#print axioms regular_iff_not_least_factor
#print axioms exceptional_residue
#print axioms ordinary_pair_has_local_class_large
#print axioms ordinary_shared_left_local_large
#print axioms ordinary_shared_left_seven_table
#print axioms ordinary_prime_forms_with_p2_allowed_seven_table
#print axioms full_local_admissibility

end Chen39ForcedFiveRightLocal
