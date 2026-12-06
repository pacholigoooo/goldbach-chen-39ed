import Mathlib

namespace Chen39RoughWitnessCount

open Finset

/-- The strict inequality uses integer arithmetic at the square-root cutoff. -/
def primeTest (K m : ℕ) : Prop :=
  2 ≤ m ∧ m < K^2 * m.minFac^2

/-- If the cube-root test fails, test the cofactor of the least prime. -/
def twoTest (K m : ℕ) : Prop :=
  2 ≤ m ∧ (m < K^3 * m.minFac^3 ∨ primeTest K (m / m.minFac))

def chen (m : ℕ) : Prop :=
  m.Prime ∧ (m+2).primeFactorsList.length ≤ 2

def chenTest (K m : ℕ) : Prop :=
  primeTest K m ∧ twoTest K (m+2)

noncomputable def representations (n : ℕ) : Finset ℕ := by
  classical exact (range (n+1)).filter (fun p => chen p ∧ chen (n-p) ∧ chen (n-p+6))

noncomputable def testRepresentations (K n : ℕ) : Finset ℕ := by
  classical exact (range (n+1)).filter (fun p =>
    chenTest K p ∧ chenTest K (n-p) ∧ chenTest K (n-p+6))

theorem prime_passes {K m : ℕ} (hK : 1 ≤ K) (hm : m.Prime) : primeTest K m := by
  refine ⟨hm.two_le, ?_⟩
  rw [hm.minFac_eq]
  have hsq : m < m^2 := by nlinarith [hm.two_le]
  have hpos : 1 ≤ K^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  exact hsq.trans_le (by simpa only [one_mul] using Nat.mul_le_mul_right (m^2) hpos)

private theorem least_cons {m : ℕ} (hm : 2 ≤ m) :
    m.primeFactorsList = m.minFac :: (m / m.minFac).primeFactorsList := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [Nat.add_comm 2 t] using Nat.primeFactorsList_add_two t

private theorem prime_of_length_le_one {m : ℕ} (hm : 2 ≤ m)
    (hlen : m.primeFactorsList.length ≤ 1) : m.Prime := by
  have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  cases he : m.primeFactorsList with
  | nil => simp [he] at hprod; omega
  | cons a s =>
    have htail : s = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [he, List.length_cons] at hlen
      omega
    have ha := Nat.prime_of_mem_primeFactorsList (show a ∈ m.primeFactorsList by simp [he])
    have hm' : a = m := by simpa [he,htail] using hprod
    exact hm' ▸ ha

theorem two_factors_pass {K m : ℕ} (hK : 1 ≤ K) (hm : 2 ≤ m)
    (hlen : m.primeFactorsList.length ≤ 2) : twoTest K m := by
  refine ⟨hm, ?_⟩
  by_cases hp : m.Prime
  · left
    rw [hp.minFac_eq]
    have hc : m < m^3 := by nlinarith [hm, Nat.mul_self_le_mul_self hm]
    have hpos : 1 ≤ K^3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    exact hc.trans_le (by simpa only [one_mul] using Nat.mul_le_mul_right (m^3) hpos)
  · right
    have hdiv := Nat.div_mul_cancel (Nat.minFac_dvd m)
    have hquot : 2 ≤ m / m.minFac := by
      rcases Nat.lt_or_ge (m / m.minFac) 2 with h | h
      · interval_cases hv : m / m.minFac
        · simp at hdiv; omega
        · rw [one_mul] at hdiv
          exact (hp (hdiv ▸ Nat.minFac_prime (by omega : m ≠ 1))).elim
      · exact h
    rw [least_cons hm, List.length_cons] at hlen
    exact prime_passes hK (prime_of_length_le_one hquot (by omega))

theorem chen_passes {K m : ℕ} (hK : 1 ≤ K) (hm : chen m) : chenTest K m :=
  ⟨prime_passes hK hm.1, two_factors_pass hK (by omega) hm.2⟩

theorem representations_subset (n K : ℕ) (hK : 1 ≤ K) :
    representations n ⊆ testRepresentations K n := by
  classical
  intro p hp
  obtain ⟨hr,hp,hq,ht⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hr, chen_passes hK hp, chen_passes hK hq, chen_passes hK ht⟩

theorem count_difference (n K : ℕ) (hK : 1 ≤ K) :
    ((testRepresentations K n) \ (representations n)).card + (representations n).card =
      (testRepresentations K n).card := by
  classical
  exact Finset.card_sdiff_add_card_eq_card (representations_subset n K hK)

private theorem lower_power_product (a : ℕ) (s : List ℕ) (hs : ∀ p ∈ s, a ≤ p) :
    a^s.length ≤ s.prod := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [List.length_cons, List.prod_cons, pow_succ, Nat.mul_comm _ a]
    exact Nat.mul_le_mul (hs _ (by simp)) (ih (fun q hq => hs q (by simp [hq])))

theorem least_factor_power {m j : ℕ} (hm : 2 ≤ m) (hj : j ≤ m.primeFactorsList.length) :
    m.minFac^j ≤ m := by
  have h₁ := (Nat.minFac_prime (by omega : m ≠ 1)).one_lt
  calc
    _ ≤ m.minFac^m.primeFactorsList.length := Nat.pow_le_pow_right (by omega) hj
    _ ≤ m.primeFactorsList.prod := lower_power_product _ _ fun p hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        ((Nat.mem_primeFactorsList (by omega : m ≠ 0)).mp hp).2
    _ = m := Nat.prod_primeFactorsList (by omega)

private theorem cutoff_excludes_power {m K s j : ℕ} (hcut : m < K^j*s^j)
    (hscale : K^(j*(j+1)) ≤ m) (hpower : s^(j+1) ≤ m) : False := by
  by_cases h : s ≤ K^j
  · have hmax : K^j * s^j ≤ K^(j*(j+1)) := by
      calc
        _ ≤ K^j * (K^j)^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)
        _ = K^(j*(j+1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    omega
  · have hmax : K^j * s^j ≤ s^(j+1) := by
      calc
        _ ≤ s * s^j := Nat.mul_le_mul_right _ (by omega)
        _ = s^(j+1) := by rw [pow_succ, Nat.mul_comm]
    omega

theorem prime_test_length {m K : ℕ} (hm : primeTest K m) (hscale : K^6 ≤ m) :
    m.primeFactorsList.length ≤ 2 := by
  by_contra! h
  exact cutoff_excludes_power (j := 2) hm.2 hscale (least_factor_power hm.1 h)

theorem cube_test_length {m K : ℕ} (hm : 2 ≤ m) (h : m < K^3*m.minFac^3)
    (hscale : K^12 ≤ m) : m.primeFactorsList.length ≤ 3 := by
  by_contra! hlen
  exact cutoff_excludes_power (j := 3) h hscale (least_factor_power hm hlen)

theorem false_prime_length {m K : ℕ} (hm : primeTest K m) (hscale : K^6 ≤ m)
    (hn : ¬m.Prime) : m.primeFactorsList.length = 2 := by
  have hu := prime_test_length hm hscale
  have hl : ¬m.primeFactorsList.length ≤ 1 := fun h => hn (prime_of_length_le_one hm.1 h)
  omega

theorem false_two_length {m K : ℕ} (hm : twoTest K m) (hscale : K^12 ≤ m)
    (hlen : 2 < m.primeFactorsList.length) : m.primeFactorsList.length = 3 := by
  rcases hm with ⟨hm, high | low⟩
  · have hu := cube_test_length hm high hscale
    omega
  · have hform := least_cons hm
    rw [hform,List.length_cons] at hlen ⊢
    have hdvd := Nat.div_mul_cancel (Nat.minFac_dvd m)
    have hqpos := low.1
    have hl : m.minFac ≤ m / m.minFac := Nat.minFac_le_of_dvd hqpos
      ⟨m.minFac,hdvd.symm⟩
    have hsq : m ≤ (m / m.minFac)^2 := by
      calc
        _ = (m / m.minFac)*m.minFac := hdvd.symm
        _ ≤ (m / m.minFac)*(m / m.minFac) := Nat.mul_le_mul_left _ hl
        _ = _ := (sq _).symm
    have hqscale : K^6 ≤ m / m.minFac := by
      by_contra! h
      have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
      have he : (K^6)^2 = K^12 := by ring
      omega
    have hu := prime_test_length low hqscale
    omega

theorem prime_test_one (m : ℕ) : primeTest 1 m ↔ m.Prime := by
  constructor
  · rintro ⟨hm, hcut⟩
    by_contra hn
    have hh := Nat.minFac_sq_le_self (by omega : 0 < m) hn
    simp only [one_pow, one_mul] at hcut
    omega
  · exact prime_passes le_rfl

theorem two_test_one {m : ℕ} (hm : 2 ≤ m) :
    twoTest 1 m ↔ m.primeFactorsList.length ≤ 2 := by
  constructor
  · rintro ⟨_, h | h⟩
    · by_contra! hlen
      have hh := least_factor_power hm (show 3 ≤ m.primeFactorsList.length from hlen)
      simp only [one_pow, one_mul] at h
      omega
    · rw [least_cons hm, List.length_cons,
        Nat.primeFactorsList_prime ((prime_test_one _).mp h)]
      simp
  · exact two_factors_pass le_rfl hm

/-- At K=1 the integer convolution counts every frozen witness exactly. -/
theorem tests_at_one (n : ℕ) : testRepresentations 1 n = representations n := by
  classical
  have h (m : ℕ) : chenTest 1 m ↔ chen m :=
    and_congr (prime_test_one m) (two_test_one (by omega))
  ext p
  simp only [testRepresentations, representations, Finset.mem_filter, h]

/-- On a truly unsuccessful target the entire approximate count is excess. -/
theorem unsuccessful_bound (X K err : ℕ)
    (hE : ∀ n ∈ Icc (X+X/2+1) (2*X), n%6 = 4 →
      ((testRepresentations K n) \ (representations n)).card ≤ err) :
    ((Icc (X+X/2+1) (2*X)).filter (fun n => n%6 = 4 ∧ representations n = ∅)).card ≤
      ((Icc (X+X/2+1) (2*X)).filter (fun n =>
        n%6 = 4 ∧ (testRepresentations K n).card ≤ err)).card := by
  classical
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hwin, hmod, hempty⟩ := Finset.mem_filter.mp hn
  have herror := hE n hwin hmod
  exact Finset.mem_filter.mpr ⟨hwin,hmod,by simpa only [hempty, Finset.sdiff_empty] using herror⟩

/-- Companions with a small least factor keep a positive rational weight. -/
def leastWeight (z m : ℕ) : ℚ :=
  if m.minFac ≤ z then (m.minFac : ℚ)⁻¹ else 1

def witnessWeight (z n p : ℕ) : ℚ :=
  leastWeight z (p+2) * leastWeight z (n-p+2) * leastWeight z (n-p+8)

theorem leastWeight_pos (z m : ℕ) : 0 < leastWeight z m := by
  unfold leastWeight
  split
  · apply inv_pos.mpr
    exact_mod_cast Nat.minFac_pos m
  · norm_num

theorem leastWeight_le_one (z m : ℕ) : leastWeight z m ≤ 1 := by
  unfold leastWeight
  split
  · apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ m.minFac from Nat.minFac_pos m)
  · rfl

theorem witnessWeight_pos (z n p : ℕ) : 0 < witnessWeight z n p :=
  mul_pos (mul_pos (leastWeight_pos _ _) (leastWeight_pos _ _)) (leastWeight_pos _ _)

theorem weighted_difference (z n K : ℕ) (hK : 1 ≤ K) :
    (∑ p ∈ testRepresentations K n \ representations n, witnessWeight z n p) +
      (∑ p ∈ representations n, witnessWeight z n p) =
      ∑ p ∈ testRepresentations K n, witnessWeight z n p := by
  classical
  exact Finset.sum_sdiff (representations_subset n K hK)

theorem weighted_threshold {z n K : ℕ} {e : ℚ}
    (he : (∑ p ∈ testRepresentations K n \ representations n, witnessWeight z n p) ≤ e)
    (hu : e < ∑ p ∈ testRepresentations K n, witnessWeight z n p) :
    (representations n).Nonempty := by
  classical
  by_contra h
  have hempty := Finset.not_nonempty_iff_eq_empty.mp h
  rw [hempty, Finset.sdiff_empty] at he
  exact (not_lt_of_ge he) hu

/-- One of two actual right endpoints serves each of the five target rows. -/
def shortRight (b : ℕ) : ℕ := if b = 10 ∨ b = 22 then 23 else 17

theorem five_rows {b : ℕ} (hb : b < 30) (ht : b%6 = 4) :
    ((b+30-shortRight b)%30 ∈ ({11,17,29} : Finset ℕ)) ∧
      chen (shortRight b) ∧ chen (shortRight b+6) := by
  have h17 : chen 17 := by
    refine ⟨by decide, ?_⟩
    change (19 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 19)]
    decide
  have h23 : chen 23 := by
    refine ⟨by decide, ?_⟩
    change ((5 : ℕ)^2).primeFactorsList.length ≤ 2
    rw [(by decide : Nat.Prime 5).primeFactorsList_pow, List.length_replicate]
  have h29 : chen 29 := by
    refine ⟨by decide, ?_⟩
    change (31 : ℕ).primeFactorsList.length ≤ 2
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 31)]
    decide
  have h : b=4 ∨ b=10 ∨ b=16 ∨ b=22 ∨ b=28 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, ?_, ?_⟩ <;>
    first | exact h17 | exact h23 | exact h29

/-- Translating a full Chen-prime block by q keeps it inside the original window. -/
theorem shifted_window {X q p : ℕ} (hq : 5 ≤ q)
    (hp : p ∈ Icc ((X-(q+1)/2)+(X-(q+1)/2)/2+1) (2*(X-(q+1)/2))) :
    p+q ∈ Icc (X+X/2+1) (2*X) := by
  rw [Finset.mem_Icc] at hp ⊢
  omega

end Chen39RoughWitnessCount
