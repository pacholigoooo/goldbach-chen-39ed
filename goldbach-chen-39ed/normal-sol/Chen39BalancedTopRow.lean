import Chen39FourRootUpper
import Chen39MarkedDivisorAudit
import ChenSixDensityUpper39
import ChenSixUpper39

/-! One-sided control of the \(m=1\) debit for a near-balanced, genuinely marked
semiprime at \(q+6\), on the fixed-five branch \(q+8=5b\). -/

namespace Chen39BalancedTopRow

open Finset ArithmeticFunction Chen39MarkedDivisorAudit
open ChenSquareSample.RoughModel QuantRowsToJoint39FourMoment
open Chen39FourRootUpper ChenSixDensityUpper39
open scoped Classical

open private Chen39FourRootUpper.chosen_dvd Chen39FourRootUpper.chosen_mem Chen39FourRootUpper.small_choice_data
  from Chen39FourRootUpper

structure IsBalancedRow (n w r u v q : ℕ) : Prop where
  marked : q ∈ Chen39MarkedDivisorAudit.marked n
  right_large : w < q
  left_large : w < n - q
  right_shift_large : w ^ 2 < q + 2
  left_shift_large : w ^ 2 < n - q + 2
  right_tag : chosenFactor w (q + 2) = u
  left_tag : chosenFactor w (n - q + 2) = v
  five_cofactor : ∃ b : ℕ, b.Prime ∧ w < b ∧ q + 8 = 5 * b
  semiprime : ∃ s : ℕ, s.Prime ∧ r < s ∧ q + 6 = r * s

private theorem large_prime_not_dvd {p t : ℕ} (hp : p.Prime) (ht : t.Prime)
    (hlt : p < t) : ¬p ∣ t :=
  fun hd => hlt.ne ((Nat.prime_dvd_prime_iff_eq hp ht).mp hd)

private theorem row_sifted {n w r u v q : ℕ} (hw : 1 ≤ w) (hr : r.Prime)
    (hwr : w < r) (hq : IsBalancedRow n w r u v q) :
    q ∈ sifted (rootsExcept n u v) w 0 n := by
  obtain ⟨hRange, hLeft, hRight, _⟩ := mem_filter.mp hq.marked
  have hqn : q ≤ n := Nat.le_of_lt_succ (mem_range.mp hRange)
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hqn⟩, ?_⟩
  intro p hp
  have hPrimeMem : (2 ≤ p ∧ p ≤ w) ∧ p.Prime := by simpa [FareyBrun.primes] using hp
  have hp' : p ≤ w ∧ p.Prime := ⟨hPrimeMem.1.2, hPrimeMem.2⟩
  by_cases hTag : p = u ∨ p = v
  · simp [rootsExcept, hTag]
  by_cases h₇ : p ≤ 7
  · simp [rootsExcept, roots, hTag, h₇]
  intro hRoot
  have hCastZero (t : ℕ) (ht : (t : ZMod p) = 0) : p ∣ t := by
    exact Nat.modEq_zero_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff t 0 p).mp (by simpa using ht))
  have hShift {s : ℕ} (h : (q : ZMod p) = -(s : ZMod p)) : p ∣ q + s := by
    apply hCastZero
    rw [Nat.cast_add, h, neg_add_cancel]
  have hP : ((n - q : ℕ) : ZMod p) = (n : ZMod p) - (q : ZMod p) := Nat.cast_sub hqn
  have hRoots : (q : ZMod p) ∈ ({0, -2, -6, -8, (n : ZMod p), (n : ZMod p) + 2} :
      Finset (ZMod p)) := by
    simpa [rootsExcept, roots, hTag, h₇, ChenSixRoughWindow.rawRoots] using hRoot
  rcases (by simpa only [mem_insert, mem_singleton] using hRoots :
    (q : ZMod p) = 0 ∨ (q : ZMod p) = -2 ∨ (q : ZMod p) = -6 ∨
      (q : ZMod p) = -8 ∨ (q : ZMod p) = n ∨ (q : ZMod p) = (n : ZMod p) + 2)
    with h | h | h | h | h | h
  · exact large_prime_not_dvd hp'.2 hRight.1 (hp'.1.trans_lt hq.right_large) (hCastZero q h)
  · have hd : p ∣ q + 2 := hShift (by simpa using h)
    have hpTag := small_prime_eq_chosen hw hq.right_shift_large hRight.2 hp'.2 hp'.1 hd
    exact hTag (Or.inl (hpTag.trans hq.right_tag))
  · have hd : p ∣ q + 6 := hShift (by simpa using h)
    obtain ⟨s, hs, hrs, he⟩ := hq.semiprime
    rw [he] at hd
    rcases hp'.2.dvd_mul.mp hd with h | h
    · exact large_prime_not_dvd hp'.2 hr (hp'.1.trans_lt hwr) h
    · exact large_prime_not_dvd hp'.2 hs ((hp'.1.trans_lt hwr).trans hrs) h
  · have hd : p ∣ q + 8 := hShift (by simpa using h)
    obtain ⟨b, hb, hbw, he⟩ := hq.five_cofactor
    rw [he] at hd
    rcases hp'.2.dvd_mul.mp hd with h | h
    · have hp5 := (Nat.prime_dvd_prime_iff_eq hp'.2 (by decide : Nat.Prime 5)).mp h
      omega
    · exact large_prime_not_dvd hp'.2 hb (hp'.1.trans_lt hbw) h
  · have hd : p ∣ n - q := hCastZero _ (by rw [hP, h, sub_self])
    exact large_prime_not_dvd hp'.2 hLeft.1 (hp'.1.trans_lt hq.left_large) hd
  · have hd : p ∣ n - q + 2 := hCastZero _ (by rw [Nat.cast_add, hP, h]; push_cast; ring)
    have hpTag := small_prime_eq_chosen hw hq.left_shift_large hLeft.2 hp'.2 hp'.1 hd
    exact hTag (Or.inr (hpTag.trans hq.left_tag))

private theorem row_congruence {n w r u v q q₀ : ℕ} (hr : r.Prime) (hwr : w < r)
    (hu₀ : 0 < u) (hv₀ : 0 < v) (hu : u ≤ w) (hv : v ≤ w) (hq : IsBalancedRow n w r u v q)
    (hq₀ : IsBalancedRow n w r u v q₀) : q ≡ q₀ [MOD r * u.lcm v] := by
  have h1 {x : ℕ} (hx : IsBalancedRow n w r u v x) : u ∣ x + 2 ∧ v ∣ n - x + 2 ∧ r ∣ x + 6 := by
    obtain ⟨s, _, _, he⟩ := hx.semiprime
    exact ⟨by rw [← hx.right_tag]; exact Chen39FourRootUpper.chosen_dvd w (x + 2),
      by rw [← hx.left_tag]; exact Chen39FourRootUpper.chosen_dvd w (n - x + 2),
      by rw [he]; exact dvd_mul_right r s⟩
  have hqN := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq.marked).1)
  have hq₀N := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq₀.marked).1)
  have hcong (d x y : ℕ) (hx : d ∣ x) (hy : d ∣ y) : x ≡ y [MOD d] :=
    (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm
  have hU := Nat.ModEq.add_right_cancel' 2 (hcong u _ _ (h1 hq).1 (h1 hq₀).1)
  have hR := Nat.ModEq.add_right_cancel' 6 (hcong r _ _ (h1 hq).2.2 (h1 hq₀).2.2)
  have hSum := (hcong v _ _ (h1 hq).2.1 (h1 hq₀).2.1).add_right q
  rw [show n - q + 2 + q = n - q₀ + 2 + q₀ by omega] at hSum
  have hV := (Nat.ModEq.add_left_cancel' (n - q₀ + 2) hSum).symm
  have hC : r.Coprime (u.lcm v) := hr.coprime_iff_not_dvd.mpr (fun h => by
    rcases hr.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul u v)) with h | h
    · exact hwr.not_ge ((Nat.le_of_dvd hu₀ h).trans hu)
    · exact hwr.not_ge ((Nat.le_of_dvd hv₀ h).trans hv))
  exact (Nat.modEq_and_modEq_iff_modEq_mul hC).mp
    ⟨hR, (Nat.modEq_and_modEq_iff_modEq_lcm).mp ⟨hU, hV⟩⟩

noncomputable def rowBudget (n w r u v : ℕ) : ℝ :=
  64 * ((n : ℝ) / ((r * u.lcm v : ℕ) : ℝ) + 1) * density (rightRoots n) w +
    (w : ℝ) ^ 4128

/-- One row of actual marked semiprimes. Its two small cofactor tags may
coincide and may be 1. No roughness on the two Chen shifts is assumed. -/
theorem row_card_upper {n w r u v : ℕ} (hw : 1 ≤ w) (hr : r.Prime) (hwr : w < r)
    (hu : u ∈ smallChoices w) (hv : v ∈ smallChoices w)
    (S : Finset ℕ) (hS : ∀ q ∈ S, IsBalancedRow n w r u v q) :
    (S.card : ℝ) ≤ rowBudget n w r u v := by
  unfold rowBudget
  obtain ⟨hu₀, huw, huP⟩ := Chen39FourRootUpper.small_choice_data hw hu
  obtain ⟨hv₀, hvw, hvP⟩ := Chen39FourRootUpper.small_choice_data hw hv
  let R := rootsExcept n u v
  let d := r * u.lcm v
  have hV : 0 ≤ density (rightRoots n) w := prod_nonneg fun p hp => by
    linarith only [(rightRoots_local n p (Nat.prime_of_mem_primesLE hp)).2]
  have hRetain :
      (∏ p ∈ w.primesLE.filter (fun p => ¬p ∣ d), (1 - localMass R p)) = density R w := by
    rw [density, prod_filter]
    apply prod_congr rfl
    intro p hp
    obtain ⟨hpw, hpP⟩ := Nat.mem_primesLE.mp hp
    by_cases hpD : p ∣ d
    · have hpUV : p ∣ u * v := by
        rcases hpP.dvd_mul.mp hpD with h | h
        · exact (large_prime_not_dvd hpP hr (hpw.trans_lt hwr) h).elim
        · exact h.trans (Nat.lcm_dvd_mul u v)
      have hTag : p = u ∨ p = v := by
        rcases hpP.dvd_mul.mp hpUV with h | h
        · refine Or.inl (huP.elim (fun he => (hpP.ne_one (Nat.dvd_one.mp (he ▸ h))).elim)
            (fun ht => (Nat.prime_dvd_prime_iff_eq hpP ht).mp h))
        · refine Or.inr (hvP.elim (fun he => (hpP.ne_one (Nat.dvd_one.mp (he ▸ h))).elim)
            (fun ht => (Nat.prime_dvd_prime_iff_eq hpP ht).mp h))
      have hEmpty : R p = ∅ := by simp [R, rootsExcept, hTag]
      simp [hpD, localMass, hEmpty]
    · simp [hpD]
  obtain rfl | ⟨q₀, hq₀⟩ := S.eq_empty_or_nonempty
  · simp only [card_empty, Nat.cast_zero]
    positivity
  have hSub : S ⊆ (sifted R w 0 n).filter (fun q => q ≡ q₀ [MOD d]) := by
    intro q hq
    exact mem_filter.mpr ⟨row_sifted hw hr hwr (hS q hq),
      row_congruence hr hwr hu₀ hv₀ huw hvw (hS q hq) (hS q₀ hq₀)⟩
  have hSieve := ChenSixUpper39.sifted_progression_six R w n q₀ d
    (fun p _ => roots_except_local n u v p)
  rw [hRetain] at hSieve
  have hDensity : density R w ≤ 16 * density (rightRoots n) w := by
    rw [← roots_eq_rightRoots]
    exact density_roots_except_le n u v w
  have hD_nonneg : 0 ≤ density R w := prod_nonneg fun p _ => by
    linarith only [(roots_except_local n u v p).2]
  calc
    _ ≤ (((sifted R w 0 n).filter (fun q => q ≡ q₀ [MOD d])).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hSub)
    _ ≤ _ := hSieve
    _ ≤ _ := by
      simp only [Nat.cast_pow, ← pow_mul, show 8 * (256 + 2) * 2 = 4128 by decide]
      have hN : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
      calc
        _ ≤ 4 * ((n : ℝ) / d + 1) * (16 * density (rightRoots n) w) + (w : ℝ) ^ 4128 := by
          gcongr
        _ = _ := by dsimp only [d]; ring

theorem top_signed_term_eq {n w r u v q : ℕ}
    (hr : r.Prime) (hq : IsBalancedRow n w r u v q) :
    logMobius (q + 6) = -Real.log (q + 6 : ℕ) := by
  obtain ⟨s, hs, hrs, he⟩ := hq.semiprime
  have hCoprime := (Nat.coprime_primes hr hs).mpr hrs.ne
  have hMu : ArithmeticFunction.moebius (q + 6) = 1 := by
    rw [he, isMultiplicative_moebius.map_mul_of_coprime hCoprime, moebius_apply_prime hr,
      moebius_apply_prime hs]
    norm_num
  simp [logMobius, hMu]

noncomputable def nearBalanced (n w L : ℕ) : Finset ℕ :=
  (marked n).filter fun q => w < q ∧ w < n - q ∧
    w ^ 2 < q + 2 ∧ w ^ 2 < n - q + 2 ∧
    (∃ b : ℕ, b.Prime ∧ w < b ∧ q + 8 = 5 * b) ∧
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ L ≤ r ∧ r < s ∧ q + 6 = r * s

def largePrimes (n L : ℕ) : Finset ℕ :=
  (Icc L (n + 6).sqrt).filter Nat.Prime

noncomputable def signedBudget (n w L : ℕ) : ℝ :=
  ∑ r ∈ largePrimes n L, ∑ u ∈ smallChoices w, ∑ v ∈ smallChoices w,
    rowBudget n w r u v

set_option maxRecDepth 4096 in
theorem signed_top_debit_le {n w L : ℕ} (hw : 1 ≤ w) (hL : w < L)
    (W : ℕ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ q ∈ nearBalanced n w L, W q ≤ M) :
    -(∑ q ∈ nearBalanced n w L, W q * logMobius (q + 6)) ≤
      M * Real.log (n + 6 : ℕ) * signedBudget n w L := by
  let T := largePrimes n L ×ˢ (smallChoices w ×ˢ smallChoices w)
  let S := nearBalanced n w L
  let row := fun z : ℕ × ℕ × ℕ => S.filter fun q => IsBalancedRow n w z.1 z.2.1 z.2.2 q
  have hCover (q : ℕ) (hq : q ∈ S) : ∃ z ∈ T, q ∈ row z := by
    obtain ⟨hMark, hQ, hP, hQ₂, hP₂, hFive, r, s, hr, hs, hLr, hrs, he⟩ := mem_filter.mp hq
    let u := chosenFactor w (q + 2)
    let v := chosenFactor w (n - q + 2)
    have hqN := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hMark).1)
    have hrTop : r ≤ (n + 6).sqrt := Nat.le_sqrt.mpr
      ((Nat.mul_le_mul_left r hrs.le).trans (by rw [← he]; omega))
    have hQ₁ : 1 < q + 2 := (Nat.one_le_pow 2 w hw).trans_lt hQ₂
    have hP₁ : 1 < n - q + 2 := (Nat.one_le_pow 2 w hw).trans_lt hP₂
    have hu : u ∈ smallChoices w := Chen39FourRootUpper.chosen_mem hQ₁
    have hv : v ∈ smallChoices w := Chen39FourRootUpper.chosen_mem hP₁
    exact ⟨(r, u, v), mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hLr, hrTop⟩, hr⟩,
      mem_product.mpr ⟨hu, hv⟩⟩, mem_filter.mpr ⟨hq,
      ⟨hMark, hQ, hP, hQ₂, hP₂, rfl, rfl, hFive, s, hs, hrs, he⟩⟩⟩
  have hrMem (z : ℕ × ℕ × ℕ) (hz : z ∈ T) :
      z.1.Prime ∧ w < z.1 ∧ z.2.1 ∈ smallChoices w ∧ z.2.2 ∈ smallChoices w := by
    obtain ⟨hR, huv⟩ := mem_product.mp hz
    obtain ⟨hRI, hRP⟩ := mem_filter.mp hR
    exact ⟨hRP, hL.trans_le (mem_Icc.mp hRI).1, (mem_product.mp huv).1, (mem_product.mp huv).2⟩
  have hCov : S ⊆ T.biUnion row := fun q hq => mem_biUnion.mpr (hCover q hq)
  have hC : (S.card : ℝ) ≤ signedBudget n w L := by
    calc
      _ ≤ ∑ z ∈ T, ((row z).card : ℝ) := by
        exact_mod_cast (card_le_card hCov).trans card_biUnion_le
      _ ≤ ∑ z ∈ T, rowBudget n w z.1 z.2.1 z.2.2 := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hr, hwr, hu, hv⟩ := hrMem z hz
        exact row_card_upper hw hr hwr hu hv (row z) (fun _ hq => (mem_filter.mp hq).2)
      _ = _ := by simp only [T, sum_product, signedBudget]
  change -(∑ q ∈ S, W q * logMobius (q + 6)) ≤ _
  rw [← sum_neg_distrib]
  calc
    _ ≤ ∑ _ ∈ S, M * Real.log (n + 6 : ℕ) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨z, hz, hrow⟩ := hCover q hq
      rw [top_signed_term_eq (hrMem z hz).1 (mem_filter.mp hrow).2, mul_neg, neg_neg]
      have hqN := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1)
      have hLog : Real.log (q + 6 : ℕ) ≤ Real.log (n + 6 : ℕ) :=
        Real.log_le_log (by positivity) (Nat.cast_le.mpr (by omega))
      exact (mul_le_mul_of_nonneg_right (hW q hq) (Real.log_natCast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hLog hM)
    _ = M * Real.log (n + 6 : ℕ) * (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)

#print axioms row_card_upper
#print axioms top_signed_term_eq
#print axioms signed_top_debit_le

end Chen39BalancedTopRow
