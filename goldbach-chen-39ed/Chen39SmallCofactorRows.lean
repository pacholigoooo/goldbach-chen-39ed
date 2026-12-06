import Chen39SymmetricSquareSieve
import QuantRowsToJoint39FourMoment
import Conjectures.Goldbach.BinaryShiftSieveCost

/-! Upper sieve for the small prime cofactor in a composite q+6.
The second tag is one when q+8 is already rough, and is its small
prime factor otherwise. -/

namespace Chen39SmallCofactorRows

open Finset ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open QuantRowsToJoint39FourMoment
open scoped Classical
open private BinaryShiftCost.prime_log_sum_le from Conjectures.Goldbach.BinaryShiftSieveCost
open private QuantRowsToJoint39FourMoment.avoid_raw_roots_iff from QuantRowsToJoint39FourMoment
open private ChenSquareSample.RoughModel.primes_eq from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
noncomputable section

def omitRoots (n d ℓ : ℕ) : Finset (ZMod ℓ) :=
  if ℓ ∣ d then ∅ else rightRoots n ℓ

def tagRow (n w r s : ℕ) : Finset ℕ :=
  (sifted (omitRoots n (r * s)) w 0 n).filter fun q => r ∣ q + 6 ∧ s ∣ q + 8

def retained (n w d : ℕ) : ℝ :=
  ∏ ℓ ∈ w.primesLE.filter (fun ℓ => ¬ℓ ∣ d), (1 - localMass (rightRoots n) ℓ)

theorem mem_tagRow {n w r s q : ℕ} (hq : q ≤ n)
    (hr : r ∣ q + 6) (hs : s ∣ q + 8)
    (hAvoid : ∀ ℓ ∈ w.primesLE, 7 < ℓ → ¬ℓ ∣ r * s →
      ¬ℓ ∣ q ∧ ¬ℓ ∣ q + 2 ∧ ¬ℓ ∣ q + 6 ∧ ¬ℓ ∣ q + 8 ∧ ¬ℓ ∣ n - q ∧ ¬ℓ ∣ n - q + 2) :
    q ∈ tagRow n w r s := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hq⟩, ?_⟩, hr, hs⟩
  intro ℓ hℓ
  rw [ChenSquareSample.RoughModel.primes_eq] at hℓ
  by_cases hdiv : ℓ ∣ r * s
  · simp [omitRoots, hdiv]
  by_cases h7 : 7 < ℓ
  · simpa only [omitRoots, ite_eq_right hdiv, rightRoots, ite_eq_left h7] using
      (QuantRowsToJoint39FourMoment.avoid_raw_roots_iff hq).mpr (hAvoid ℓ hℓ h7 hdiv)
  · simp [omitRoots, hdiv, rightRoots, h7]

private theorem row_congruence {n w r s q z : ℕ} (hcop : r.Coprime s)
    (hq : q ∈ tagRow n w r s) (hz : z ∈ tagRow n w r s) : q ≡ z [MOD r * s] := by
  obtain ⟨_, hqr, hqs⟩ := mem_filter.mp hq
  obtain ⟨_, hzr, hzs⟩ := mem_filter.mp hz
  apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
  exact ⟨Nat.ModEq.add_right_cancel' 6 ((Nat.modEq_zero_iff_dvd.mpr hqr).trans
      (Nat.modEq_zero_iff_dvd.mpr hzr).symm),
    Nat.ModEq.add_right_cancel' 8 ((Nat.modEq_zero_iff_dvd.mpr hqs).trans
      (Nat.modEq_zero_iff_dvd.mpr hzs).symm)⟩

theorem tagged_row_upper {n w r s : ℕ} {V : ℝ} (hV : 0 ≤ V)
    (hr : 0 < r) (hs : 0 < s) (hcop : r.Coprime s) (hprod : retained n w (r * s) ≤ V) :
    ((tagRow n w r s).card : ℝ) ≤
      4 * (n : ℝ) * V / ((r : ℝ) * s) + (4 * V + (w : ℝ) ^ 4128) := by
  let R := omitRoots n (r * s)
  have hlocal (ℓ : ℕ) (hℓ : ℓ.Prime) : (R ℓ).card ≤ 6 ∧ localMass R ℓ ≤ 4 / 5 := by
    by_cases hd : ℓ ∣ r * s
    · norm_num [R, omitRoots, hd, localMass]
    · simpa [R, omitRoots, hd, localMass] using rightRoots_local n ℓ hℓ
  by_cases hrow : (tagRow n w r s).Nonempty
  · obtain ⟨z, hz⟩ := hrow
    have hsub : tagRow n w r s ⊆ (sifted R w 0 n).filter (fun q => q ≡ z [MOD r * s]) :=
      fun _ hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, row_congruence hcop hq hz⟩
    have hbound := ChenSixUpper39.sifted_progression_six R w n z (r * s) hlocal
    have hsame : (∏ p ∈ w.primesLE.filter (fun p => ¬p ∣ r * s), (1 - localMass R p)) =
        retained n w (r * s) := by
      apply prod_congr rfl
      intro p hp
      simp only [R, localMass, omitRoots, ite_eq_right (mem_filter.mp hp).2]
    rw [hsame, Nat.cast_pow, ← pow_mul, show 8 * (256 + 2) * 2 = 4128 by decide] at hbound
    apply (Nat.cast_le.mpr (card_le_card hsub)).trans (hbound.trans ?_)
    have hd : (↑(n / (r * s)) : ℝ) ≤ (n : ℝ) / ((r : ℝ) * s) := by
      apply (le_div_iff₀ (by positivity)).mpr
      exact_mod_cast Nat.div_mul_le_self n (r * s)
    have hmul := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ 4 * ((↑(n / (r * s)) : ℝ) + 1) by positivity)
    have hh := mul_le_mul_of_nonneg_right hd hV
    rw [show 4 * (n : ℝ) * V / ((r : ℝ) * s) = 4 * ((n : ℝ) / ((r : ℝ) * s) * V) by ring]
    linarith only [hmul, hh]
  · rw [not_nonempty_iff_eq_empty.mp hrow, card_empty, Nat.cast_zero]
    positivity

def tags (w : ℕ) : Finset ℕ := insert 1 w.primesLE

def tagWeight (B s : ℕ) : ℝ := if s = 1 then Real.log B else Real.log s

def tagCount (n w r s : ℕ) : ℝ :=
  if r.Coprime s then (tagRow n w r s).card else 0

def tagMajorant (n w Y : ℕ) : ℝ :=
  4 * Real.log ((n + 8 : ℕ) : ℝ) ^ 2 *
    ∑ rs ∈ Y.primesLE ×ˢ tags w,
      (Real.log rs.1 * tagWeight (n + 8) rs.2) * tagCount n w rs.1 rs.2

private theorem tag_nonneg (B s : ℕ) : 0 ≤ tagWeight B s := by
  by_cases h : s = 1 <;> simp [tagWeight, h, Real.log_natCast_nonneg]

private theorem tag_pos {w s : ℕ} (h : s ∈ tags w) : 0 < s := by
  rcases mem_insert.mp h with rfl | hp
  · decide
  · exact (Nat.prime_of_mem_primesLE hp).pos

private theorem log_mono_nat {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : Real.log a ≤ Real.log b :=
  Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab)

private theorem prime_card_le (Y : ℕ) : Y.primesLE.card ≤ Y + 1 :=
  (card_le_card (show Y.primesLE ⊆ range (Y + 1) from
    fun _ hp => mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp)))).trans_eq (card_range _)

private theorem tag_harmonic {w B : ℕ} (hw : 0 < w) (hwB : w ≤ B) :
    (∑ s ∈ tags w, tagWeight B s / s) ≤ 3 * Real.log B := by
  have h1 : 1 ∉ w.primesLE := fun h => Nat.not_prime_one (Nat.prime_of_mem_primesLE h)
  rw [tags, sum_insert h1]
  have h : (∑ s ∈ w.primesLE, tagWeight B s / s) = ∑ s ∈ w.primesLE, Real.log s / s :=
    sum_congr rfl (fun s hs => by rw [tagWeight, ite_eq_right (Nat.prime_of_mem_primesLE hs).ne_one])
  rw [h]
  have hOne : tagWeight B 1 = Real.log B := by simp [tagWeight]
  rw [hOne, Nat.cast_one, div_one]
  linarith only [BinaryShiftCost.prime_log_sum_le hw, log_mono_nat hw hwB]

private theorem product_sum {R S : Finset ℕ} (f g : ℕ → ℝ) :
    (∑ rs ∈ R ×ˢ S, f rs.1 * g rs.2) = (∑ r ∈ R, f r) * ∑ s ∈ S, g s := by
  rw [sum_product, sum_mul_sum]

/-- Finite weighted sum after paying the two labels. The input V only bounds
the actual retained Euler products on the rows that occur in this sum. -/
theorem finite_tag_majorant {n w Y : ℕ} {V : ℝ} (hV : 0 ≤ V) (hY : 0 < Y)
    (hYw : Y ≤ w) (hwB : w ≤ n + 8)
    (hDens : ∀ r ∈ Y.primesLE, ∀ s ∈ tags w, r.Coprime s → retained n w (r * s) ≤ V) :
    tagMajorant n w Y ≤
      96 * n * V * Real.log ((n + 8 : ℕ) : ℝ) ^ 3 * Real.log Y +
      4 * (4 * V + (w : ℝ) ^ 4128) * ((Y : ℝ) + 1) * ((w : ℝ) + 2) *
        Real.log ((n + 8 : ℕ) : ℝ) ^ 4 := by
  let B := n + 8
  let L := Real.log (B : ℝ)
  let M := 4 * (n : ℝ) * V
  let E := 4 * V + (w : ℝ) ^ 4128
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hrow (r s : ℕ) (hr : r ∈ Y.primesLE) (hs : s ∈ tags w) :
      tagCount n w r s ≤ M / ((r : ℝ) * s) + E := by
    by_cases hc : r.Coprime s
    · rw [tagCount, ite_eq_left hc]
      exact tagged_row_upper hV (Nat.prime_of_mem_primesLE hr).pos (tag_pos hs) hc (hDens r hr s hs hc)
    · rw [tagCount, ite_eq_right hc]
      positivity
  have hterm (rs : ℕ × ℕ) (h : rs ∈ Y.primesLE ×ˢ tags w) :
      (Real.log rs.1 * tagWeight B rs.2) * tagCount n w rs.1 rs.2 ≤
      M * ((Real.log rs.1 / rs.1) * (tagWeight B rs.2 / rs.2)) +
        E * (Real.log rs.1 * tagWeight B rs.2) := by
    obtain ⟨hr, hs⟩ := mem_product.mp h
    apply (mul_le_mul_of_nonneg_left (hrow _ _ hr hs)
      (mul_nonneg (Real.log_natCast_nonneg _) (tag_nonneg _ _))).trans_eq
    ring
  have hprime : (∑ r ∈ Y.primesLE, Real.log r) ≤ ((Y : ℝ) + 1) * L := calc
    _ ≤ ∑ _r ∈ Y.primesLE, L := sum_le_sum fun r h =>
      log_mono_nat (Nat.prime_of_mem_primesLE h).pos ((Nat.le_of_mem_primesLE h).trans (hYw.trans hwB))
    _ = (Y.primesLE.card : ℝ) * L := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast prime_card_le Y) hL
  have htcard : (tags w).card ≤ w + 2 := calc
    _ ≤ w.primesLE.card + 1 := card_insert_le ..
    _ ≤ _ := Nat.add_le_add_right (prime_card_le w) 1
  have htags : (∑ s ∈ tags w, tagWeight B s) ≤ ((w : ℝ) + 2) * L := calc
    _ ≤ ∑ _s ∈ tags w, L := sum_le_sum fun s h => by
      rcases mem_insert.mp h with rfl | hs
      · simp [tagWeight, L]
      · rw [tagWeight, ite_eq_right (Nat.prime_of_mem_primesLE hs).ne_one]
        exact log_mono_nat (Nat.prime_of_mem_primesLE hs).pos ((Nat.le_of_mem_primesLE hs).trans hwB)
    _ = ((tags w).card : ℝ) * L := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast htcard) hL
  have hharm := mul_le_mul (BinaryShiftCost.prime_log_sum_le hY) (tag_harmonic (hY.trans_le hYw) hwB)
    (sum_nonneg (fun s _ => div_nonneg (tag_nonneg B s) (Nat.cast_nonneg _)))
    (show 0 ≤ 2 * Real.log Y by positivity)
  have hplain := mul_le_mul hprime htags (sum_nonneg (fun s _ => tag_nonneg B s))
    (show 0 ≤ ((Y : ℝ) + 1) * L by positivity)
  unfold tagMajorant
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (show 0 ≤ 4 * L ^ 2 by positivity)).trans
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,
    product_sum (R := Y.primesLE) (S := tags w) (fun r => Real.log r / r) (fun s => tagWeight B s / s),
    product_sum (R := Y.primesLE) (S := tags w) (fun r => Real.log r) (tagWeight B)]
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hharm hM) (mul_le_mul_of_nonneg_left hplain hE)
  apply (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 4 * L ^ 2 by positivity)).trans_eq
  change 4 * L ^ 2 * (M * ((2 * Real.log Y) * (3 * L)) +
    E * (((Y : ℝ) + 1) * L * (((w : ℝ) + 2) * L))) = 96 * n * V * L ^ 3 * Real.log Y +
    4 * E * ((Y : ℝ) + 1) * ((w : ℝ) + 2) * L ^ 4
  dsimp only [M]
  ring

theorem sum_le_tagMajorant {n w Y : ℕ} (S : Finset ℕ) (F : ℕ → ℝ)
    (hcover : ∀ q ∈ S, F q = 0 ∨ ∃ r ∈ Y.primesLE, ∃ s ∈ tags w, r.Coprime s ∧
      q ∈ tagRow n w r s ∧ F q ≤ 4 * Real.log ((n + 8 : ℕ) : ℝ) ^ 2 *
        Real.log r * tagWeight (n + 8) s) :
    ∑ q ∈ S, F q ≤ tagMajorant n w Y := by
  let L := Real.log ((n + 8 : ℕ) : ℝ)
  let P := Y.primesLE ×ˢ tags w
  let price (rs : ℕ × ℕ) := 4 * L ^ 2 * Real.log rs.1 * tagWeight (n + 8) rs.2
  let pay (rs : ℕ × ℕ) (q : ℕ) := if rs.1.Coprime rs.2 ∧ q ∈ tagRow n w rs.1 rs.2 then price rs else 0
  have hprice (rs : ℕ × ℕ) : 0 ≤ price rs :=
    mul_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) (tag_nonneg _ _)
  have hpay (rs : ℕ × ℕ) (q : ℕ) : 0 ≤ pay rs q := by
    dsimp only [pay]
    split_ifs <;> first | exact hprice rs | exact le_rfl
  have hpoint (q : ℕ) (hq : q ∈ S) : F q ≤ ∑ rs ∈ P, pay rs q := by
    rcases hcover q hq with hz | ⟨r, hr, s, hs, hc, hrow, hF⟩
    · rw [hz]
      exact sum_nonneg (fun rs _ => hpay rs q)
    · have hp : pay (r, s) q = price (r, s) := by simp [pay, hc, hrow]
      exact hF.trans (hp.symm.le.trans (single_le_sum (fun rs _ => hpay rs q)
        (mem_product.mpr ⟨hr, hs⟩)))
  have hfiber (rs : ℕ × ℕ) : ∑ q ∈ S, pay rs q ≤ 4 * L ^ 2 *
      (Real.log rs.1 * tagWeight (n + 8) rs.2 * tagCount n w rs.1 rs.2) := by
    by_cases hc : rs.1.Coprime rs.2
    · have hsum : ∑ q ∈ S, pay rs q =
          ((S.filter (fun q => q ∈ tagRow n w rs.1 rs.2)).card : ℝ) * price rs := by
        calc
          _ = ∑ q ∈ S, if q ∈ tagRow n w rs.1 rs.2 then price rs else 0 := by
            apply sum_congr rfl
            intro q _
            by_cases hq : q ∈ tagRow n w rs.1 rs.2
            · exact (ite_eq_left ⟨hc, hq⟩).trans (ite_eq_left hq).symm
            · exact (ite_eq_right (fun h => hq h.2)).trans (ite_eq_right hq).symm
          _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [hsum, tagCount, ite_eq_left hc]
      apply (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))) (hprice rs)).trans_eq
      dsimp only [price]
      ring
    · simp [pay, hc, tagCount]
  calc
    _ ≤ ∑ q ∈ S, ∑ rs ∈ P, pay rs q := sum_le_sum hpoint
    _ = ∑ rs ∈ P, ∑ q ∈ S, pay rs q := sum_comm
    _ ≤ ∑ rs ∈ P, 4 * L ^ 2 * (Real.log rs.1 * tagWeight (n + 8) rs.2 *
        tagCount n w rs.1 rs.2) := sum_le_sum fun rs _ => hfiber rs
    _ = _ := by rw [← mul_sum]; rfl

#print axioms tagged_row_upper
#print axioms finite_tag_majorant
#print axioms sum_le_tagMajorant

end
end Chen39SmallCofactorRows
