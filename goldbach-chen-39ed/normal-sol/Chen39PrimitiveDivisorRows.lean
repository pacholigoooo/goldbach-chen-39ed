import Chen39MarkedDivisorAudit

/-! A uniform signed bound for nonprimitive divisor rows in a bulk range. -/

namespace Chen39PrimitiveDivisorRows

open ArithmeticFunction Finset Sol39Chen Chen39MarkedDivisorAudit
open scoped Classical

private noncomputable def anchors (n H : ℕ) : Finset ℕ :=
  (marked n).filter (fun q => H ≤ n - q)

private noncomputable def badDivisors (n : ℕ) (band : ℕ → ℕ → Prop) (q : ℕ) : Finset ℕ :=
  (q + 6).divisors.filter fun d => band q d ∧ ¬d.Coprime (n + 6)

noncomputable def nonprimitiveDebit (n H : ℕ) (band : ℕ → ℕ → Prop) (w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ anchors n H, w q * ∑ d ∈ badDivisors n band q, logMobius d

private theorem marked_le {n q : ℕ} (hq : q ∈ marked n) : q ≤ n :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hq).1)

private theorem prime_left {n q : ℕ} (hq : q ∈ marked n) : (n - q).Prime :=
  (mem_filter.mp hq).2.1.1

theorem left_dvd_of_nonprimitive {n q d : ℕ} (hq : q ∈ marked n)
    (hd : d ∣ q + 6) (hBad : ¬d.Coprime (n + 6)) :
    n - q ∣ d ∧ n - q ∣ n + 6 := by
  have hq' := marked_le hq
  have hG : d.gcd (n + 6) ∣ n - q := by
    have h := Nat.dvd_sub (Nat.gcd_dvd_right d (n + 6)) ((Nat.gcd_dvd_left d (n + 6)).trans hd)
    simpa only [show n + 6 - (q + 6) = n - q by omega] using h
  rcases (Nat.dvd_prime (prime_left hq)).mp hG with hOne | hEq
  · exact (hBad hOne).elim
  · rw [← hEq]
    exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩

private theorem card_badDivisors_le {n H q : ℕ} {band : ℕ → ℕ → Prop}
    (hH : 0 < H) (hq : q ∈ anchors n H) : (badDivisors n band q).card ≤ (n + 6) / H := by
  let p := n - q
  obtain ⟨hMarked, hP⟩ := mem_filter.mp hq
  have hq' := marked_le hMarked
  have hDiv (d : ℕ) (hd : d ∈ badDivisors n band q) : p ∣ d ∧ 0 < d ∧ d ≤ n + 6 := by
    obtain ⟨hMem, _, hBad⟩ := mem_filter.mp hd
    have hdvd := (Nat.mem_divisors.mp hMem).1
    have hn : 0 < q + 6 := by omega
    have hdle := Nat.le_of_dvd hn hdvd
    exact ⟨(left_dvd_of_nonprimitive hMarked hdvd hBad).1, Nat.pos_of_dvd_of_pos hdvd hn, by omega⟩
  have hInj : Set.InjOn (fun d : ℕ => d / p) (badDivisors n band q) := by
    intro d hd e he h
    calc
      d = d / p * p := (Nat.div_mul_cancel (hDiv d hd).1).symm
      _ = e / p * p := by rw [show d / p = e / p from h]
      _ = e := Nat.div_mul_cancel (hDiv e he).1
  have hSub : (badDivisors n band q).image (fun d => d / p) ⊆ Ioc 0 ((n + 6) / H) := by
    intro k hk
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hk
    obtain ⟨hdvd, hdpos, hdle⟩ := hDiv d hd
    have hdp : d / p * p = d := Nat.div_mul_cancel hdvd
    have hne : d / p ≠ 0 := fun hz => hdpos.ne' (by simpa only [hz, zero_mul] using hdp.symm)
    refine mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hne, ?_⟩
    apply (Nat.le_div_iff_mul_le hH).2
    exact (Nat.mul_le_mul_left _ hP).trans (hdp.trans_le hdle)
  calc
    _ = ((badDivisors n band q).image (fun d => d / p)).card := (card_image_of_injOn hInj).symm
    _ ≤ (Ioc 0 ((n + 6) / H)).card := card_le_card hSub
    _ = _ := by simp

private theorem abs_logMobius_le {Y d : ℕ} (hd : 0 < d) (hY : d ≤ Y) :
    |logMobius d| ≤ Real.log (Y : ℝ) := by
  have hMu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  rw [logMobius, abs_mul, abs_neg, abs_of_nonneg (Real.log_natCast_nonneg _)]
  exact (mul_le_of_le_one_left (Real.log_natCast_nonneg _) hMu).trans
    (Real.log_le_log (Nat.cast_pos.mpr hd) (Nat.cast_le.mpr hY))

theorem abs_nonprimitiveDebit_le {n H : ℕ} (hH : 0 < H) (hLarge : n + 6 < H * H)
    (band : ℕ → ℕ → Prop) (w : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hw : ∀ q ∈ marked n, |w q| ≤ W) :
    |nonprimitiveDebit n H band w| ≤ W * (((n + 6) / H : ℕ) : ℝ) * Real.log (n + 6 : ℕ) := by
  let B := (anchors n H).filter (fun q => n - q ∣ n + 6)
  have hReduc : nonprimitiveDebit n H band w =
      ∑ q ∈ B, w q * ∑ d ∈ badDivisors n band q, logMobius d := by
    unfold nonprimitiveDebit
    symm
    apply sum_subset (filter_subset _ _)
    intro q hq hNot
    have hEmpty : badDivisors n band q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hMem, _, hBad⟩ := mem_filter.mp hd
      exact hNot (mem_filter.mpr ⟨hq, (left_dvd_of_nonprimitive (mem_filter.mp hq).1
        (Nat.mem_divisors.mp hMem).1 hBad).2⟩)
    rw [hEmpty, sum_empty, mul_zero]
  have hCard : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    by_contra hne
    obtain ⟨hq, hDivQ⟩ := mem_filter.mp hq
    obtain ⟨hr, hDivR⟩ := mem_filter.mp hr
    obtain ⟨hq, hHq⟩ := mem_filter.mp hq
    obtain ⟨hr, hHr⟩ := mem_filter.mp hr
    have hq' := marked_le hq
    have hr' := marked_le hr
    have hcop := (Nat.coprime_primes (prime_left hq) (prime_left hr)).mpr (by omega)
    have hMul := Nat.le_of_dvd (by omega : 0 < n + 6) (hcop.mul_dvd_of_dvd_of_dvd hDivQ hDivR)
    have hLe := Nat.mul_le_mul hHq hHr
    omega
  have hLog := Real.log_natCast_nonneg (n + 6)
  have hBound (q : ℕ) (hq : q ∈ B) : |w q * ∑ d ∈ badDivisors n band q, logMobius d|
      ≤ W * (((n + 6) / H : ℕ) : ℝ) * Real.log (n + 6 : ℕ) := by
    have hAnchor := (mem_filter.mp hq).1
    have hMarked := (mem_filter.mp hAnchor).1
    have hq' := marked_le hMarked
    have hInner : |∑ d ∈ badDivisors n band q, logMobius d| ≤
        (((n + 6) / H : ℕ) : ℝ) * Real.log (n + 6 : ℕ) := by
      calc
        _ ≤ ∑ d ∈ badDivisors n band q, |logMobius d| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ badDivisors n band q, Real.log (n + 6 : ℕ) := by
          apply sum_le_sum
          intro d hd
          have hdvd := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
          have hn : 0 < q + 6 := by omega
          have hdle := Nat.le_of_dvd hn hdvd
          exact abs_logMobius_le (Nat.pos_of_dvd_of_pos hdvd hn) (by omega)
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_badDivisors_le hH hAnchor)) hLog
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (hw q hMarked) hInner (abs_nonneg _) hW
  rw [hReduc]
  calc
    _ ≤ ∑ q ∈ B, |w q * ∑ d ∈ badDivisors n band q, logMobius d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ B, W * (((n + 6) / H : ℕ) : ℝ) * Real.log (n + 6 : ℕ) := sum_le_sum hBound
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_of_le_one_left (by positivity)
      exact Nat.cast_le_one.mpr hCard

#print axioms left_dvd_of_nonprimitive
#print axioms abs_nonprimitiveDebit_le

end Chen39PrimitiveDivisorRows
