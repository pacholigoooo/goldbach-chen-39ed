import Mathlib

namespace Chen39CompanionFibers

/-- In the row carrying a fixed companion factor, only two residues of
the target produce a collision. -/
theorem companion_roots {t n v p w : ℕ} (ht : t.Prime) (hfive : ¬ t ∣ 5)
    (hs : t ∣ v+8) (hn : p+v = n) (hw : p+2 = 5*w) :
    t ∣ (n+8)*(n+10) ↔ t ∣ p ∨ t ∣ w := by
  have h₁ : n+8 = p+(v+8) := by omega
  have h₂ : n+10 = 5*w+(v+8) := by omega
  rw [ht.dvd_mul, h₁, h₂, Nat.dvd_add_left hs, Nat.dvd_add_left hs,
      ht.dvd_mul]
  simp [hfive]

/-- Dilation by a unit does not identify two frequencies at a denominator. -/
theorem unit_frequencies {r : ℕ} (u : (ZMod r)ˣ) (x y : ZMod r) :
    (u : ZMod r)*x = (u : ZMod r)*y ↔ x = y := by
  constructor
  · intro h
    have hh := congrArg (fun k : ZMod r => (↑(u⁻¹) : ZMod r)*k) h
    simpa [← mul_assoc] using hh
  · rintro rfl
    rfl

/-- After an absolute estimate on both indices the choice of labels can
depend on the target, including the sign of the discrepancy. -/
theorem target_label_test {ι τ : Type*} (targets : Finset ι) (labels : Finset τ)
    (weight err : ι → τ → ℝ) (hw : ∀ n ∈ targets, ∀ t ∈ labels, |weight n t| ≤ 1) :
    |∑ n ∈ targets, ∑ t ∈ labels, weight n t * err n t| ≤
      ∑ n ∈ targets, ∑ t ∈ labels, |err n t| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n hn
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro t ht
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_right (hw n hn t ht) (abs_nonneg (err n t))

/-- Summing disjoint companion weights at the physical point does not
multiply the discarded Fourier tail by the number of labels. -/
theorem physical_tail {ι τ : Type*} (points : Finset ι) (labels : Finset τ)
    (weights : τ → ι → ℝ) (tail : ι → ℝ) (b : ℝ)
    (hb : ∀ i ∈ points, ∑ t ∈ labels, |weights t i| ≤ b) :
    (∑ t ∈ labels, ∑ i ∈ points, |weights t i| * |tail i|)
      ≤ b * ∑ i ∈ points, |tail i| := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hb i hi) (abs_nonneg _)

/-- Take positive parts on individual fibers before taking the signed
difference of the two physical stocks. -/
theorem fiber_balance {lower debit upper e f x y : ℝ} (he : 0 ≤ e) (hx : 0 ≤ x)
    (hl : lower-debit ≤ x+e) (hu : y ≤ upper+f) :
    max (lower-debit) 0-upper-e-f ≤ x-y := by
  have hmax : max (lower-debit) 0 ≤ x+e := max_le hl (by linarith)
  linarith

/-- A bound on each row's near neighbors gives a lower bound on the
ordered pairs that remain, with the original nonnegative weights. -/
theorem separated_pair_mass {ι : Type*} (points : Finset ι) (mass far : ι → ℝ)
    {scale total : ℝ} (hscale : 0 ≤ scale)
    (hmass : ∀ i ∈ points, 0 ≤ mass i) (htotal : ∑ i ∈ points, mass i = total)
    (hlower : 0.286 * scale ≤ total)
    (hfar : ∀ i ∈ points, total - 0.221 * scale ≤ far i) :
    0.01859 * scale ^ 2 ≤ ∑ i ∈ points, mass i * far i := by
  have hmin : 0.065 * scale ≤ total - 0.221 * scale := by linarith
  calc
    0.01859 * scale ^ 2 = (0.286 * scale) * (0.065 * scale) := by ring
    _ ≤ total * (0.065 * scale) := mul_le_mul_of_nonneg_right hlower (by positivity)
    _ = ∑ i ∈ points, mass i * (0.065 * scale) := by rw [← htotal, Finset.sum_mul]
    _ ≤ ∑ i ∈ points, mass i * far i := by
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hmin.trans (hfar i hi)) (hmass i hi)

/-- If the true right companion tag divides n+10, the left cofactor in
every row of that fiber has this same divisor. -/
theorem no_prime_at_collision {t w v n : ℕ} (ht : t.Prime) (hfive : ¬ t ∣ 5)
    (hv : t ∣ v+8) (hn : 5*w+(v+8)=n+10) (hc : t ∣ n+10)
    (hsize : t < w) : ¬ w.Prime := by
  rw [← hn, Nat.dvd_add_left hv] at hc
  have hd : t ∣ w := (ht.dvd_mul.mp hc).resolve_left hfive
  intro hp
  exact hsize.ne ((Nat.prime_dvd_prime_iff_eq ht hp).mp hd)

#print axioms companion_roots
#print axioms unit_frequencies
#print axioms no_prime_at_collision
#print axioms target_label_test
#print axioms physical_tail
#print axioms fiber_balance
#print axioms separated_pair_mass

end Chen39CompanionFibers
