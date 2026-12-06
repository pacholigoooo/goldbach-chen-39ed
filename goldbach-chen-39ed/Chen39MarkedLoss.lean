import Chen39AxisPrimeMass

namespace Chen39MarkedLoss

open Finset
open scoped BigOperators

/-- Signed inclusion-exclusion on the first d layers of n distinct marks. -/
def shortSum (d n : ℕ) : ℤ :=
  ∑ j ∈ range (d + 1), (-1 : ℤ)^j * (n.choose j : ℤ)

theorem prefix_step (d n : ℕ) :
    shortSum (d+1) n = shortSum d n + (-1 : ℤ)^(d+1) * (n.choose (d+1) : ℤ) := by
  simp only [shortSum, sum_range_succ (n := d+1)]

theorem prefix_empty (d : ℕ) : shortSum d 0 = 1 := by
  induction d with
  | zero => simp [shortSum]
  | succ d ih => simp [prefix_step, ih]

theorem prefix_nonempty (d n : ℕ) :
    shortSum d (n+1) = (-1 : ℤ)^d * (n.choose d : ℤ) := by
  induction d with
  | zero => simp [shortSum]
  | succ d ih =>
    rw [prefix_step, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

theorem prefix_vanish {d n : ℕ} (hp : 0 < n) (hs : n ≤ d) : shortSum d n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [prefix_nonempty, Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem lower_error (k n : ℕ) :
    0 ≤ (if n = 0 then (1:ℤ) else 0) - shortSum (2*k+1) n ∧
    (if n = 0 then (1:ℤ) else 0) - shortSum (2*k+1) n ≤ (n.choose (2*k+2) : ℤ) := by
  cases n with
  | zero => simp [prefix_empty]
  | succ n =>
    have sign : (-1:ℤ)^(2*k+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [prefix_nonempty, sign]
    simp only [Nat.succ_ne_zero, ite_false, neg_one_mul, zero_sub, neg_neg]
    constructor
    · positivity
    · rw [Nat.choose_succ_succ n (2*k+1), Nat.cast_add]
      have h : (0:ℤ) ≤ (n.choose (2*k+2) : ℤ) := by positivity
      omega

theorem total_error {ι : Type*} (Q : Finset ι) (n : ι → ℕ) (k : ℕ) :
    0 ≤ (∑ q ∈ Q, if n q = 0 then (1:ℤ) else 0) -
      ∑ q ∈ Q, shortSum (2*k+1) (n q) ∧
    (∑ q ∈ Q, if n q = 0 then (1:ℤ) else 0) -
      (∑ q ∈ Q, shortSum (2*k+1) (n q)) ≤ ∑ q ∈ Q, ((n q).choose (2*k+2) : ℤ) := by
  rw [←sum_sub_distrib]
  exact ⟨sum_nonneg (fun q _ => (lower_error k (n q)).1),
    sum_le_sum (fun q _ => (lower_error k (n q)).2)⟩

theorem false_zero_fee (hit : Prop) [Decidable hit] (n : ℕ) (h : hit → n=0) :
    (if n=0 then (1:ℤ) else 0) - (if n=0 ∧ ¬hit then 1 else 0) =
      (if hit then 1 else 0) := by
  by_cases ht : hit
  · simp [ht,h ht]
  · by_cases hn : n=0 <;> simp [ht,hn]

def corrected (k n : ℕ) (hit : Prop) [Decidable hit] : ℤ :=
  shortSum (2*k+1) n - (if n=0 ∧ ¬hit then 1 else 0)

theorem corrected_le (k n : ℕ) (hit : Prop) [Decidable hit] (h : hit → n=0) :
    corrected k n hit ≤ if hit then (1:ℤ) else 0 := by
  rw [←false_zero_fee hit n h]
  exact sub_le_sub_right (sub_nonneg.mp (lower_error k n).1) _

theorem positive_original (n k : ℕ) (Q : Finset ℕ) (u w b marks : ℕ → ℕ)
    (hrow : ∀ q ∈ Q, q ≤ n ∧ Chen39RoughWitnessCount.chen (n-q) ∧
      Chen39RoughWitnessCount.chen (b q) ∧ 2 ≤ u q ∧ w q+2=5*u q ∧
      ((q=b q ∧ q+6=w q) ∨ (q=w q ∧ q+6=b q)))
    (hz : ∀ q ∈ Q, (u q).Prime ∧ (w q).Prime → marks q=0)
    (hp : 0 < ∑ q ∈ Q, (corrected k (marks q) ((u q).Prime ∧ (w q).Prime) : ℝ)) :
    Chen39GapSixStock.originalHit n := by
  apply Chen39AxisPrimeMass.positive_group (n := n) Q u w b
    (fun q => (corrected k (marks q) ((u q).Prime ∧ (w q).Prime) : ℝ))
    (fun _ => 1) hrow ?_ (fun _ _ => zero_le_one) (by simpa only [one_mul] using hp)
  intro q hq
  have h := corrected_le k (marks q) ((u q).Prime ∧ (w q).Prime) (hz q hq)
  by_cases h₁ : (u q).Prime <;> by_cases h₂ : (w q).Prime <;>
    simp [Chen39AxisPrimeMass.indicator,h₁,h₂] at h ⊢ <;> exact_mod_cast h

theorem overlap_refund (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∨ q then (1:ℤ) else 0) =
    (if p then 1 else 0)+(if q then 1 else 0)-(if p ∧ q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

theorem joint_exact (hit : Prop) [Decidable hit] {a b d : ℕ}
    (ht : hit → a=0 ∧ b=0)
    (hc : ¬hit → (0<a ∧ a≤d) ∨ (0<b ∧ b≤d)) :
    shortSum d a * shortSum d b = (if hit then 1 else 0) := by
  by_cases h : hit
  · obtain ⟨rfl,rfl⟩ := ht h
    simp [prefix_empty,h]
  · rcases hc h with hl | hr
    · simp [prefix_vanish hl.1 hl.2,h]
    · simp [prefix_vanish hr.1 hr.2,h]

theorem square_lower (hit : Prop) [Decidable hit] {b x : ℝ} (a : ℝ)
    (hb : b ≤ if hit then 1 else 0) (hz : hit → x = 0) :
    b*(1-a*x)^2 ≤ if hit then 1 else 0 := by
  by_cases h : hit
  · simpa [hz h] using hb
  · simp only [h, ite_false] at hb ⊢
    exact mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)

theorem linear_gain {b x H : ℝ} (hH : 0 < H) (hx : 0 ≤ x) (hcap : x ≤ H)
    (hz : x ≠ 0 → b ≤ 0) :
    b ≤ b*(1-x/H) ∧ 0 ≤ 1-x/H := by
  have hs : b*x ≤ 0 := by
    by_cases h : x = 0
    · simp [h]
    · exact mul_nonpos_of_nonpos_of_nonneg (hz h) hx
  exact ⟨by rw [mul_sub, mul_one, ←mul_div_assoc]; linarith [div_nonpos_of_nonpos_of_nonneg hs hH.le],
    sub_nonneg.mpr ((div_le_one hH).mpr hcap)⟩

theorem weighted_square_sum {ι : Type*} (Q : Finset ι) (b x : ι → ℝ) (a : ℝ) :
    ∑ q ∈ Q, b q * (1-a*x q)^2 =
    (∑ q ∈ Q, b q) + (2*a)*(∑ q ∈ Q, -(b q)*x q) -
    a^2*(∑ q ∈ Q, -(b q)*(x q)^2) := by
  simp only [mul_sum, ←sum_add_distrib, ←sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  ring

theorem moment_identity (base first second a : ℝ) :
    second*(base+2*a*first-a^2*second) + (a*second-first)^2 =
    base*second+first^2 := by ring

theorem optimum_criterion (base first second : ℝ) (hv : 0 < second) :
    0 < base*second+first^2 ↔ ∃ a : ℝ, 0 < base+2*a*first-a^2*second := by
  constructor
  · intro h
    refine ⟨first/second, ?_⟩
    have he := moment_identity base first second (first/second)
    rw [div_mul_cancel₀ _ hv.ne', sub_self, zero_pow (by decide), add_zero] at he
    exact (mul_pos_iff_of_pos_left hv).mp (he ▸ h)
  · rintro ⟨a,ha⟩
    rw [←moment_identity base first second a]
    exact add_pos_of_pos_of_nonneg (mul_pos hv ha) (sq_nonneg _)

end Chen39MarkedLoss
