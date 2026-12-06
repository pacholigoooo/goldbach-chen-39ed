import Chen39SwitchedPrimeBands
import Chen39SwitchedPrimeInterval

namespace Chen39SwitchedPrimeStock

open Filter Finset Chen39SwitchedPrimeBands Chen39SwitchedPrimeInterval
open scoped Topology
noncomputable section

private theorem scale_count {C K X m s : ℝ} (hC : 0 ≤ C) (hX : 1 < X) (hm : 0 < m)
    (hs : 0 < s) (hy : X^s ≤ X/m) (hcount : C*Real.log (X/m)/(X/m) ≤ K) :
    C ≤ (K*X/(s*Real.log X))*(1/m) := by
  have hx := zero_lt_one.trans hX
  have hd := mul_pos hs (Real.log_pos hX)
  have hlog : s*Real.log X ≤ Real.log (X/m) := by
    rw [← Real.log_rpow hx]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx s) hy
  have hcollapse : (C*(s*Real.log X))*m ≤ K*X := by
    apply (le_div_iff₀ hm).mp
    calc C*(s*Real.log X) ≤ C*Real.log (X/m) := mul_le_mul_of_nonneg_left hlog hC
      _ ≤ K*(X/m) := (div_le_iff₀ (div_pos hx hm)).mp hcount
      _ = K*X/m := by ring
  rw [mul_one_div,le_div_iff₀ hm,le_div_iff₀ hd]
  calc C*m*(s*Real.log X) = C*(s*Real.log X)*m := by ring
    _ ≤ K*X := hcollapse

/-- The sum counts ordered triples of actual primes with the product in the physical
interval. Each of the first two primes lies in its prescribed power band. -/
def stock (X : ℕ) (a b c d : ℝ) : ℝ :=
  ∑ p ∈ band X a b, ∑ r ∈ band X c d, ((lastPrimes X (p*r)).card : ℝ)

theorem rectangle_stock_upper {a b c d ε : ℝ} (ha : 0<a) (hab : a≤b) (hc : 0<c)
    (hcd : c≤d) (hbd : b+d<1) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, stock X a b c d ≤
      ((1/24+ε)*(Real.log (b/a)*Real.log (d/c)+ε)/(1-b-d))*(X:ℝ)/Real.log X := by
  have hs : 0<1-b-d := by linarith
  have hP := last_prime_in_physical_interval hs hε
  have hM := (reciprocal_rectangle_limit ha hab hc hcd).eventually_lt_const
    (show Real.log (b/a)*Real.log (d/c) < Real.log (b/a)*Real.log (d/c)+ε by linarith)
  filter_upwards [eventually_ge_atTop (2:ℕ),hP,hM] with X hx hP hM
  have hX : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hx₀ := zero_lt_one.trans hX
  let B := (1/24+ε)*(X:ℝ)/((1-b-d)*Real.log X)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpoint (p r : ℕ) (hp : p ∈ band X a b) (hr : r ∈ band X c d) :
      ((lastPrimes X (p*r)).card : ℝ) ≤ B*(1/((p:ℝ)*r)) := by
    obtain ⟨hp',_,hpU⟩ := mem_band.mp hp
    obtain ⟨hr',_,hrU⟩ := mem_band.mp hr
    have hn := Nat.mul_pos hp'.pos hr'.pos
    have hm : 0<((p*r : ℕ):ℝ) := Nat.cast_pos.mpr hn
    have hsize : ((p*r:ℕ):ℝ) ≤ (X:ℝ)^(b+d) := by
      rw [Nat.cast_mul,Real.rpow_add hx₀]
      exact mul_le_mul hpU hrU (Nat.cast_nonneg r) (Real.rpow_nonneg hx₀.le b)
    have hy : (X:ℝ)^(1-b-d) ≤ (X:ℝ)/(p*r:ℕ) := by
      apply (le_div_iff₀ hm).mpr
      calc _ ≤ (X:ℝ)^(1-b-d)*(X:ℝ)^(b+d) := mul_le_mul_of_nonneg_left hsize (Real.rpow_nonneg hx₀.le _)
        _ = (X:ℝ) := by rw [← Real.rpow_add hx₀,show 1-b-d+(b+d)=1 by ring,Real.rpow_one]
    have h := (abs_le.mp (hP (p*r) hn hy)).2
    rw [← card_lastPrimes] at h
    have hcount : ((lastPrimes X (p*r)).card:ℝ)*Real.log ((X:ℝ)/(p*r:ℕ))/((X:ℝ)/(p*r:ℕ)) ≤ 1/24+ε := by
      linarith only [h]
    simpa only [B,Nat.cast_mul] using scale_count (Nat.cast_nonneg _) hX hm hs hy hcount
  calc stock X a b c d ≤ ∑ p ∈ band X a b, ∑ r ∈ band X c d, B*(1/((p:ℝ)*r)) :=
        sum_le_sum (fun p hp => sum_le_sum (fun r hr => hpoint p r hp hr))
    _ = B*(∑ p ∈ band X a b, ∑ r ∈ band X c d,1/((p:ℝ)*r)) := by simp only [mul_sum]
    _ ≤ B*(Real.log (b/a)*Real.log (d/c)+ε) := mul_le_mul_of_nonneg_left hM.le hB
    _ = _ := by dsimp [B]; rw [div_mul_eq_div_div]; ring

#print axioms rectangle_stock_upper

end
end Chen39SwitchedPrimeStock
