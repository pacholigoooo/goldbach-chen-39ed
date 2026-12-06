import Chen39FareyDispersion
import Chen39FareyRows
import Chen39FareyGrid

namespace Chen39FareyDetector

open Finset OAI.LargePrimeGaps Chen39FareyGrid Chen39FareyDispersion Chen39FareyRows
open scoped Classical
noncomputable section

def sieveSum {M : ℕ} (D : ℕ) (w : ℕ → ℂ) (B : Fin M → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ Icc 1 D, w d*∑ q : Fin M, B q*∑ u ∈ roots d, if ((q:ℕ)+u) ≡ n [MOD d] then 1 else 0

def grouped (D : ℕ) (w : ℕ → ℂ) (r : ℚ) := coefficient (moduli D r) w r

private theorem split_at_frequency {M : ℕ} (d : ℕ) (w : ℕ→ℂ) (B : Fin M→ℂ) (n : ℕ) (r : ℚ) :
    (w d/(d:ℂ)*(∑ u ∈ roots d,bvExp ((u:ℝ)*(r:ℝ))))*transform B r*bvExp (-(n:ℝ)*(r:ℝ)) =
      ∑ q : Fin M, ∑ u ∈ roots d, (w d/(d:ℂ)*B q)*bvExp ((((q:ℕ):ℝ)+u-n)*(r:ℝ)) := by
  unfold transform
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro u _
  rw [show (((q:ℕ):ℝ)+u-n)*(r:ℝ) = (u:ℝ)*(r:ℝ)+((q:ℕ):ℝ)*(r:ℝ)+(-(n:ℝ)*(r:ℝ)) by ring,
    bvExp_add,bvExp_add]
  ring

private theorem single_row {M d : ℕ} (hd : 0<d) (w : ℕ→ℂ) (B : Fin M→ℂ) (n : ℕ) :
    (∑ r ∈ grid d,(w d/(d:ℂ)*(∑ u ∈ roots d,bvExp ((u:ℝ)*(r:ℝ))))*
      transform B r*bvExp (-(n:ℝ)*(r:ℝ))) =
      w d*(∑ q : Fin M, B q*∑ u ∈ roots d, if ((q:ℕ)+u) ≡ n [MOD d] then 1 else 0) := by
  simp_rw [split_at_frequency]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [← mul_sum,row_orthogonality hd]
  by_cases he : ((q:ℕ)+u) ≡ n [MOD d]
  · simp only [he,ite_true,mul_one]
    have hdc : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hdc]
  · simp [he]

/-- Exact expansion of the physical sieve convolution, grouped by reduced
fractions, including the frequency with denominator one. -/
theorem frequencies_exact {M : ℕ} (D : ℕ) (w : ℕ→ℂ) (B : Fin M→ℂ) (n : ℕ) :
    contribution (allFrequencies D) (grouped D w) B n = sieveSum D w B n := by
  unfold contribution grouped coefficient moduli
  simp only [sum_mul,sum_filter,ite_mul,zero_mul]
  rw [sum_comm]
  unfold sieveSum
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter]
  have hF : (allFrequencies D).filter (fun r => r∈grid d) = grid d := by
    ext r
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => mem_biUnion.mpr ⟨d,hd,h⟩)
  rw [hF]
  exact single_row (mem_Icc.mp hd).1 w B n

theorem physical_indicator {d q n : ℕ} (hd : 0<d) (hqn : q≤n) :
    (∑ u ∈ roots d, if (q+u) ≡ n [MOD d] then (1:ℂ) else 0) =
      if d∣(n-q)*(n-q+2) then 1 else 0 := by
  let v := (n-q)%d
  have hqv : q+(n-q)=n := Nat.add_sub_of_le hqn
  have eqv (u : ℕ) (hu : u∈roots d) : (q+u ≡ n [MOD d]) ↔ u=v := by
    constructor
    · intro h
      have h' : u ≡ n-q [MOD d] := Nat.ModEq.add_left_cancel' q (hqv.symm ▸ h)
      change u%d=v at h'
      rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu).1)] at h'
    · rintro rfl
      simpa only [hqv] using (Nat.mod_modEq (n-q) d).add_left q
  have hmv := Nat.mod_modEq (n-q) d
  have hprod : v*(v+2) ≡ (n-q)*(n-q+2) [MOD d] := hmv.mul (hmv.add_right 2)
  have root_iff : v∈roots d ↔ d∣(n-q)*(n-q+2) := by
    rw [roots,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ hd)]
    exact ⟨fun h => Nat.modEq_zero_iff_dvd.mp (hprod.symm.trans h.modEq_zero_nat),
      fun h => Nat.modEq_zero_iff_dvd.mp (hprod.trans h.modEq_zero_nat)⟩
  have hsum : (∑ u ∈ roots d, if (q+u) ≡ n [MOD d] then (1:ℂ) else 0) =
      (∑ u ∈ roots d, if u=v then (1:ℂ) else 0) :=
    sum_congr rfl (fun u hu => by simp only [eqv u hu])
  rw [hsum]
  simp [root_iff]

def small (D Y : ℕ) := (allFrequencies D).filter (fun r => r.den≤Y)

def large (D Y : ℕ) := (allFrequencies D).filter (fun r => ¬r.den≤Y)

theorem tail_exact {M : ℕ} (D Y : ℕ) (w : ℕ→ℂ) (B : Fin M→ℂ) (n : ℕ) :
    sieveSum D w B n - contribution (small D Y) (grouped D w) B n =
      contribution (large D Y) (grouped D w) B n := by
  rw [← frequencies_exact D w B n,sub_eq_iff_eq_add]
  unfold contribution small large
  rw [add_comm]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

#print axioms frequencies_exact
#print axioms physical_indicator
#print axioms tail_exact

end
end Chen39FareyDetector
