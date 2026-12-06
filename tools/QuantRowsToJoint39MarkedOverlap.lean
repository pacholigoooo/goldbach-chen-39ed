import QuantRowsToJoint39WideCount
import Chen39RestrictedAffineSupply

/-! Two fixed-cutoff marks can be inserted into the common right selector
without changing the modulus of the outer Fourier exceptions. Each pair is
one right residue mask, and simultaneous normalization controls all three
debit terms. -/

namespace QuantRowsToJoint39MarkedOverlap

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.WindowModel
open QuantRowsToJoint39Assembly QuantRowsToJoint39Auxiliary
open scoped Classical BigOperators Topology
noncomputable section

open private Chen39RestrictedAffineSupply.two_primes_exhaust_p2 from Chen39RestrictedAffineSupply

def markMask (r s q : ℕ) : ℝ := if r ∣ q+6 ∧ s ∣ q+8 then 1 else 0

def markCount (R S : Finset ℕ) (q : ℕ) : ℝ := ∑ r ∈ R, ∑ s ∈ S, markMask r s q

def markedCount (R : Finset ℕ) (t : ℕ) : ℕ := (R.filter (fun r => r ∣ t)).card

theorem markCount_eq (R S : Finset ℕ) (q : ℕ) :
    markCount R S q = (markedCount R (q+6) : ℝ) * (markedCount S (q+8) : ℝ) := by
  unfold markCount markedCount
  rw [show (((R.filter (fun r => r ∣ q+6)).card : ℝ)) =
      ∑ r ∈ R, (if r ∣ q+6 then 1 else 0) by rw [← sum_filter]; simp]
  rw [show (((S.filter (fun s => s ∣ q+8)).card : ℝ)) =
      ∑ s ∈ S, (if s ∣ q+8 then 1 else 0) by rw [← sum_filter]; simp]
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  unfold markMask
  split_ifs <;> norm_num <;> tauto

theorem markCount_nonneg (R S : Finset ℕ) (q : ℕ) : 0 ≤ markCount R S q := by
  rw [markCount_eq]
  positivity

/-- A power-size label occurs only a bounded number of times per value,
even though the family of possible labels grows with the physical scale. -/
theorem markedCount_le {R : Finset ℕ} {B t : ℕ} {γ : ℝ}
    (hB : 1 < B) (ht : 0 < t) (htB : t ≤ B) (hγ : 0 < γ)
    (hR : ∀ r ∈ R, r.Prime ∧ (B : ℝ)^γ ≤ (r : ℝ)) :
    markedCount R t ≤ ⌊1/γ⌋₊ := by
  let F := R.filter (fun p => p ∣ t)
  have hSub : F ⊆ t.primeFactors := by
    intro r hr
    obtain ⟨hrR, hD⟩ := mem_filter.mp hr
    exact Nat.mem_primeFactors.mpr ⟨(hR r hrR).1, hD, ht.ne'⟩
  have hProd := (Nat.le_of_dvd ht
    ((prod_dvd_prod_of_subset F t.primeFactors id hSub).trans (Nat.prod_primeFactors_dvd t))).trans htB
  have hs : (∏ p ∈ F, p) ≤ B := by simpa only [id_eq] using hProd
  have hProdR : (∏ p ∈ F, (p : ℝ)) ≤ B := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr hs
  have hp : (B : ℝ)^(γ * (F.card : ℝ)) ≤ ∏ p ∈ F, (p : ℝ) := by
    rw [Real.rpow_mul_natCast (Nat.cast_nonneg B), ← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg B) _)
      (fun r hr => (hR r (mem_filter.mp hr).1).2)
  have hE : γ * (F.card : ℝ) ≤ 1 := by
    apply (Real.rpow_le_rpow_left_iff (Nat.one_lt_cast.mpr hB)).mp
    simpa only [Real.rpow_one] using hp.trans hProdR
  apply Nat.le_floor
  apply (le_div_iff₀ hγ).mpr
  simpa only [markedCount, F, mul_comm] using hE

private theorem affine_dvd_iff {d k q : ℕ} (hk : k < d) :
    d ∣ q+k ↔ q ≡ d-k [MOD d] := by
  have hz : d-k+k ≡ 0 [MOD d] := by
    rw [Nat.sub_add_cancel hk.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  constructor
  · intro h
    exact Nat.ModEq.add_right_cancel' k ((Nat.modEq_zero_iff_dvd.mpr h).trans hz.symm)
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp ((h.add_right k).trans hz)

/-- When the two labels are different primes, their joint mark is precisely
one Fourier residue mask, with the same sup norm cost as a single mask. -/
theorem crt_mark {r s : ℕ} (hr : 8 < r) (hs : 8 < s) (hCo : r.Coprime s) :
    ∃ a < r*s, ∀ q, q % (r*s) = a ↔ r ∣ q+6 ∧ s ∣ q+8 := by
  let z := Nat.chineseRemainder hCo (r - 6) (s - 8)
  have hz : z.val < r*s := Nat.chineseRemainder_lt_mul hCo _ _ (by omega) (by omega)
  refine ⟨z.val, hz, fun q => ?_⟩
  have hR : (q ≡ z.val [MOD r]) ↔ r ∣ q+6 := calc
    _ ↔ q ≡ r-6 [MOD r] := ⟨fun h => h.trans z.property.1,
      fun h => h.trans z.property.1.symm⟩
    _ ↔ _ := (affine_dvd_iff (by omega : 6 < r)).symm
  have hS : (q ≡ z.val [MOD s]) ↔ s ∣ q+8 := calc
    _ ↔ q ≡ s-8 [MOD s] := ⟨fun h => h.trans z.property.2,
      fun h => h.trans z.property.2.symm⟩
    _ ↔ _ := (affine_dvd_iff hs).symm
  rw [← hR, ← hS, Nat.modEq_and_modEq_iff_modEq_mul hCo]
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hz]

theorem fourier_mark_count {A R S : Finset ℕ} {u : ℕ → ℝ} {M : ℝ}
    (hR : ∀ r ∈ R, 8 < r ∧ r.Prime)
    (hS : ∀ s ∈ S, 8 < s ∧ s.Prime)
    (hDis : Disjoint R S) (hu : FourierBound A u M) :
    FourierBound A (fun q => u q * markCount R S q) ((R.card : ℝ) * S.card * M) := by
  have hOne (r : ℕ) (hr : r ∈ R) (s : ℕ) (hs : s ∈ S) :
      FourierBound A (fun q => u q * markMask r s q) M := by
    have hne : r ≠ s := fun he => (disjoint_left.mp hDis) hr (he.symm ▸ hs)
    obtain ⟨a, ha, hA⟩ := crt_mark (hR r hr).1 (hS s hs).1
      ((Nat.coprime_primes (hR r hr).2 (hS s hs).2).mpr hne)
    have hd : 0 < r*s := Nat.mul_pos (hR r hr).2.pos (hS s hs).2.pos
    refine (fourier_upper_power_on_row hd ha hu).congr (fun q _ => ?_)
    by_cases h : r ∣ q+6 ∧ s ∣ q+8
    · simp [markMask, h, (hA q).mpr h]
    · simp [markMask, h, (hA q).not.mpr h]
  have hSum : FourierBound A (fun q => ∑ r ∈ R, ∑ s ∈ S, u q * markMask r s q)
      (∑ _r ∈ R, ∑ _s ∈ S, M) := by
    apply FourierBound.sum
    intro r hr
    apply FourierBound.sum
    exact hOne r hr
  simp only [sum_const, nsmul_eq_mul, ← mul_assoc] at hSum
  refine hSum.congr (fun q _ => ?_)
  rw [markCount, mul_sum]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]

def normalizedMarks (N : ℕ) (R S : Finset ℕ) (K : ℝ) (q : ℕ) : ℝ :=
  if q ∈ Ioc N (2*N) then markCount R S q / K else 0

theorem normalized_range {N : ℕ} {R S : Finset ℕ} {K : ℝ} (hK : 0 < K)
    (hCap : ∀ q ∈ Ioc N (2*N), markCount R S q ≤ K) (q : ℕ) :
    0 ≤ normalizedMarks N R S K q ∧ normalizedMarks N R S K q ≤ 1 := by
  unfold normalizedMarks
  split_ifs with h
  · exact ⟨div_nonneg (markCount_nonneg R S q) hK.le, (div_le_one hK).mpr (hCap q h)⟩
  · norm_num

theorem fourier_normalized_marks {N : ℕ} {R S : Finset ℕ} {u : ℕ → ℝ} {M K : ℝ}
    (hR : ∀ r ∈ R, 8 < r ∧ r.Prime) (hS : ∀ s ∈ S, 8 < s ∧ s.Prime)
    (hDis : Disjoint R S) (hK : 0 < K)
    (hu : FourierBound (Ioc N (2*N)) u M) :
    FourierBound (Ioc N (2*N)) (fun q => u q * normalizedMarks N R S K q)
      ((R.card : ℝ) * S.card * M / K) := by
  have h := (fourier_mark_count hR hS hDis hu).smul K⁻¹
  rw [abs_of_nonneg (inv_nonneg.mpr hK.le), ← div_eq_inv_mul] at h
  refine h.congr (fun q hq => ?_)
  simp only [normalizedMarks, ite_eq_left hq]
  ring

theorem marked_debit_le (T : ℕ) (A : Finset ℕ) (ν m u v f U g : ℕ → ℝ)
    (hν : ∀ q, 0 ≤ ν q) (hm : ∀ q, 0 ≤ m q) (hv : ∀ q, 0 ≤ v q)
    (hf : ∀ q, 0 ≤ f q) (hU : ∀ q, f q ≤ U q)
    (hg : ∀ q, g q ≤ 1) :
    totalDebit T A ν m u v (fun q => f q * g q) (fun q => U q * g q) ≤
      totalDebit T A ν m u v f U := by
  unfold totalDebit
  apply sum_le_sum
  intro q _
  calc
    _ = (v (T-q) * (ν q * f q) + m (T-q) * (v q * f q) +
        m (T-q) * (|u q| * (U q-f q))) * g q := by ring
    _ ≤ _ := mul_le_of_le_one_right
      (add_nonneg (add_nonneg (mul_nonneg (hv _) (mul_nonneg (hν _) (hf _)))
        (mul_nonneg (hm _) (mul_nonneg (hv _) (hf _))))
        (mul_nonneg (hm _) (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hU _))))) (hg q)

/-- On the forced-five branch, the same two proper labels certify failure of
both genuine tests. The second label is a factor of the cofactor after 5. -/
theorem marked_point_fails_both {q r s : ℕ}
    (h5 : 5 ∣ q+8) (hr : r.Prime) (hs : s.Prime) (hs5 : s ≠ 5)
    (hrSize : r < q+6) (hsSize : 5*s < q+8)
    (hrD : r ∣ q+6) (hsD : s ∣ q+8) :
    ¬ (q+6).Prime ∧ ¬ (q+8).primeFactorsList.length ≤ 2 := by
  constructor
  · intro h
    exact (ne_of_lt hrSize) ((Nat.prime_dvd_prime_iff_eq hr h).mp hrD)
  · intro h
    have hC : Nat.Coprime 5 s :=
      (Nat.coprime_primes (by decide : Nat.Prime 5) hs).mpr hs5.symm
    have he := Chen39RestrictedAffineSupply.two_primes_exhaust_p2
      (by omega) h (by decide : Nat.Prime 5) hs (hC.mul_dvd_of_dvd_of_dvd h5 hsD)
    omega

#print axioms markedCount_le
#print axioms fourier_normalized_marks
#print axioms marked_debit_le
#print axioms marked_point_fails_both

end
end QuantRowsToJoint39MarkedOverlap