import QuantRowsToJoint39WideCount

/-! A local positive term for the actual two-Chen model in any compatible
auxiliary progression. A prime dividing the progression modulus may be
prescribed in an extra right form above the auxiliary cutoff. It must
still avoid the four genuine Chen anchor forms. -/

namespace QuantRowsToJoint39MarkedModel

open Finset Filter
open ChenSquareSample ChenSquareSample.WindowModel ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Auxiliary QuantRowsToJoint39Assembly
open scoped Classical BigOperators

open private ChenPrescribedProgressions.affine_card ChenPrescribedProgressions.density_le_affine
  ChenPrescribedProgressions.mask from Conjectures.Goldbach.ChenPrescribedProgressions
open private QuantRowsToJoint39FourMoment.avoid_raw_roots_iff
  QuantRowsToJoint39FourMoment.prime_dvd_1050_iff from QuantRowsToJoint39FourMoment
open private QuantRowsToJoint39Assembly.model_clean from QuantRowsToJoint39Assembly
open private ChenSquareSample.RoughModel.primes_eq from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

private theorem affine_avoids {T c D p i : ℕ} (hp : p.Prime) (hD : ¬ p ∣ D)
    (hi : (i : ZMod p) ∉ affineForbidden (rightRoots T) c D p) :
    ((D*i+c : ℕ) : ZMod p) ∉ rightRoots T p := by
  intro hBad
  apply hi
  let : Fact p.Prime := ⟨hp⟩
  simp only [affineForbidden, dite_eq_left hp, ite_eq_right hD, mem_image]
  refine ⟨_, hBad, ?_⟩
  have hn : (D : ZMod p) ≠ 0 :=
    fun hz => hD ((ZMod.natCast_eq_zero_iff D p).mp hz)
  push_cast
  field_simp [hn]
  ring

private theorem affine_admissible (T c D p : ℕ) (hp : p.Prime) :
    ((affineForbidden (rightRoots T) c D p).card ≤ 6) ∧
    localMass (affineForbidden (rightRoots T) c D) p ≤ 4/5 := by
  have h := ChenPrescribedProgressions.affine_card (rightRoots T) c D hp
  by_cases hD : p ∣ D
  · rw [ite_eq_left hD] at h
    norm_num [localMass,h]
  · rw [ite_eq_right hD] at h
    simpa only [localMass,h] using rightRoots_local T p hp

/-- The normalized geometric contribution can be read from the length of
the interval of progression indices. The sieve rounding is absolute. -/
theorem model_on_progression {N T w Y a b D c lo hi : ℕ} {m₀ : ℝ}
    {g : ℕ → ℝ} (hw : 2 ≤ w) (hY : Y ≤ w) (hm₀ : 0 ≤ m₀) (hD : 1050 ∣ D)
    (hc : c < D) (hInt : lo ≤ hi) (hg : ∀ q, 0 ≤ g q)
    (hGeom : ∀ i ∈ Icc lo hi,
      D*i+c ≤ T ∧ D*i+c ∈ Ioc N (2*N) ∧ T-(D*i+c) ∈ Ioc N (2*N))
    (hRow : ∀ q ≤ T, q % D = c →
      (T-q) % 1050 = a ∧ q % 1050 = b ∧ g q = 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ D →
        ¬p ∣ q ∧ ¬p ∣ q+2 ∧ ¬p ∣ T-q ∧ ¬p ∣ T-q+2 ∧
          (7 < p → p ≤ Y → ¬p ∣ q+6 ∧ ¬p ∣ q+8)) :
    let m := fun q => m₀ * roughWeight (2*N) w q
    m₀^2 * (((hi-lo+1 : ℕ) : ℝ) / 2 * density (rightRoots T) w - sixRounding w) ≤
      rowPair T 1050 a b m (fun q => m q * (exactSelector Y q * g q)) := by
  dsimp only
  let R := affineForbidden (rightRoots T) c D
  let A := sifted R w lo hi
  let addr (i : ℕ) := D*i+c
  let m (q : ℕ) := m₀ * roughWeight (2*N) w q
  let f (q : ℕ) := ChenPrescribedProgressions.mask 1050 b
      (fun t => m t * (exactSelector Y t * g t)) q *
    ChenPrescribedProgressions.mask 1050 a m (T-q)
  have hLocal (i : ℕ) (hiA : i ∈ A) (p : ℕ) (hp : p ∈ w.primesLE) (hpD : ¬ p ∣ D) :
      ¬ p ∣ addr i ∧ ¬ p ∣ addr i + 2 ∧ ¬ p ∣ addr i + 6 ∧ ¬ p ∣ addr i + 8 ∧
        ¬ p ∣ T-addr i ∧ ¬ p ∣ T-addr i+2 := by
    have hP := Nat.prime_of_mem_primesLE hp
    have hP7 : 7 < p :=
      lt_of_not_ge (fun h => hpD (((QuantRowsToJoint39FourMoment.prime_dvd_1050_iff hP).mpr h).trans hD))
    have hp' : p ∈ FareyBrun.primes w := by rwa [ChenSquareSample.RoughModel.primes_eq]
    have hpS := affine_avoids hP hpD ((mem_filter.mp hiA).2 p hp')
    rw [rightRoots, ite_eq_left hP7] at hpS
    exact (QuantRowsToJoint39FourMoment.avoid_raw_roots_iff
      (hGeom i (mem_filter.mp hiA).1).1).mp hpS
  have hf (q : ℕ) : 0 ≤ f q := by
    unfold f ChenPrescribedProgressions.mask
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg hm₀ (rough_weight_bounds ..).1)
          (mul_nonneg (selector_unit_interval Y q).1 (hg q)))
        (mul_nonneg hm₀ (rough_weight_bounds ..).1)
    · simp
    · simp
    · simp
  have hTerm (i : ℕ) (hiA : i ∈ A) : f (addr i) = m₀^2 := by
    let q := addr i
    obtain ⟨hqT,hqI,hpI⟩ := hGeom i (mem_filter.mp hiA).1
    have hmod : q % D = c := by
      change (D*i+c) % D = c
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    obtain ⟨hA,hB,hgq,hAnchor⟩ := hRow q hqT hmod
    change Nat.mod (T-q) 1050 = a at hA
    change Nat.mod q 1050 = b at hB
    have hQ : Clean w q ∧ Clean w (q+2) := by
      constructor <;> intro p hp <;> by_cases hpD : p ∣ D
      · exact (hAnchor p (Nat.prime_of_mem_primesLE hp) hpD).1
      · exact (hLocal i hiA p hp hpD).1
      · exact (hAnchor p (Nat.prime_of_mem_primesLE hp) hpD).2.1
      · exact (hLocal i hiA p hp hpD).2.1
    have hP : Clean w (T-q) ∧ Clean w (T-q+2) := by
      constructor <;> intro p hp <;> by_cases hpD : p ∣ D
      · exact (hAnchor p (Nat.prime_of_mem_primesLE hp) hpD).2.2.1
      · exact (hLocal i hiA p hp hpD).2.2.2.2.1
      · exact (hAnchor p (Nat.prime_of_mem_primesLE hp) hpD).2.2.2.1
      · exact (hLocal i hiA p hp hpD).2.2.2.2.2
    have hClean : RightClean Y q := by
      intro p hp h7
      have hpw := Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp hp).1.trans hY,Nat.prime_of_mem_primesLE hp⟩
      by_cases hpD : p ∣ D
      · obtain ⟨h₀,h₂,_,_,hLast⟩ := hAnchor p (Nat.prime_of_mem_primesLE hp) hpD
        obtain ⟨h₆,h₈⟩ := hLast h7 (Nat.mem_primesLE.mp hp).1
        exact ⟨h₀,h₂,h₆,h₈⟩
      · obtain ⟨h₀,h₂,h₆,h₈,_,_⟩ := hLocal i hiA p hpw hpD
        exact ⟨h₀,h₂,h₆,h₈⟩
    change f q = _
    dsimp only [f,ChenPrescribedProgressions.mask,m]
    rw [ite_eq_left hB, ite_eq_left hA, QuantRowsToJoint39Assembly.model_clean hqI hQ,
      QuantRowsToJoint39Assembly.model_clean hpI hP, exactSelector, ite_eq_left hClean,
      hgq, mul_one, mul_one, pow_two]
  have hImage : A.image addr ⊆ range (T+1) := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact mem_range.mpr (Nat.lt_succ_of_le (hGeom i (mem_filter.mp hi).1).1)
  have hInj : Function.Injective addr := by
    intro i j he
    dsimp only [addr] at he
    exact Nat.eq_of_mul_eq_mul_left (Nat.zero_le c |>.trans_lt hc) (Nat.add_right_cancel he)
  have hCount := ChenSixRoughWindow.interval_lower_six R hw hInt (affine_admissible T c D)
  rw [ChenSquareSample.RoughModel.primes_eq] at hCount
  change (((hi-lo+1 : ℕ) : ℝ) * density R w / 2 - sixRounding w) ≤ (A.card : ℝ) at hCount
  have hDen := ChenPrescribedProgressions.density_le_affine (rightRoots T) c D w
    (fun p hp => (rightRoots_local T p hp).2)
  have hLB : (((hi-lo+1 : ℕ) : ℝ) / 2 * density (rightRoots T) w - sixRounding w) ≤
      (A.card : ℝ) := by
    apply le_trans _ hCount
    change density (rightRoots T) w ≤ density R w at hDen
    rw [show ((hi-lo+1 : ℕ) : ℝ) / 2 * density (rightRoots T) w =
      ((hi-lo+1 : ℕ) : ℝ) * density (rightRoots T) w / 2 by ring]
    exact sub_le_sub_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDen (Nat.cast_nonneg (hi-lo+1))) (by norm_num)) _
  change _ ≤ rowPair T 1050 a b m (fun q => m q * (exactSelector Y q * g q))
  rw [rowPair_swap]
  change _ ≤ ∑ q ∈ range (T+1), f q
  calc
    _ ≤ m₀^2 * (A.card : ℝ) := mul_le_mul_of_nonneg_left hLB (sq_nonneg _)
    _ = ∑ q ∈ A.image addr, f q := by
      rw [sum_image (fun _ _ _ _ h => hInj h), sum_congr rfl hTerm]
      simp [mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hImage (fun q _ _ => hf q)

#print axioms model_on_progression

end QuantRowsToJoint39MarkedModel