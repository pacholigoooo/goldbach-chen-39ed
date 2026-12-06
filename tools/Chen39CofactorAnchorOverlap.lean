import Chen39CofactorDualTransfer
import Chen39CofactorParity

/-! Prime statuses on the two genuinely transferred cofactor families
    and a finite limitation of a bound on the number of prime forms. -/
namespace Chen39CofactorAnchorOverlap

open Finset ArithmeticFunction ChenSquareSample ChenSquareSample.ChenMinor
open ChenSquareSample.BrunCut
open Chen39CofactorChenCore Chen39CofactorParityP2 Chen39CofactorParity Chen39CofactorDualTransfer
open scoped Classical

open private Chen39CofactorParity.sign_of_factor_count from Chen39CofactorParity

private theorem cofactor_clean_of_prime {u Z : ℕ} (hp : u.Prime) (hUZ : Z < u) :
    Clean Z u := by
  intro ell hell hDvd
  obtain ⟨hle,hPrime⟩ := Nat.mem_primesLE.mp hell
  rcases (Nat.dvd_prime hp).mp hDvd with h | h
  · exact hPrime.ne_one h
  · omega

theorem p2_chen_add_prime_shift {X T Z w q : ℕ} (hA : q ∈ fullP2Chen X T Z w)
    (ht : (q+6).Prime) : q ∈ fullDualChen X T Z w := by
  obtain ⟨hChen,hSF⟩ := mem_filter.mp hA
  obtain ⟨hP₂,hqT,hpB,hp,hp₀,hp₂⟩ := mem_filter.mp hChen
  obtain ⟨hR,_⟩ := mem_filter.mp hP₂
  obtain ⟨hqB,hq₀,hq₂,hq₆,_,hqSF,u,hu,hUZ,hmod,huP,he⟩ := mem_filter.mp hR
  have hΩ : u.primeFactorsList.length ≤ 2 := by simp [Nat.primeFactorsList_prime huP]
  have huC := cofactor_clean_of_prime huP hUZ
  have hD : q ∈ dualRight X Z :=
    mem_filter.mpr ⟨hqB,hq₀,hq₂,hq₆,ht,hqSF,u,hu,hUZ,huP.one_lt,hmod,huC,hΩ,he⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hD,hqT,hpB,hp,hp₀,hp₂⟩,hSF⟩

theorem dual_chen_add_prime_cofactor {X T Z w q : ℕ} (hB : q ∈ fullDualChen X T Z w)
    (huPrime : ((q+8)/5).Prime) : q ∈ fullP2Chen X T Z w := by
  obtain ⟨hChen,hSF⟩ := mem_filter.mp hB
  obtain ⟨hRight,hqT,hpB,hp,hp₀,hp₂⟩ := mem_filter.mp hChen
  obtain ⟨hqB,hq₀,hq₂,hq₆,ht,hqSF,u,hu,hUZ,_,hmod,_,_,he⟩ := mem_filter.mp hRight
  have huP : u.Prime := by rwa [show u = (q+8)/5 by omega]
  have hΩ : (q+6).primeFactorsList.length ≤ 2 := by simp [Nat.primeFactorsList_prime ht]
  have hC : q ∈ cofactorRight X Z :=
    mem_filter.mpr ⟨hqB,hq₀,hq₂,hq₆,hΩ.trans (by decide),hqSF,u,hu,hUZ,hmod,huP,he⟩
  have hA : q ∈ p2Right X Z := mem_filter.mpr ⟨hC,hΩ⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hA,hqT,hpB,hp,hp₀,hp₂⟩,hSF⟩

theorem fixed_five_union_support {X T Z w q : ℕ}
    (h : q ∈ fullP2Chen X T Z w ∪ fullDualChen X T Z w) :
    1 < (q+8)/5 ∧ ((q+8)/5).primeFactorsList.length ≤ 2 ∧
      1 < q+6 ∧ (q+6).primeFactorsList.length ≤ 2 ∧
      (Nat.Prime ((q+8)/5) ∨ Nat.Prime (q+6)) := by
  rcases mem_union.mp h with hA | hB
  · obtain ⟨_,_,_,_,_,_,_,_,_,ht,_,u,_,_,_,hu,he⟩ := full_p2_chen_mem hA
    have hEu : (q+8)/5 = u := by omega
    rw [hEu]
    have hΩ : u.primeFactorsList.length ≤ 2 := by simp [Nat.primeFactorsList_prime hu]
    exact ⟨hu.one_lt,hΩ,by omega,ht,Or.inl hu⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,ht,_,_,u,_,_,hu,_,_,hΩ,he⟩ := full_dual_chen_mem hB
    have hEu : (q+8)/5 = u := by omega
    rw [hEu]
    have hΩt : (q+6).primeFactorsList.length ≤ 2 := by simp [Nat.primeFactorsList_prime ht]
    exact ⟨hu,hΩ,by omega,hΩt,Or.inr ht⟩

theorem fixed_five_inter_eq_filter (X T Z w : ℕ) :
    fullP2Chen X T Z w ∩ fullDualChen X T Z w =
      (fullP2Chen X T Z w ∪ fullDualChen X T Z w).filter
        (fun q => Nat.Prime ((q+8)/5) ∧ Nat.Prime (q+6)) := by
  ext q
  constructor
  · intro h
    obtain ⟨hA,hB⟩ := mem_inter.mp h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,u,_,_,_,hu,he⟩ := full_p2_chen_mem hA
    obtain ⟨_,_,_,_,_,_,_,_,_,ht,_⟩ := full_dual_chen_mem hB
    refine mem_filter.mpr ⟨mem_union_left _ hA,?_,ht⟩
    rwa [show (q+8)/5 = u by omega]
  · intro h
    obtain ⟨hU,hu,ht⟩ := mem_filter.mp h
    rcases mem_union.mp hU with hA | hB
    · exact mem_inter.mpr ⟨hA,p2_chen_add_prime_shift hA ht⟩
    · exact mem_inter.mpr ⟨dual_chen_add_prime_cofactor hB hu,hB⟩

private theorem p2_sign {n : ℕ} (hn : 1 < n) (hΩ : n.primeFactorsList.length ≤ 2) :
    paritySign n = (if n.Prime then -1 else 1) := by
  have hn₀ : 0 < n := by omega
  by_cases hp : n.Prime
  · have h₁ : n.primeFactorsList.length = 1 := cardFactors_eq_one_iff_prime.mpr hp
    norm_num [hp, Chen39CofactorParity.sign_of_factor_count hn₀ h₁]
  · have hP : 0 < n.primeFactorsList.length := cardFactors_pos_iff_one_lt.mpr hn
    have hN : n.primeFactorsList.length ≠ 1 := fun h => hp (cardFactors_eq_one_iff_prime.mp h)
    have h₂ : n.primeFactorsList.length = 2 := by omega
    norm_num [hp, Chen39CofactorParity.sign_of_factor_count hn₀ h₂]

noncomputable def overlapSign (q : ℕ) : ℝ := paritySign (((q+8)/5) * (q+6))

private theorem p2_joint_eq_signed {q : ℕ} (hU : 1 < (q+8)/5)
    (hU₂ : ((q+8)/5).primeFactorsList.length ≤ 2) (ht : 1 < q+6)
    (ht₂ : (q+6).primeFactorsList.length ≤ 2) (hAny : Nat.Prime ((q+8)/5) ∨ Nat.Prime (q+6)) :
    (if Nat.Prime ((q+8)/5) ∧ Nat.Prime (q+6) then (1:ℝ) else 0) = (1 + overlapSign q) / 2 := by
  have hm : overlapSign q = paritySign ((q+8)/5) * paritySign (q+6) := by
    simp only [overlapSign, paritySign, liouville_apply_mul, Int.cast_mul]
  rw [hm,p2_sign hU hU₂,p2_sign ht ht₂]
  by_cases h₀ : Nat.Prime ((q+8)/5) <;> by_cases h₁ : Nat.Prime (q+6)
  · norm_num [h₀,h₁]
  · norm_num [h₀,h₁]
  · norm_num [h₀,h₁]
  · exact False.elim (hAny.elim h₀ h₁)

/-- The intersection is detected by a mixed sign on the actual union.
    A common roughness cutoff and the genuine left Chen endpoint are
    included in both arms. -/
theorem fixed_five_weighted_overlap (X T Z w : ℕ) (f : ℕ → ℝ) :
    let A := fullP2Chen X T Z w
    let B := fullDualChen X T Z w
    (∑ q ∈ A ∩ B, f q) =
      ((∑ q ∈ A ∪ B, f q) + (∑ q ∈ A ∪ B, f q * overlapSign q)) / 2 := by
  dsimp only
  rw [fixed_five_inter_eq_filter, sum_filter, ← sum_add_distrib, Finset.sum_div]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hU,hU₂,ht,ht₂,hAny⟩ := fixed_five_union_support hq
  have h := p2_joint_eq_signed hU hU₂ ht ht₂ hAny
  have hPoint : (if Nat.Prime ((q+8)/5) ∧ Nat.Prime (q+6) then f q else 0) =
      f q * (if Nat.Prime ((q+8)/5) ∧ Nat.Prime (q+6) then (1:ℝ) else 0) := by
    split_ifs <;> simp
  rw [hPoint,h]
  ring

noncomputable def mixedSignAt (X T Z w : ℕ) : ℝ :=
  ∑ q ∈ fullP2Chen X T Z w ∪ fullDualChen X T Z w, overlapSign q

/-- Signed mass measured against a prescribed relative intersection. -/
noncomputable def centeredOverlapSign (X T Z w : ℕ) (β : ℝ) : ℝ :=
  mixedSignAt X T Z w + (1-β) * ((fullP2Chen X T Z w ∪ fullDualChen X T Z w).card : ℝ)

/-- Only the negative tail on the true, common-left union matters when
    converting its known candidate mass to simultaneous prime anchors. -/
theorem zero_overlap_le_negative_energy (G : Finset ℕ) (X Z w : ℕ) {β m : ℝ}
    (hβ : 0 ≤ β) (hm : 0 ≤ m)
    (hLower : ∀ T ∈ G, m ≤ ((fullP2Chen X T Z w ∪ fullDualChen X T Z w).card : ℝ)) :
    ((G.filter (fun T => fullP2Chen X T Z w ∩ fullDualChen X T Z w = ∅)).card : ℝ) * (β*m)^2 ≤
      ∑ T ∈ G, (max 0 (-centeredOverlapSign X T Z w β))^2 := by
  let B := G.filter (fun T => fullP2Chen X T Z w ∩ fullDualChen X T Z w = ∅)
  have hEvery (T : ℕ) (hT : T ∈ B) : (β*m)^2 ≤ (max 0 (-centeredOverlapSign X T Z w β))^2 := by
    obtain ⟨hTG,hBad⟩ := mem_filter.mp hT
    have hMass := fixed_five_weighted_overlap X T Z w (fun _ => 1)
    dsimp only at hMass
    rw [hBad] at hMass
    simp only [sum_const,nsmul_eq_mul,mul_one,one_mul,card_empty,Nat.cast_zero] at hMass
    have hNeg : mixedSignAt X T Z w = -((fullP2Chen X T Z w ∪ fullDualChen X T Z w).card : ℝ) := by
      unfold mixedSignAt
      linarith only [hMass]
    have hBound : β * m ≤ max 0 (-centeredOverlapSign X T Z w β) := calc
      _ ≤ β * ((fullP2Chen X T Z w ∪ fullDualChen X T Z w).card : ℝ) :=
        mul_le_mul_of_nonneg_left (hLower T hTG) hβ
      _ = -centeredOverlapSign X T Z w β := by unfold centeredOverlapSign; rw [hNeg]; ring
      _ ≤ _ := le_max_right _ _
    exact pow_le_pow_left₀ (mul_nonneg hβ hm) hBound 2
  change (B.card : ℝ) * (β*m)^2 ≤ _
  calc
    _ = ∑ T ∈ B, (β*m)^2 := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ ∑ T ∈ B, (max 0 (-centeredOverlapSign X T Z w β))^2 := sum_le_sum hEvery
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)

private theorem fixed_anchor_flips {u : ℕ} (hu : 0 < u) :
    liouville (2 * (5 * u - 2) - 1) = -liouville (2 * u - 1) := by
  have he : 2 * (5 * u - 2) - 1 = 5 * (2 * u - 1) := by omega
  have h5 : liouville 5 = -1 := by
    rw [liouville_apply (by decide : (5 : ℕ) ≠ 0),cardFactors_apply_prime (by decide : Nat.Prime 5)]
    norm_num
  rw [he, liouville_apply_mul, h5, neg_one_mul]

/-- A bound on the number of selected prime forms, or on a weighted sum
    of their indicators, must distinguish at least half of the available
    mass before it can force the prescribed adjacent affine pair. -/
theorem half_weight_avoids_fixed_anchor (S : Finset ℕ) (hS : ∀ u ∈ S, 0 < u) (f : ℕ → ℝ) :
    ∃ W ⊆ S, (∑ u ∈ S, f u) / 2 ≤ ∑ u ∈ W, f u ∧
      ∀ u ∈ W, 5 * u - 2 ∉ W := by
  let P := fun u : ℕ => 0 < liouville (2*u-1)
  let A := S.filter P
  let B := S.filter (fun u => ¬ P u)
  have hSum : (∑ u ∈ A, f u) + (∑ u ∈ B, f u) = ∑ u ∈ S, f u :=
    sum_filter_add_sum_filter_not S P f
  by_cases hA : (∑ u ∈ S, f u) / 2 ≤ ∑ u ∈ A, f u
  · refine ⟨A,filter_subset ..,hA,?_⟩
    intro u hu hv
    obtain ⟨huS,hpos⟩ := mem_filter.mp hu
    have hNext := (mem_filter.mp hv).2
    change 0 < liouville _ at hpos hNext
    rw [fixed_anchor_flips (hS u huS)] at hNext
    omega
  · have hB : (∑ u ∈ S, f u) / 2 ≤ ∑ u ∈ B, f u := by linarith only [hSum,lt_of_not_ge hA]
    refine ⟨B,filter_subset ..,hB,?_⟩
    intro u hu hv
    obtain ⟨huS,hpos⟩ := mem_filter.mp hu
    have hNext := (mem_filter.mp hv).2
    have hne : liouville (2*u-1) ≠ 0 := liouville_ne_zero (by have := hS u huS; omega)
    change ¬ 0 < liouville _ at hpos hNext
    rw [fixed_anchor_flips (hS u huS)] at hNext
    omega

#print axioms fixed_five_weighted_overlap
#print axioms zero_overlap_le_negative_energy
#print axioms half_weight_avoids_fixed_anchor

end Chen39CofactorAnchorOverlap
