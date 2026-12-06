import Chen39CofactorP4Hybrid

/-! Integer Richert weights on five bands. The factor count uses the same
integer as the marked divisibility tests and counts prime factors with multiplicity. -/
namespace Chen39FiveBandWeights

open Finset
open scoped Classical
noncomputable section

def ticks (B p : ℕ) : ℕ :=
  if p<B^20 then 5 else if p<B^24 then 4 else if p<B^28 then 3 else if p<B^32 then 2
  else if p<B^36 then 1 else 0

def marked (B : ℕ) := (B^36).primesLE.filter (fun p => B^16≤p ∧ p<B^36)

private theorem ticks_le (B p : ℕ) : ticks B p ≤ 5 := by unfold ticks; split_ifs <;> decide

private theorem factor_lb {B p : ℕ} (h : B^16≤p) : B^(4*(9-ticks B p))≤p := by
  unfold ticks
  split_ifs <;> norm_num <;> omega

theorem four_factor_cost {B t : ℕ} (hB : 2≤B) (ht : t≤B^108) (hs : Squarefree t)
    (hR : ∀ p ∈ t.primeFactors,B^16≤p) (hFour : 4≤t.primeFactorsList.length) :
    9≤∑ p ∈ t.primeFactors,ticks B p := by
  let f := fun p => 4*(9-ticks B p)
  have hPower := calc
    B^(∑ p ∈ t.primeFactors,f p) = ∏ p ∈ t.primeFactors,B^(f p) :=
      (prod_pow_eq_pow_sum ..).symm
    _ ≤ ∏ p ∈ t.primeFactors,p := prod_le_prod (fun p hp => factor_lb (hR p hp))
    _ = t := Nat.prod_primeFactors_of_squarefree hs
  have hExp : (∑ p ∈ t.primeFactors,f p) ≤ 108 := (Nat.pow_le_pow_iff_right (by omega : 1<B)).mp (hPower.trans ht)
  have hId : (∑ p ∈ t.primeFactors,f p)+4*(∑ p ∈ t.primeFactors,ticks B p) = t.primeFactors.card*36 := by
    rw [mul_sum,← sum_add_distrib]
    calc
      _ = ∑ _p ∈ t.primeFactors,36 := sum_congr rfl (fun p _ => by dsimp only [f]; have := ticks_le B p; omega)
      _ = _ := by simp
  have hc : t.primeFactors.card = t.primeFactorsList.length := by
    rw [← Nat.toFinset_factors]
    exact List.toFinset_card_of_nodup hs.nodup_primeFactorsList
  omega

theorem marked_debit {B t : ℕ} (hB : 2≤B) (ht : t≠0) (hR : ∀ p ∈ t.primeFactors,B^16≤p) :
    (∑ p ∈ t.primeFactors,ticks B p) = ∑ p ∈ marked B,if p∣t then ticks B p else 0 := by
  rw [← sum_filter]
  symm
  apply sum_subset
  · intro p hp
    obtain ⟨hM,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hM).1,hd,ht⟩
  · intro p hpf hno
    have hPrime := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    have hHi : B^36≤p := by
      by_contra! h
      exact hno (mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h.le,hPrime⟩,hR p hpf,h⟩,hd⟩)
    have H {i : ℕ} (hi : i≤36) : ¬p<B^i := not_lt.mpr ((Nat.pow_le_pow_right (by omega : 0<B) hi).trans hHi)
    simp only [ticks,H (by decide : 20≤36),H (by decide : 24≤36),H (by decide : 28≤36),
      H (by decide : 32≤36),not_lt.mpr hHi,ite_false]

theorem pointwise {B t : ℕ} (hB : 2≤B) (h₀ : t≠0) (ht : t≤B^108)
    (hR : ∀ p ∈ t.primeFactors,B^16≤p) :
    1 - (∑ p ∈ marked B,if p∣t then (ticks B p:ℝ) else 0)/9 - (if Squarefree t then 0 else 1) ≤
      (if Squarefree t ∧ t.primeFactorsList.length ≤ 3 then 1 else 0 : ℝ) := by
  have heq : (∑ p ∈ marked B,if p∣t then (ticks B p:ℝ) else 0) =
      ((∑ p ∈ t.primeFactors,ticks B p:ℕ):ℝ) := by
    exact_mod_cast (marked_debit hB h₀ hR).symm
  rw [heq]
  by_cases hSF : Squarefree t
  · by_cases hF : t.primeFactorsList.length≤3
    · simp only [hSF,hF,and_self,ite_true,sub_zero]; have := Nat.cast_nonneg (α:=ℝ) (∑ p ∈ t.primeFactors,ticks B p)
      linarith
    · have hc : (9:ℝ) ≤ ((∑ p ∈ t.primeFactors,ticks B p:ℕ):ℝ) := by
        exact_mod_cast four_factor_cost hB ht hSF hR (by omega)
      simp only [hSF,hF,and_false,ite_true,ite_false,sub_zero]
      linarith
  · simp only [hSF,false_and,ite_false]
    have := Nat.cast_nonneg (α:=ℝ) (∑ p ∈ t.primeFactors,ticks B p)
    linarith

#print axioms four_factor_cost
#print axioms marked_debit
#print axioms pointwise

/-- The cost is the sum of the *same* marked divisibility tests that
occur in the arithmetic progression remainder. -/
theorem weighted_lower (B : ℕ) (hB : 2≤B) (U : Finset ℕ) (t : ℕ → ℕ) (a : ℕ → ℝ)
    (ha : ∀ u ∈ U,0≤a u) (hT : ∀ u ∈ U,t u≠0 ∧ t u≤B^108 ∧ ∀ p ∈ (t u).primeFactors,B^16≤p) :
    (∑ u ∈ U,a u) -
      (∑ p ∈ marked B,(ticks B p:ℝ) * ∑ u ∈ U.filter (fun u => p ∣ t u), a u)/9 -
      (∑ u ∈ U.filter (fun u => ¬ Squarefree (t u)),a u) ≤
      ∑ u ∈ U.filter (fun u => Squarefree (t u) ∧ (t u).primeFactorsList.length≤3),a u := by
  let cost := fun u => ∑ p ∈ marked B, if p∣t u then (ticks B p:ℝ) else 0
  have hCost : ∑ u ∈ U, a u*cost u =
      ∑ p ∈ marked B,(ticks B p:ℝ) * ∑ u ∈ U.filter (fun u => p∣t u),a u := by
    simp only [cost,mul_sum,sum_filter,mul_ite,mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro u _
    by_cases h : p∣t u <;> simp [h,mul_comm]
  have hPt (u : ℕ) (hu : u∈U) :
      a u - a u*cost u/9 - (if ¬Squarefree (t u) then a u else 0) ≤
        if Squarefree (t u) ∧ (t u).primeFactorsList.length≤3 then a u else 0 := by
    obtain ⟨h₀,hSize,hR⟩ := hT u hu
    have h := mul_le_mul_of_nonneg_left (pointwise hB h₀ hSize hR) (ha u hu)
    simpa only [cost,mul_ite,mul_one,mul_zero,mul_sub,mul_div_assoc,ite_not] using h
  have h := sum_le_sum hPt
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,hCost,← sum_filter,← sum_filter] at h
  exact h

#print axioms weighted_lower

end
end Chen39FiveBandWeights
