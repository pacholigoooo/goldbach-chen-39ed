import Chen39AffineFareyDetector
import Chen39FareyAliasBound
import Chen39FareySharpBound
import Chen39RowHarmonic

/-! Denominator-by-denominator large sieve with the actual concurrences of
right endpoints and left roots. -/

namespace Chen39AffineFareyAliasBound

open Finset OAI.LargePrimeGaps Chen39FareyGrid Chen39FareyDispersion
open Chen39FareyDivisors Chen39AffineFareyDetector Chen39AffineFareyRoots Chen39FareySharpBound
open Chen39FareyAliasBound (aliasCost)
open private Chen39FareyRootLift.phase_periodic from Chen39FareyRootLift
open private Chen39FareyDispersion.sieveBound_nonneg from Chen39FareyDispersion
open scoped BigOperators Classical

noncomputable section

/-- All numerator dependence factors into the explicit Fourier sum of the
roots modulo the reduced denominator. Every lift has the same multiplicity. -/
theorem grouped_factor (D : ℕ) (w : ℕ→ℂ) (r : ℚ)
    (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    grouped D w r = (∑ u ∈ roots r.den,bvExp ((u:ℝ)*(r:ℝ)))*
      ∑ d ∈ moduli D r, (w d/(d:ℂ))*((roots (d/r.den)).card:ℂ) := by
  unfold grouped coefficient
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  by_cases hz : w d=0
  · simp [hz]
  obtain ⟨hdi,hgrid⟩ := mem_filter.mp hd
  have hd₀ : 0<d := (mem_Icc.mp hdi).1
  have hdiv := (grid_spec hgrid).2.2
  have heq := Nat.mul_div_cancel' hdiv
  have he : 0<d/r.den := Nat.div_pos (Nat.le_of_dvd hd₀ hdiv) r.den_pos
  have hc : r.den.Coprime (d/r.den) :=
    Nat.coprime_of_squarefree_mul (heq.symm ▸ hsf d hdi hz)
  have H := sum_reduced r.den_pos he hc (fun a : ℕ => bvExp ((a:ℝ)*(r:ℝ)))
  rw [heq] at H
  have hp := sum_congr (s₁:=roots d) rfl (fun u _ => Chen39FareyRootLift.phase_periodic r u)
  rw [hp,H]
  ring

def radial (D k : ℕ) (w : ℕ→ℂ) : ℂ :=
  ∑ d ∈ (Icc 1 D).filter (fun d => k∣d), (w d/(d:ℂ))*((roots (d/k)).card:ℂ)

private theorem grouped_radial {D : ℕ} {r : ℚ} (hr : r ∈ allFrequencies D)
    (w : ℕ→ℂ) (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    grouped D w r = rootTransform r.den r*radial D r.den w := by
  obtain ⟨h₀,h₁,_⟩ := frequency_spec hr
  rw [grouped_factor D w r hsf,moduli_exact h₀ h₁]
  rfl

theorem radial_bound (D k : ℕ) (hk : 0<k) (w : ℕ→ℂ)
    (hw : ∀ d∈Icc 1 D, ‖w d‖≤1) (hsf : ∀ d∈Icc 1 D,w d≠0 → Squarefree d) :
    ‖radial D k w‖ ≤ (harmonic D:ℝ)^2/(k:ℝ) := by
  let S := (Icc 1 D).filter fun d => k∣d
  let F (m : ℕ) := (m.divisors.card:ℝ)/(m:ℝ)
  have hData {d : ℕ} (hd : d∈S) : 0<d/k ∧ d/k≤D ∧ k*(d/k)=d := by
    obtain ⟨hI,he⟩ := mem_filter.mp hd
    exact ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hI).1 he) hk,
      (Nat.div_le_self ..).trans (mem_Icc.mp hI).2,Nat.mul_div_cancel' he⟩
  have hPoint (d : ℕ) (hd : d∈S) :
      ‖(w d/(d:ℂ))*((roots (d/k)).card:ℂ)‖ ≤ (1/(k:ℝ))*F (d/k) := by
    by_cases hZ : w d=0
    · simp only [hZ,zero_div,zero_mul,norm_zero]
      unfold F
      positivity
    have hdm := (hData hd).2.2
    have hSf : Squarefree (d/k) := (hsf d (mem_filter.mp hd).1 hZ).squarefree_of_dvd
      ⟨k,hdm.symm.trans (Nat.mul_comm ..)⟩
    have hc : (k:ℝ)*((d/k:ℕ):ℝ)=(d:ℝ) := by exact_mod_cast hdm
    rw [norm_mul,norm_div,Complex.norm_natCast,Complex.norm_natCast]
    calc
      _ ≤ (1/(d:ℝ))*((d/k).divisors.card:ℝ) :=
        mul_le_mul (div_le_div_of_nonneg_right (hw d (mem_filter.mp hd).1) (Nat.cast_nonneg d))
          (Nat.cast_le.mpr (card_roots_le hSf)) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        unfold F
        conv_lhs => rw [←hc]
        field_simp [Nat.cast_ne_zero.mpr hk.ne',Nat.cast_ne_zero.mpr (hData hd).1.ne']
  have hInj : Set.InjOn (fun d : ℕ => d/k) (S : Set ℕ) := by
    intro a ha b hb h
    exact (hData ha).2.2.symm.trans ((congrArg (fun m : ℕ => k*m) h).trans (hData hb).2.2)
  have hSub : S.image (fun d : ℕ => d/k) ⊆ Icc 1 D := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨(hData hd).1,(hData hd).2.1⟩
  have hTotal : (∑ d∈S,F (d/k)) ≤ (harmonic D:ℝ)^2 := by
    rw [←sum_image hInj]
    exact (sum_le_sum_of_subset_of_nonneg hSub (fun m _ _ => by unfold F; positivity)).trans
      (harmonic_divisors D)
  unfold radial
  calc
    _ ≤ ∑ d∈S,‖(w d/(d:ℂ))*((roots (d/k)).card:ℂ)‖ := norm_sum_le ..
    _ ≤ ∑ d∈S,(1/(k:ℝ))*F (d/k) := sum_le_sum hPoint
    _ ≤ _ := by
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left hTotal (by positivity)).trans_eq (by ring)

private theorem radial_zero {D k : ℕ} (w : ℕ→ℂ)
    (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) (hk : ¬Squarefree k) :
    radial D k w=0 := by
  apply sum_eq_zero
  intro d hd
  obtain ⟨hD,he⟩ := mem_filter.mp hd
  have hZ : w d=0 := by
    by_contra h
    exact hk ((hsf d hD h).squarefree_of_dvd he)
  simp [hZ]

private theorem one_grid {M D Y k : ℕ} (hk : k ∈ Ioc Y D) (hSF : Squarefree k)
    (w : ℕ→ℂ) (B : Fin M→ℂ)
    (hw : ∀ d∈Icc 1 D, ‖w d‖≤1) (hsf : ∀ d∈Icc 1 D,w d≠0 → Squarefree d) :
    (∑ r∈(large D Y).filter (fun r => r.den=k), ‖grouped D w r*transform B r‖^2) ≤
      (harmonic D:ℝ)^4 *
        ∑ q : Fin M,∑ t : Fin M,
          (‖B q‖*‖B t‖)*(if k∣collision q t then (k.divisors.card:ℝ)/(k:ℝ) else 0) := by
  have hp := lt_of_le_of_lt (Nat.zero_le Y) (mem_Ioc.mp hk).1
  have hkp : 0<(k:ℝ) := Nat.cast_pos.mpr hp
  let R := (large D Y).filter (fun r => r.den=k)
  have hGrid : R ⊆ grid k := by
    intro r hr
    obtain ⟨hRL,he⟩ := mem_filter.mp hr
    obtain ⟨h₀,h₁,_⟩ := frequency_spec (mem_filter.mp hRL).1
    exact (grid_iff hp r).mpr ⟨h₀,h₁,he ▸ dvd_rfl⟩
  have hFactor (r : ℚ) (hr : r∈R) :
      ‖grouped D w r*transform B r‖^2 =
        ‖radial D k w‖^2*‖rootTransform k r*transform B r‖^2 := by
    obtain ⟨hRL,he⟩ := mem_filter.mp hr
    rw [grouped_radial (mem_filter.mp hRL).1 w hsf,he,
      show rootTransform k r*radial D k w*transform B r=
        radial D k w*(rootTransform k r*transform B r) by ring,norm_mul,mul_pow]
  have hRoots (q t : Fin M) : ((rootMatches k q t).card:ℝ) ≤
      if k∣collision q t then (k.divisors.card:ℝ) else 0 := by
    by_cases h : k∣collision q t
    · rw [ite_eq_left h]
      exact Nat.cast_le.mpr ((roots_match_card_le ..).trans (card_roots_le hSF))
    · rw [ite_eq_right h]
      exact_mod_cast (roots_match_card_supported k q t).trans_eq (ite_eq_right h)
  let G := fun (q t : Fin M) => ‖B q‖*‖B t‖
  have hG (q t : Fin M) : 0≤G q t := by dsimp only [G]; positivity
  calc
    _ = ‖radial D k w‖^2 * ∑ r∈R,‖rootTransform k r*transform B r‖^2 := by
      rw [sum_congr rfl hFactor,←mul_sum]
    _ ≤ ((harmonic D:ℝ)^2/(k:ℝ))^2 * ∑ r∈grid k,‖rootTransform k r*transform B r‖^2 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (radial_bound D k hp w hw hsf) _)
        (sum_le_sum_of_subset_of_nonneg hGrid (fun _ _ _ => sq_nonneg _))
        (sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
    _ ≤ ((harmonic D:ℝ)^2/(k:ℝ))^2 *
      ((k:ℝ)*∑ q : Fin M,∑ t : Fin M,G q t*((rootMatches k q t).card:ℝ)) :=
      mul_le_mul_of_nonneg_left (rooted_grid_upper hp B) (sq_nonneg _)
    _ ≤ ((harmonic D:ℝ)^2/(k:ℝ))^2 *
      ((k:ℝ)*∑ q : Fin M,∑ t : Fin M,G q t*(if k∣collision q t then (k.divisors.card:ℝ) else 0)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum (fun q _ => sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hRoots q t) (hG q t))))
          hkp.le
    _ = _ := by
      rw [←mul_assoc,show ((harmonic D:ℝ)^2/(k:ℝ))^2*(k:ℝ) =
        (harmonic D:ℝ)^4*(1/(k:ℝ)) by field_simp]
      simp only [mul_assoc]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      split_ifs <;> ring

/-- Relative right energy with the literal integer collision polynomial.
There is only one large sieve, on the target ordinates. -/
theorem explicit_pair_tail {N M D Y : ℕ} (hD : 0<D) (w : ℕ→ℂ) (B : Fin M→ℂ)
    (hw : ∀ d∈Icc 1 D, ‖w d‖≤1) (hsf : ∀ d∈Icc 1 D,w d≠0 → Squarefree d) :
    (∑ n : Fin N, ‖sieveSum D w B n-contribution (small D Y) (grouped D w) B n‖^2) ≤
      sieveBound N D*(harmonic D:ℝ)^4*
        ∑ q : Fin M,∑ t : Fin M,(‖B q‖*‖B t‖)*aliasCost D Y (collision q t) := by
  simp only [tail_exact]
  have hh := dual hD (fun r hr => frequency_spec (mem_filter.mp hr).1) N
    (fun r => grouped D w r*transform B r) (F:=large D Y)
  apply hh.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Chen39FareyDispersion.sieveBound_nonneg N D)
  have hK : ∀ r∈large D Y,r.den∈Ioc Y D := by
    intro r hr
    obtain ⟨hr,hy⟩ := mem_filter.mp hr
    exact mem_Ioc.mpr ⟨lt_of_not_ge hy,(frequency_spec hr).2.2⟩
  rw [←sum_fiberwise_of_maps_to hK]
  have hSF :
      (∑ k∈Ioc Y D,∑ r∈(large D Y).filter (fun r => r.den=k),
        ‖grouped D w r*transform B r‖^2) =
      ∑ k∈(Ioc Y D).filter Squarefree,∑ r∈(large D Y).filter (fun r => r.den=k),
        ‖grouped D w r*transform B r‖^2 := by
    symm
    apply sum_subset (filter_subset ..)
    intro k hk hN
    have h : ¬Squarefree k := fun h => hN (mem_filter.mpr ⟨hk,h⟩)
    apply sum_eq_zero
    intro r hr
    obtain ⟨hm,he⟩ := mem_filter.mp hr
    simp [grouped_radial (mem_filter.mp hm).1 w hsf,he,radial_zero w hsf h]
  rw [hSF]
  calc
    _ ≤ ∑ k∈(Ioc Y D).filter Squarefree,(harmonic D:ℝ)^4*
          ∑ q : Fin M,∑ t : Fin M,(‖B q‖*‖B t‖)*
            (if k∣collision q t then (k.divisors.card:ℝ)/(k:ℝ) else 0) :=
      sum_le_sum (fun k hk => one_grid (mem_filter.mp hk).1 (mem_filter.mp hk).2 w B hw hsf)
    _ = _ := by
      rw [←mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      simp only [aliasCost,mul_sum]

#print axioms radial_bound
#print axioms explicit_pair_tail

end

end Chen39AffineFareyAliasBound
