import Chen39FareyAliasBound
import Chen39PrefixEnergy

/-! The three collision shifts are separated before summing the actual
right divisors. -/

namespace Chen39FareyAliasEnergy

open Finset Chen39FareyAliasBound Chen39FareyRootPairs Chen39FareyDetector
open Chen39FareyDispersion Chen39FareySharpBound Chen39PrefixEnergy
open private Chen39FareyDispersion.sieveBound_nonneg from Chen39FareyDispersion
open scoped BigOperators Classical

noncomputable section

theorem cost_zero (D Y : ℕ) : aliasCost D Y 0 ≤ (harmonic D:ℝ)^2 := by
  unfold aliasCost
  simp only [dvd_zero,ite_true]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)).trans (harmonic_divisors D)
  exact fun k hk => mem_Icc.mpr ⟨by have h := (mem_Ioc.mp (mem_filter.mp hk).1).1; omega,
    (mem_Ioc.mp (mem_filter.mp hk).1).2⟩

theorem cost_nonzero {D Y h : ℕ} (hY : 0<Y) (hh : h≠0) :
    aliasCost D Y h ≤ (h.divisors.card:ℝ)^2/(Y:ℝ) := by
  unfold aliasCost
  rw [←sum_filter]
  let S := ((Ioc Y D).filter Squarefree).filter (fun k => k∣h)
  have hSub : S ⊆ h.divisors := fun k hk => Nat.mem_divisors.mpr ⟨(mem_filter.mp hk).2,hh⟩
  calc
    _ ≤ ∑ _k∈S,(h.divisors.card:ℝ)/(Y:ℝ) := by
      apply sum_le_sum
      intro k hk
      have hki := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hk).1).1).1
      have hcard := card_le_card (Nat.divisors_subset_of_dvd hh (mem_filter.mp hk).2)
      apply div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard)
        (Nat.cast_pos.mpr hY) (Nat.cast_le.mpr hki.le)
    _ ≤ ∑ _k∈h.divisors,(h.divisors.card:ℝ)/(Y:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

private theorem near_card {M : ℕ} (q : Fin M) :
    ((univ : Finset (Fin M)).filter (fun t : Fin M => collision q t=0)).card ≤ 3 := by
  let S := (univ : Finset (Fin M)).filter fun t : Fin M => collision q t=0
  have hInj : Set.InjOn Fin.val (↑S : Set (Fin M)) := fun _ _ _ _ h => Fin.ext h
  have hSub : S.image Fin.val ⊆ ({(q:ℕ),(q:ℕ)+2,(q:ℕ)-2} : Finset ℕ) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    have h := (collision_zero_iff (q:ℕ) (v:ℕ)).mp (mem_filter.mp hv).2
    simp only [mem_insert,mem_singleton]
    omega
  rw [←card_image_of_injOn hInj]
  exact (card_le_card hSub).trans (by
    calc
      _ ≤ (({(q:ℕ)+2,(q:ℕ)-2} : Finset ℕ).card)+1 := card_insert_le ..
      _ ≤ 3 := by
        have h := card_insert_le ((q:ℕ)+2) ({(q:ℕ)-2} : Finset ℕ)
        simp only [card_singleton] at h
        omega)

theorem near_energy {M : ℕ} (B : Fin M→ℂ) :
    (∑ q : Fin M,∑ t : Fin M,if collision q t=0 then ‖B q‖*‖B t‖ else 0) ≤
      3*energy B := by
  let F (q t : Fin M) : ℝ := if collision q t=0 then ‖B q‖^2 else 0
  have hP (q t : Fin M) :
      2*(if collision q t=0 then ‖B q‖*‖B t‖ else 0)≤F q t+F t q := by
    have hSym : collision q t=0 ↔ collision t q=0 := by
      simp_rw [collision_zero_iff]
      omega
    by_cases h : collision q t=0
    · rw [ite_eq_left h]
      simp only [F,ite_eq_left h,ite_eq_left (hSym.mp h)]
      nlinarith only [sq_nonneg (‖B q‖-‖B t‖)]
    · have hh : ¬collision t q=0 := fun e => h (hSym.mpr e)
      simp [F,h,hh]
  have hMain : 2*(∑ q : Fin M,∑ t : Fin M,if collision q t=0 then ‖B q‖*‖B t‖ else 0) ≤
      2*(∑ q : Fin M,∑ t : Fin M,F q t) := by
    simp only [mul_sum]
    calc
      _ ≤ ∑ q : Fin M,∑ t : Fin M,(F q t+F t q) :=
        sum_le_sum (fun q _ => sum_le_sum (fun t _ => hP q t))
      _ = _ := by
        simp only [sum_add_distrib]
        rw [sum_comm (f:=fun q t => F t q),←two_mul]
        simp only [mul_sum]
  have hA : (∑ q : Fin M,∑ t : Fin M,F q t) ≤ 3*energy B := by
    unfold energy
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    unfold F
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (near_card q)) (sq_nonneg _)
  exact le_of_mul_le_mul_left (hMain.trans (mul_le_mul_of_nonneg_left hA (by norm_num)))
    (by norm_num)

/-- Uniform estimate for the alias cost. Only the true short shifts
0 and ±2 pay the harmonic term. -/
theorem bounded_alias_energy {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (D Y M : ℕ), 0<Y → ∀ B : Fin M→ℂ,
      (∑ q : Fin M,∑ t : Fin M,(‖B q‖*‖B t‖)*aliasCost D Y (collision q t)) ≤
        3*(harmonic D:ℝ)^2*energy B+
        (C*((M+2:ℕ):ℝ)^ε/(Y:ℝ))*(∑ q : Fin M,‖B q‖)^2 := by
  obtain ⟨C,hC,hTau⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (ε/6)
    (by positivity)
  refine ⟨C^2,by positivity,?_⟩
  intro D Y M hY B
  let K := C^2*((M+2:ℕ):ℝ)^ε/(Y:ℝ)
  have hK : 0≤K := by dsimp only [K]; positivity
  have hPow : (((((M+2:ℕ):ℝ)^3)^(ε/6))^2)=((M+2:ℕ):ℝ)^ε := by
    rw [←Real.rpow_mul_natCast (by positivity) (ε/6) 2,←Real.rpow_natCast _ 3,←Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hPoint (q t : Fin M) : (‖B q‖*‖B t‖)*aliasCost D Y (collision q t) ≤
      (if collision q t=0 then ‖B q‖*‖B t‖ else 0)*(harmonic D:ℝ)^2+
      (‖B q‖*‖B t‖)*K := by
    have hw : 0≤‖B q‖*‖B t‖ := by positivity
    by_cases hc : collision q t=0
    · rw [hc,ite_eq_left rfl]
      exact (mul_le_mul_of_nonneg_left (cost_zero D Y) hw).trans
        (le_add_of_nonneg_right (mul_nonneg hw hK))
    · rw [ite_eq_right hc,zero_mul,zero_add]
      apply mul_le_mul_of_nonneg_left _ hw
      apply (cost_nonzero hY hc).trans
      have hSize : ((collision q t:ℕ):ℝ) ≤ ((M+2:ℕ):ℝ)^3 := by
        exact_mod_cast collision_size q.isLt t.isLt
      have hT := (hTau (collision q t)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hSize (by positivity : 0≤ε/6)) hC.le)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Y)
      calc
        _ ≤ (C*((((M+2:ℕ):ℝ)^3)^(ε/6)))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hT 2
        _ = _ := by rw [mul_pow,hPow]
  calc
    _ ≤ ∑ q : Fin M,∑ t : Fin M,
        ((if collision q t=0 then ‖B q‖*‖B t‖ else 0)*(harmonic D:ℝ)^2+
          (‖B q‖*‖B t‖)*K) := sum_le_sum (fun q _ => sum_le_sum (fun t _ => hPoint q t))
    _ = (∑ q : Fin M,∑ t : Fin M,if collision q t=0 then ‖B q‖*‖B t‖ else 0)*
          (harmonic D:ℝ)^2+(∑ q : Fin M,‖B q‖)^2*K := by
      simp only [sum_add_distrib,←sum_mul,←mul_sum,pow_two]
    _ ≤ 3*energy B*(harmonic D:ℝ)^2+(∑ q : Fin M,‖B q‖)^2*K :=
      add_le_add_left (mul_le_mul_of_nonneg_right (near_energy B) (sq_nonneg (harmonic D:ℝ))) _
    _ = _ := by dsimp only [K]; ring

theorem refined_mean_square {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (N M D Y : ℕ), 0<D → 0<Y →
      ∀ (w : ℕ→ℂ) (B : Fin M→ℂ),
        (∀ d∈Icc 1 D, ‖w d‖≤1) → (∀ d∈Icc 1 D,w d≠0 → Squarefree d) →
        (∑ n : Fin N, ‖sieveSum D w B n-contribution (small D Y) (grouped D w) B n‖^2) ≤
        sieveBound N D*(harmonic D:ℝ)^4*
          (3*(harmonic D:ℝ)^2*energy B+
            (C*((M+2:ℕ):ℝ)^ε/(Y:ℝ))*(∑ q : Fin M,‖B q‖)^2) := by
  obtain ⟨C,hC,hB⟩ := bounded_alias_energy hε
  refine ⟨C,hC,?_⟩
  intro N M D Y hD hY w B hw hsf
  exact (explicit_pair_tail hD w B hw hsf).trans
    (mul_le_mul_of_nonneg_left (hB D Y M hY B) (mul_nonneg (Chen39FareyDispersion.sieveBound_nonneg N D) (by positivity)))

#print axioms cost_nonzero
#print axioms near_energy
#print axioms refined_mean_square

end

end Chen39FareyAliasEnergy

