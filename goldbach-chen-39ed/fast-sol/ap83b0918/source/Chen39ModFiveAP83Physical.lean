import Chen39ModFiveAP83
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Chen39ModFiveAP83

open Filter Finset
open scoped Classical Topology
noncomputable section

private theorem modulus_five_eventually : ∀ᶠ N : ℕ in atTop,
    (5 : ℝ) * Real.log (N : ℝ) ^ 48 ≤ Real.sqrt N := by
  have h := (isLittleO_log_rpow_rpow_atTop 48 (by norm_num : (0 : ℝ) < 1/2)).def
    (by norm_num : (0 : ℝ) < 1/5)
  have hReal : ∀ᶠ t : ℝ in atTop, 5 * Real.log t ^ 48 ≤ Real.sqrt t := by
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht h1
    change ‖(Real.log t) ^ (48 : ℝ)‖ ≤ (1/5 : ℝ) * ‖t ^ (1/2 : ℝ)‖ at ht
    rw [show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg h1) _),
      Real.norm_of_nonneg (Real.sqrt_nonneg t)] at ht
    linarith
  exact tendsto_natCast_atTop_atTop.eventually hReal

private theorem physical_bounds {X : ℕ} (hX : 240 ≤ X) (i : Arm) :
    2 < uLower X ∧ uLower X ≤ uUpper X ∧
    X ≤ 2 * argument i (uLower X) ∧ argument i (uLower X) ≤ X ∧
    X ≤ 2 * argument i (uUpper X) ∧ argument i (uUpper X) ≤ X ∧
    uLower X ≤ X ∧ uUpper X ≤ X := by
  have hi := i.isLt
  unfold argument shift residue uLower uUpper
  omega

private theorem budget_le {X : ℕ} (hX : 240 ≤ X) (i : Arm) (E : ℕ) (hE : E ≤ X)
    (harg : X ≤ 2 * argument i E) :
    endpointBudget i E ≤ 16 * (X : ℝ) / Real.log (X : ℝ) ^ 4 := by
  have hN : 2 ≤ argument i E := by omega
  have hNX : X ≤ argument i E ^ 2 := harg.trans (by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ hN)
  have hNr : (1 : ℝ) < argument i E := by exact_mod_cast (show 1 < argument i E by omega)
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < X)
    (show (X : ℝ) ≤ (argument i E : ℝ) ^ (2 : ℕ) by exact_mod_cast hNX)
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hden := pow_le_pow_left₀
    (show 0 ≤ Real.log (X : ℝ) / 2 by positivity)
    (show Real.log (X : ℝ) / 2 ≤ Real.log (argument i E : ℝ) by linarith) 4
  have hm : ((E - shift i : ℕ) : ℝ) ≤ X := by exact_mod_cast (Nat.sub_le E _).trans hE
  unfold endpointBudget
  calc
    _ ≤ (X : ℝ) / Real.log (argument i E : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right hm (by positivity)
    _ ≤ (X : ℝ) / (Real.log (X : ℝ) / 2) ^ 4 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (pow_pos (div_pos (Real.log_pos hXr) (by norm_num)) _) hden
    _ = _ := by
      field_simp [(Real.log_pos hXr).ne']
      ring

theorem physical_minor_sup (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ i : Arm, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∈ commonMinor (uLower X) (uUpper X) →
      ‖spectrum i (uLower X) (uUpper X) t‖ ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ 4 := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 modulus_five_eventually
  obtain ⟨K,hK,N₀,h⟩ := modulus_five_window hGRH
  refine ⟨32*K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 240 (2 * max B N₀))] with X hX i t ht hm
  have hlarge : 240 ≤ X := (le_max_left _ _).trans hX
  have hsize : 2 * max B N₀ ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hL,hLU,haL,_,haU,_,hEL,hEU⟩ := physical_bounds hlarge i
  have hBL : B ≤ argument i (uLower X) := by have := le_max_left B N₀; omega
  have hBU : B ≤ argument i (uUpper X) := by have := le_max_left B N₀; omega
  have hNL : N₀ ≤ argument i (uLower X) := by have := le_max_right B N₀; omega
  have hNU : N₀ ≤ argument i (uUpper X) := by have := le_max_right B N₀; omega
  have hbound := h i _ _ hL hLU hNL hNU (hB _ hBL) (hB _ hBU) t ht hm
  refine hbound.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (budget_le hlarge i _ hEL haL) (budget_le hlarge i _ hEU haU)) hK.le).trans_eq ?_)
  ring

theorem physical_minor_sup_from_main :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ i : Arm, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∈ commonMinor (uLower X) (uUpper X) →
      ‖spectrum i (uLower X) (uUpper X) t‖ ≤ C * (X : ℝ) / Real.log (X : ℝ) ^ 4 :=
  physical_minor_sup LFunction_eq_zero_re

theorem physical_coefficient_energy {X : ℕ} (hX : 240 ≤ X) (i : Arm) :
    (∑ u ∈ range (uUpper X+1), ‖coefficient i (uLower X) (uUpper X) u‖ ^ 2)
      ≤ Real.log 4 * (X : ℝ) * Real.log (X : ℝ) := by
  obtain ⟨hL,_,_,_,_,hXU,_,_⟩ := physical_bounds hX i
  let s := (range (uUpper X+1)).filter
    (fun u => u ∈ Ioc (uLower X) (uUpper X) ∧ (argument i u).Prime)
  have hs (u : ℕ) (hu : u ∈ s) : 2 ≤ u ∧ u ≤ uUpper X ∧ (argument i u).Prime := by
    obtain ⟨_,huI,hp⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp huI
    exact ⟨by omega,h₂,hp⟩
  have hsX (u : ℕ) (hu : u ∈ s) : argument i u ≤ X := by
    have h := (hs u hu).2.1
    unfold argument at hXU ⊢
    omega
  have hI : (s.image (argument i)) ⊆ Nat.primesLE X := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact Nat.mem_primesLE.mpr ⟨hsX u hu,(hs u hu).2.2⟩
  have hinj : Set.InjOn (argument i) s := by
    intro u hu v hv huv
    have h₁ := (hs u hu).1
    have h₂ := (hs v hv).1
    have hi := i.isLt
    unfold argument shift at huv
    omega
  calc
    _ = ∑ u ∈ s, Real.log (argument i u : ℝ) ^ 2 := by
      unfold s
      rw [sum_filter]
      apply sum_congr rfl
      intro u _
      by_cases hu : u ∈ Ioc (uLower X) (uUpper X)
      · have hc : coefficient i (uLower X) (uUpper X) u =
            ((if (argument i u).Prime then Real.log (argument i u : ℝ) else 0 : ℝ) : ℂ) := by
          rw [coefficient, ite_eq_left hu]
          rfl
        rw [hc]
        by_cases hp : (argument i u).Prime
        · rw [ite_eq_left hp, ite_eq_left (And.intro hu hp), Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.2)]
          simp
      · simp [coefficient,hu]
    _ ≤ ∑ u ∈ s, Real.log (X : ℝ) * Real.log (argument i u : ℝ) := by
      apply sum_le_sum
      intro u hu
      have h₁ : 1 ≤ (argument i u : ℝ) := by exact_mod_cast (hs u hu).2.2.one_le
      have h₂ : (argument i u : ℝ) ≤ X := by exact_mod_cast hsX u hu
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) h₂) (Real.log_nonneg h₁)
    _ = Real.log (X : ℝ) * ∑ p ∈ s.image (argument i), Real.log (p : ℝ) := by
      rw [mul_sum, sum_image hinj]
    _ ≤ _ := by
      have hsum := sum_le_sum_of_subset_of_nonneg hI
        (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le :
          (1 : ℝ) ≤ p))
      rw [← Chebyshev.theta_eq_sum_primesLE_log] at hsum
      have htheta := hsum.trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X))
      exact (mul_le_mul_of_nonneg_left htheta (Real.log_natCast_nonneg X)).trans_eq (by ring)

#print axioms physical_minor_sup_from_main
#print axioms physical_coefficient_energy

end
end Chen39ModFiveAP83
