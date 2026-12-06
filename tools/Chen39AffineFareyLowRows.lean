import Chen39FareyDivisors
import Chen39AffineFareyDetector

namespace Chen39AffineFareyLowRows

open Finset ArithmeticFunction OAI.LargePrimeGaps Chen39FareyGrid Chen39FareyDivisors
open Chen39FareyDispersion Chen39AffineFareyDetector Chen39AffineFareyRoots
open scoped Classical
noncomputable section

def rowPhase {M : ℕ} (d : ℕ) (B : Fin M→ℂ) (n : ℕ) (r : ℚ) : ℂ :=
  ((∑ u ∈ roots d,bvExp ((u:ℝ)*(r:ℝ)))*transform B r)*bvExp (-(n:ℝ)*(r:ℝ))

def congruenceMass {M : ℕ} (k : ℕ) (B : Fin M→ℂ) (n : ℕ) : ℂ :=
  ∑ q : Fin M,B q*∑ u ∈ roots k, if ((q:ℕ)+u) ≡ n [MOD k] then 1 else 0

/-- In the physical target interval this is precisely the divisibility
test of the two left forms, including on an arbitrary signed right weight. -/
theorem congruence_physical {M k n : ℕ} (hk : 0<k) (B : Fin M→ℂ)
    (hs : ∀ q, B q≠0 → (q:ℕ)≤n) :
    congruenceMass k B n =
      ∑ q : Fin M, B q * (if k∣poly (n-q) then 1 else 0) := by
  apply sum_congr rfl
  intro q _
  by_cases hz : B q=0
  · simp [hz]
  rw [physical_indicator hk (hs q hz)]

private theorem phase_expand {M d n : ℕ} (B : Fin M→ℂ) (r : ℚ) :
    rowPhase d B n r =
      ∑ q : Fin M, ∑ u ∈ roots d,B q*bvExp ((((q:ℕ):ℝ)+u-n)*(r:ℝ)) := by
  unfold rowPhase transform
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro u _
  rw [show (((q:ℕ):ℝ)+u-n)*(r:ℝ)=(u:ℝ)*(r:ℝ)+((q:ℕ):ℝ)*(r:ℝ)+(-(n:ℝ)*(r:ℝ)) by ring,
    bvExp_add,bvExp_add]
  ring

private theorem full_grid {M d h n : ℕ} (hh : 0<h) (B : Fin M→ℂ) :
    full (rowPhase d B n) h =
      (h:ℂ)*(∑ q : Fin M, B q*∑ u ∈ roots d, if ((q:ℕ)+u) ≡ n [MOD h] then 1 else 0) := by
  unfold full
  simp_rw [phase_expand]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro q _
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [←mul_sum,row_orthogonality hh]
  split <;> simp [mul_comm]

private theorem lifted_congruence {h e : ℕ} (hh : 0<h) (he : 0<e) (hc : h.Coprime e)
    (q n : ℕ) :
    (∑ u ∈ roots (h*e), if (q+u) ≡ n [MOD h] then (1:ℂ) else 0) =
      ((roots e).card:ℂ)*(∑ a ∈ roots h, if (q+a) ≡ n [MOD h] then 1 else 0) := by
  let f := fun t : ℕ => if (q+t) ≡ n [MOD h] then (1:ℂ) else 0
  have hf (u : ℕ) : f u=f (u%h) := by
    have h₁ := (Nat.mod_modEq u h).add_left q
    have hi : (q+u ≡ n [MOD h]) ↔ (q+u%h ≡ n [MOD h]) :=
      ⟨h₁.trans,fun hz => h₁.symm.trans hz⟩
    simp only [f,hi]
  exact (sum_congr rfl (fun u _ => hf u)).trans (sum_reduced hh he hc f)

theorem full_physical {M d h n : ℕ} (hd : Squarefree d) (hh : h∣d) (B : Fin M→ℂ) :
    full (rowPhase d B n) h =
      ((h:ℂ)*((roots (d/h)).card:ℂ))*congruenceMass h B n := by
  have hd₀ := Nat.pos_of_ne_zero hd.ne_zero
  have hh₀ := Nat.pos_of_dvd_of_pos hh hd₀
  have he := Nat.div_pos (Nat.le_of_dvd hd₀ hh) hh₀
  have heq := Nat.mul_div_cancel' hh
  have hc : h.Coprime (d/h) := Nat.coprime_of_squarefree_mul (heq.symm ▸ hd)
  have H (q : Fin M) := lifted_congruence hh₀ he hc (q:ℕ) n
  simp only [heq] at H
  rw [full_grid hh₀]
  simp_rw [H]
  unfold congruenceMass
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro q _
  ring

private theorem select_rows {M : ℕ} (D Y : ℕ) (w : ℕ→ℂ) (B : Fin M→ℂ) (n : ℕ) :
    contribution (small D Y) (grouped D w) B n =
      ∑ d ∈ Icc 1 D,(w d/(d:ℂ))*∑ r ∈ (grid d).filter (fun r => r.den≤Y),rowPhase d B n r := by
  unfold contribution grouped coefficient moduli
  simp only [sum_mul,sum_filter,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [←sum_filter]
  have hF : (small D Y).filter (fun r => r∈grid d) = (grid d).filter (fun r => r.den≤Y) := by
    ext r
    simp only [small,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨mem_biUnion.mpr ⟨d,hd,h.1⟩,h.2⟩,h.1⟩⟩
  rw [hF,mul_sum,sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases hr : r.den≤Y
  · simp only [hr,ite_true,rowPhase]
    ring
  · simp [hr]

/-- Exact real-space version of the low-denominator contribution.
The only right-hand statistics needed are the original same-point counts
modulo h≤Y, and all Möbius signs are retained. -/
theorem low_ap_identity {M : ℕ} (D Y : ℕ) (w : ℕ→ℂ) (B : Fin M→ℂ) (n : ℕ)
    (hsf : ∀ d∈Icc 1 D, w d≠0 → Squarefree d) :
    contribution (small D Y) (grouped D w) B n =
      ∑ d ∈ Icc 1 D, (w d/(d:ℂ))*∑ k ∈ d.divisors.filter (fun k => k≤Y),
        ∑ h ∈ k.divisors,(moebius (k/h):ℂ)*
          (((h:ℂ)*((roots (d/h)).card:ℂ))*congruenceMass h B n) := by
  rw [select_rows]
  apply sum_congr rfl
  intro d hd
  by_cases hz : w d=0
  · simp [hz]
  rw [truncate_grid (mem_Icc.mp hd).1]
  congr 1
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro h hh
  rw [full_physical (hsf d hd hz) ((Nat.mem_divisors.mp hh).1.trans
    (Nat.mem_divisors.mp (mem_filter.mp hk).1).1)]

#print axioms congruence_physical
#print axioms low_ap_identity

end
end Chen39AffineFareyLowRows
