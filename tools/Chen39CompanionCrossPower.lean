import Chen39CompanionCrossDeficit

/-! A strict power-saving large-values bound for the short-lag part of the
mixed true-witness deficit. -/

set_option autoImplicit false

namespace Chen39CompanionCrossPower

open Finset Filter
open Chen39CompanionJ2Carrier Chen39CompanionCrossDeficit
open ChenSquareSample.ChenMinor (powerFloor)
open scoped Classical Topology

noncomputable section

open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

/-- For every θ<ρ the contributions with |q₁-q₂|≤X^θ exceed the natural
product threshold at at most X^ρ targets. All candidate membership filters
are literal target-dependent finite sets. -/
theorem short_lag_power_saving {θ ρ c : ℝ} (hθ : 0≤θ) (hρ : θ<ρ) (hc : 0<c) :
    ∀ᶠ X : ℕ in atTop,
      ∀ (w₁ w₂ : ℕ) (T : Finset ℕ) (S₁ S₂ : ℕ→Finset ℕ),
        5≤w₁ → 5≤w₂ → T⊆range (2*X+1) →
        (∀ n∈T,S₁ n⊆range (X+1)) →
        (∀ n∈T,∀ q∈S₁ n,HardData w₁ q) → (∀ n∈T,∀ q∈S₂ n,HardData w₂ q) →
        let H := powerFloor X θ
        let U := c*(X:ℝ)^2/Real.log X^12
        (((T.filter (fun n => U≤crossAt w₁ w₂ S₁ S₂ (shortLag H) n)).card):ℝ) ≤ (X:ℝ)^ρ := by
  let M := 2*Real.log (5:ℝ)
  let C := 18*M^2
  have hM : 0<M := by dsimp [M]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [ChenPrescribedProgressions.log_power_le 12 (sub_pos.mpr hρ) (div_pos hc hC),
    eventually_ge_atTop (2:ℕ)] with X hLog hX w₁ w₂ T S₁ S₂ hw1 hw2 hT hR h1 h2 H U
  let L := Real.log (X:ℝ)
  let A := (X:ℝ)^θ
  let E := T.filter (fun n => U≤crossAt w₁ w₂ S₁ S₂ (shortLag H) n)
  have hX₁ : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hX₀ : (0:ℝ)<X := zero_lt_one.trans_le hX₁
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hA : 1≤A := Real.one_le_rpow hX₁ hθ
  have hU : 0<U := by dsimp only [U]; positivity
  have hH : (H:ℝ)≤A := Nat.floor_le (by positivity)
  have hTc : (T.card:ℝ)≤3*(X:ℝ) := by
    have h := (card_le_card hT).trans_eq (card_range _)
    exact (Nat.cast_le.mpr h).trans (by push_cast; linarith only [hX₁])
  have hProd := short_piece_large_values (H:=H) hw1 hw2 h1 h2 hR U
  have hA' : (E.card:ℝ)*U ≤ C*(X:ℝ)^2*A := by
    calc
      _ ≤ (T.card:ℝ)*((X:ℝ)+1)*(2*(H:ℝ)+1)*M^2 := hProd
      _ ≤ (3*(X:ℝ))*(2*(X:ℝ))*(3*A)*M^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul
          (mul_le_mul hTc (by linarith only [hX₁]) (by positivity) (by positivity))
          (by linarith only [hH,hA]) (by positivity) (by positivity)
      _ = _ := by dsimp only [C]; ring
  have hAbs : C*(X:ℝ)^2*A ≤ (X:ℝ)^ρ*U := by
    change _ ≤ (X:ℝ)^ρ*(c*(X:ℝ)^2/L^12)
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hL 12)).mpr
    calc
      _ ≤ C*(X:ℝ)^2*A*((c/C)*(X:ℝ)^(ρ-θ)) :=
        mul_le_mul_of_nonneg_left hLog (by positivity)
      _ = C*(c/C)*(X:ℝ)^2*((X:ℝ)^θ*(X:ℝ)^(ρ-θ)) := by dsimp only [A]; ring
      _ = _ := by
        rw [←Real.rpow_add hX₀,show θ+(ρ-θ)=ρ by ring]
        field_simp [hC.ne']
  exact le_of_mul_le_mul_right (hA'.trans hAbs) hU

theorem two_deficits_force_long {w₁ w₂ n H : ℕ} {S₁ S₂ : ℕ→Finset ℕ} {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b)
    (h1 : a≤JointDeficit w₁ (S₁ n)) (h2 : b≤JointDeficit w₂ (S₂ n))
    (hs : crossAt w₁ w₂ S₁ S₂ (shortLag H) n≤a*b/2) :
    a*b/2≤crossAt w₁ w₂ S₁ S₂ (fun p => ¬shortLag H p) n := by
  have h := mul_le_mul h1 h2 hb (ha.trans h1)
  have he := cross_partition w₁ w₂ n S₁ S₂ (shortLag H)
  linarith only [h,he,hs]

end

end Chen39CompanionCrossPower

#print axioms Chen39CompanionCrossPower.short_lag_power_saving
#print axioms Chen39CompanionCrossPower.two_deficits_force_long

