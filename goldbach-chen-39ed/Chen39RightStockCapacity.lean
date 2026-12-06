import Chen39CofactorChenCore
import Chen39CofactorCommonDensity
import Chen39RightProjection

/-! Extract the size of one fixed right inventory from the physical rough
fibers used in the 39ed transfer. The target and right sets may depend on X. -/

namespace Chen39RightStockCapacity

open Finset Filter Chen39CofactorChenCore ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor (powerFloor)
open scoped Classical Topology
open private Chen39RightProjection.left_upper from Chen39RightProjection
noncomputable section

def roughLefts (X Z : ℕ) : Finset ℕ :=
  (Ioc (scale X) (2 * scale X)).filter fun p => Clean Z p ∧ Clean Z (p + 2)

theorem incidence_bound (X Z : ℕ) (targets right : Finset ℕ) :
    ∑ n ∈ targets, (roughFiber X n Z right).card ≤ right.card * (roughLefts X Z).card := by
  rw [← card_sigma, ← card_product]
  apply card_le_card_of_injOn (fun pair : (n : ℕ) × ℕ => (pair.2, pair.1 - pair.2))
  · rintro ⟨n, q⟩ h
    obtain ⟨hq, _, hw, h₀, h₂⟩ := mem_filter.mp (mem_sigma.mp h).2
    exact mem_product.mpr ⟨hq, mem_filter.mpr ⟨hw, h₀, h₂⟩⟩
  · rintro ⟨n, q⟩ hn ⟨m, r⟩ hm he
    obtain ⟨hqr, hp⟩ := Prod.mk.inj he
    change q = r at hqr
    change n - q = m - r at hp
    have hqn := (mem_filter.mp (mem_sigma.mp hn).2).2.1
    have hrm := (mem_filter.mp (mem_sigma.mp hm).2).2.1
    change q ≤ n at hqn
    change r ≤ m at hrm
    subst r
    have hnm : n = m := by omega
    subst m
    rfl

theorem row_lower_to_stock {X Z : ℕ} {targets right : Finset ℕ} {A B : ℝ}
    (rows : ∀ n ∈ targets, A ≤ ((roughFiber X n Z right).card : ℝ))
    (left : ((roughLefts X Z).card : ℝ) ≤ B) :
    (targets.card : ℝ) * A ≤ (right.card : ℝ) * B := by
  calc
    _ = ∑ _n ∈ targets, A := by simp [nsmul_eq_mul]
    _ ≤ ∑ n ∈ targets, ((roughFiber X n Z right).card : ℝ) := sum_le_sum rows
    _ ≤ (right.card : ℝ) * ((roughLefts X Z).card : ℝ) := by
      exact_mod_cast incidence_bound X Z targets right
    _ ≤ _ := mul_le_mul_of_nonneg_left left (Nat.cast_nonneg _)

/-- Set L = log X. A positive proportion of physical targets, each admitting
at least c X/L^6 rough witnesses, and an O(X/L²) bound on the common left
window give an explicit right-stock lower bound of order X/L⁴. -/
theorem log_four_stock {X Z : ℕ} {targets right : Finset ℕ} {L a c K : ℝ}
    (hX : 0 < X) (hL : 0 < L) (hc : 0 ≤ c) (hK : 0 < K)
    (size : a * (X : ℝ) ≤ (targets.card : ℝ))
    (rows : ∀ n ∈ targets, c * (X : ℝ) / L^6 ≤ ((roughFiber X n Z right).card : ℝ))
    (left : ((roughLefts X Z).card : ℝ) ≤ K * (X : ℝ) / L^2) :
    (a*c/K) * (X : ℝ) / L^4 ≤ (right.card : ℝ) := by
  have hcap : 0 < K * (X : ℝ) / L^2 := by positivity
  apply le_of_mul_le_mul_right _ hcap
  calc
    _ = a * (X : ℝ) * (c * (X : ℝ) / L^6) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right size (show 0 ≤ c * (X : ℝ) / L^6 by positivity)
    _ ≤ _ := row_lower_to_stock rows left

/-- Uniformly over all changing target and right sets, the existing
two-root upper sieve supplies the left capacity at a fixed positive power. -/
theorem power_rows_stock {κ a c : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ targets right : Finset ℕ,
      a * (X : ℝ) ≤ (targets.card : ℝ) →
      (∀ n ∈ targets, c * (X : ℝ) / (1 + Real.log X)^6 ≤
        ((roughFiber X n (powerFloor X κ) right).card : ℝ)) →
      b * (X : ℝ) / (1 + Real.log X)^4 ≤ (right.card : ℝ) := by
  obtain ⟨K, hK, hUpper⟩ := Chen39RightProjection.left_upper hκ
  refine ⟨a*c/K, by positivity, ?_⟩
  filter_upwards [hUpper, eventually_ge_atTop (1 : ℕ)] with X hXupper hX
  have hLog := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hX)
  have hL : 0 < 1 + Real.log X := by linarith
  intro targets right hSize hRows
  apply log_four_stock (by omega) hL hc.le hK hSize hRows
  apply (le_div_iff₀ (pow_pos hL 2)).2
  exact hXupper

/-- The right-hand inventory in the project's actual relative-supply
hypothesis has order at least X/(1+log X)^4 on any positive-density
target row. No right distribution is assumed in this implication. -/
theorem stock_of_relative_supply {κ a : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (ha : 0 < a)
    {targets : ℕ → Finset ℕ} {right : ℕ → ℕ → Finset ℕ}
    (hRows : ∀ᶠ X : ℕ in atTop, a * (X : ℝ) ≤ ((targets X).card : ℝ))
    (hSupply : RelativeRoughSupply κ targets right) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop,
      b * (X : ℝ) / (1 + Real.log X)^4 ≤ ((right X (powerFloor X κ)).card : ℝ) := by
  obtain ⟨u, hu, hSup⟩ := hSupply
  obtain ⟨v, hv, hDensity⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  obtain ⟨b, hb, hStock⟩ := power_rows_stock hκ ha (mul_pos hu hv)
  have hLogGrow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨b, hb, ?_⟩
  filter_upwards [hStock, hRows, hSup, eventually_ge_atTop (2 : ℕ),
    hLogGrow.eventually_ge_atTop 1] with X hstock hrows hs hX hLog
  have hLog₁ : 1 ≤ Real.log (X : ℝ) := hLog
  have hLog₀ : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le hLog₁
  have hCut : powerFloor X κ ≤ X := calc
    _ ≤ ⌊(X : ℝ)^(1 : ℝ)⌋₊ := Nat.floor_le_floor
      (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega)) hκ₁)
    _ = X := by simp
  apply hstock _ _ hrows
  intro n hn
  have hd := hDensity X n (powerFloor X κ) hX hCut hLog₁
  calc
    (u*v)*(X : ℝ)/(1 + Real.log X)^6 ≤ (u*v)*(X : ℝ)/(Real.log X)^6 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hLog₀ 6)
        (pow_le_pow_left₀ hLog₀.le (by linarith) 6)
    _ = (u * (X : ℝ)) * (v / (Real.log X)^6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ u * (X : ℝ))
    _ ≤ _ := hs n hn

#print axioms incidence_bound
#print axioms row_lower_to_stock
#print axioms log_four_stock
#print axioms power_rows_stock
#print axioms stock_of_relative_supply

end
end Chen39RightStockCapacity
