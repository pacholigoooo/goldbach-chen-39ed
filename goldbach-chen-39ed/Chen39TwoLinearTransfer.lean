import Chen39ThreeFactorSquarefree
import Chen39CofactorP3HighSquarefree
import Chen39NonuniformCofactor

namespace Chen39TwoLinearTransfer

open Filter Finset ChenSquareSample
open ChenSquareSample.ChenMinor ChenSquareSample.BrunCut ChenSquareSample.RoughModel
open Chen39CofactorChenCore Chen39CofactorChenSquarefree Chen39CofactorP3HighSquarefree
open Chen39ThreeFactorSquarefree ChenNearRightProductSquarefree
open scoped Classical Topology
noncomputable section

def jointWeight (X q : ℕ) : ℝ :=
  1 - Chen39NonuniformCofactor.richertCost X (77/200) (q+6) / (4-1/(77/200)) -
    Chen39NonuniformCofactor.richertCost X (1/4) (q+2) / (11-1/(1/4))

theorem positive_weight_factors {X q : ℕ} (hX : 1 < X) (ht : q+6 ≤ X)
    (hs : Squarefree (q+6)) (hv : Squarefree (q+2)) (hw : 0 < jointWeight X q) :
    (q+6).primeFactorsList.length ≤ 3 ∧ (q+2).primeFactorsList.length ≤ 10 := by
  let t := Chen39NonuniformCofactor.richertCost X (77/200) (q+6)
  let v := Chen39NonuniformCofactor.richertCost X (1/4) (q+2)
  have hₜ : 0 ≤ t := sum_nonneg (fun _ _ => le_max_left ..)
  have hᵥ : 0 ≤ v := sum_nonneg (fun _ _ => le_max_left ..)
  have hct : ((q+6).primeFactorsList.length:ℝ) - 1/(77/200) ≤ t :=
    Chen39NonuniformCofactor.richert_cost_ge hX (by norm_num) ht hs
  have hcv : ((q+2).primeFactorsList.length:ℝ) - 1/(1/4:ℝ) ≤ v :=
    Chen39NonuniformCofactor.richert_cost_ge hX (by norm_num) (by omega) hv
  change 0 < 1-t/(4-1/(77/200))-v/(11-1/(1/4)) at hw
  norm_num at hw hct hcv
  have hlt : ((q+6).primeFactorsList.length:ℝ) < 4 := by linarith only [hw,hct,hᵥ]
  have hlv : ((q+2).primeFactorsList.length:ℝ) < 11 := by linarith only [hw,hcv,hₜ]
  exact ⟨Nat.le_of_lt_succ (by exact_mod_cast hlt),Nat.le_of_lt_succ (by exact_mod_cast hlv)⟩

/-- The two high lower weights can be signed. The third term charges the low
    upper/lower gap against the nonnegative product of the high upper weights. -/
theorem three_sieves_pointwise {a t v am ap tm tp vm vp : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (haL : am ≤ a) (haU : a ≤ ap) (htL : tm ≤ t) (htU : t ≤ tp) (hvL : vm ≤ v) (hvU : v ≤ vp) :
    ap*(tm*vp+tp*vm-tp*vp)-(ap-am)*tp*vp ≤ a*t*v := by
  have hpT := ht.trans htU
  have hpV := hv.trans hvU
  have hM : tm*vp+tp*vm-tp*vp ≤ t*v := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr htU) (sub_nonneg.mpr hvU),
      mul_nonneg (sub_nonneg.mpr htL) hpV,mul_nonneg (sub_nonneg.mpr hvL) hpT]
  have hBoth := mul_le_mul htU hvU hv hpT
  nlinarith only [mul_nonneg (ha.trans haU) (sub_nonneg.mpr hM),
    mul_nonneg (sub_nonneg.mpr haU) (sub_nonneg.mpr hBoth),
    mul_nonneg (sub_nonneg.mpr haL) (mul_nonneg hpT hpV)]

def right (X Z : ℕ) : Finset ℕ := (cofactorRight X Z).filter (fun q =>
  (q+2).primeFactorsList.length ≤ 10 ∧
  (∀ r : ℕ, r.Prime → r ∣ q+2 → (X:ℝ)^(7/500:ℝ) ≤ (r:ℝ)) ∧
  ∀ r : ℕ, r.Prime → r ∣ q+6 → (X:ℝ)^(19/200:ℝ) ≤ (r:ℝ))

def candidates (X T Z w : ℕ) : Finset ℕ :=
  (chenFiber X T w (right X Z)).filter (fun q => Squarefree (fullProduct T q))

theorem candidate_properties {X T Z w q : ℕ} (hq : q ∈ candidates X T Z w) :
    q ≤ T ∧ IsChen (T-q) ∧ (q+6).primeFactorsList.length ≤ 3 ∧
      (q+2).primeFactorsList.length ≤ 10 ∧ (q+8).primeFactorsList.length = 2 ∧
      Squarefree (fullProduct T q) ∧
      (∀ r : ℕ, r.Prime → r ∣ q+2 → (X:ℝ)^(7/500:ℝ) ≤ (r:ℝ)) ∧
      ∀ r : ℕ, r.Prime → r ∣ q+6 → (X:ℝ)^(19/200:ℝ) ≤ (r:ℝ) := by
  obtain ⟨hChen,hSq⟩ := mem_filter.mp hq
  obtain ⟨hRight,hRest⟩ := mem_filter.mp hChen
  obtain ⟨hBase,hTen,hV,hT⟩ := mem_filter.mp hRight
  have hq' : q ∈ fullSquarefreeChen X T Z w := mem_filter.mpr ⟨mem_filter.mpr ⟨hBase,hRest⟩,hSq⟩
  obtain ⟨hBound,hC,h3,_,h2,_⟩ := membership hq'
  exact ⟨hBound,hC,h3,hTen,h2,hSq,hV,hT⟩

theorem true_left_of_two_linear_supply {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hSupply : RelativeRoughSupply η hardTargets right) :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let Z := powerFloor X η
        let w := smallCut (3*scale X) Q
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)^(1-ρ) ∧ ∀ T ∈ hardTargets X, T ∉ E →
          c*(X:ℝ)/Real.log (X:ℝ)^6 ≤ ((candidates X T Z w).card:ℝ) := by
  obtain ⟨Q,c,ρ,hQ,hc,hρ,hρ',hData⟩ := squarefree_chen_fibers_of_relative_supply hη hη'
    (fun X Z => (filter_subset .. : right X Z ⊆ cofactorRight X Z)) hSupply
  obtain ⟨v,hv,hD⟩ := Chen39CofactorCommonDensity.commonDensity_inverse_log_lower
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  refine ⟨Q,c*v,ρ,hQ,mul_pos hc hv,hρ,hρ',?_⟩
  filter_upwards [hData,hLog,eventually_ge_atTop (2:ℕ)] with X hData hLog hX Z w
  obtain ⟨_,hw,E,hE,hG⟩ := hData
  have hZX : Z ≤ X := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega)) hη')
  refine ⟨E,hE,?_⟩
  intro T hT hTE
  calc
    _ = (c*(X:ℝ))*(v/Real.log (X:ℝ)^6) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hD X T w hX (hw.trans hZX) hLog) (by positivity)).trans (hG T hT hTE).1

#print axioms candidate_properties
#print axioms true_left_of_two_linear_supply
#print axioms positive_weight_factors
#print axioms three_sieves_pointwise

end
end Chen39TwoLinearTransfer
