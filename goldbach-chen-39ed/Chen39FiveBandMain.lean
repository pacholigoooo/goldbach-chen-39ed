import Chen39FiveBandConstants
import Chen39CofactorP3Budget
import Chen39CofactorP3Mertens

/-! Uniform debit of the five marked prime intervals in the P₃ sieve. -/
namespace Chen39FiveBandMain

open Filter Finset Chen39CofactorP3Radii Chen39CofactorP3Budget Chen39CofactorP3Mertens
open Chen39CofactorP4Hybrid Chen39FiveBandConstants GoldbachRoughFifth
open scoped Classical Topology
noncomputable section

private def coeff (i : Fin 5) : ℝ := blockWeight i * (16 / (upperExp i:ℝ))
private def logRatio (i : Fin 5) := Real.log ((hiExp i:ℝ)/(loExp i:ℝ))

theorem coefficient_sum : ∑ i : Fin 5,coeff i ≤ 3 := by
  norm_num [Fin.sum_univ_succ,coeff,blockWeight,upperExp,loExp,Fin.val_succ]

theorem coefficient_log_sum : (∑ i : Fin 5,coeff i*logRatio i) = 2*fiveBandLoss := by
  norm_num [Fin.sum_univ_succ,coeff,logRatio,blockWeight,loExp,hiExp,upperExp,Fin.val_succ,fiveBandLoss]
  ring

theorem eventually_debit {B y : ℕ → ℕ} (hB : Tendsto B atTop atTop)
    (hy : ∀ᶠ X : ℕ in atTop,y X < B X ^ 6) :
    ∀ᶠ X : ℕ in atTop, markedMain (y X) (B X) ≤ (43/100)*bandDensity (y X) (lowerCut (B X)) := by
  let e : ℝ := 1/10000
  have he : 0<e := by norm_num [e]
  have hyPow {k : ℕ} (hk : 6≤k) : ∀ᶠ X : ℕ in atTop,y X<B X^k := by
    filter_upwards [hy,hB.eventually_ge_atTop 2] with X hy hX
    exact hy.trans_le (Nat.pow_le_pow_right (by omega) hk)
  have hRow (i : Fin 5) : ∀ᶠ X : ℕ in atTop,
      bandDensity (y X) (upperCut (B X) i) / bandDensity (y X) (lowerCut (B X)) ≤
        (16/(upperExp i:ℝ))*(1+e) ∧
      (∑ r ∈ marks (B X) i,progressionDensity r) ≤ logRatio i+e := by
    have h6 : 6≤upperExp i := by unfold upperExp; have := i.isLt; omega
    have h16 : 6≤loExp i := by unfold loExp; omega
    have h1 := eventually_power_band_upper (y:=y) (B:=B) (lo:=upperExp i) (hi:=16) hB
      (upper_exp_pos i) (upper_exp_lt_lower i).le he (hyPow h6)
    have h2 := eventually_power_band_upper (y:=y) (B:=B) (lo:=loExp i) (hi:=hiExp i) hB
      (by omega) (by unfold hiExp loExp; omega) he (hyPow h16)
    filter_upwards [h1,h2] with X h1 h2
    constructor
    · exact_mod_cast h1.1
    · change _ ≤ Real.log ((hiExp i:ℝ)/(loExp i:ℝ))+e
      refine le_trans (le_of_eq (sum_congr rfl ?_)) h2.2
      intro r hr
      exact progressionDensity_prime (mem_filter.mp hr).2
  have hRows := eventually_all.2 hRow
  filter_upwards [hRows] with X hRows
  let V := bandDensity (y X) (lowerCut (B X))
  have hV : 0<V := bandDensity_pos ..
  let term := fun i : Fin 5 => blockWeight i * bandDensity (y X) (upperCut (B X) i) *
    ∑ r ∈ marks (B X) i,progressionDensity r
  have hOne (i : Fin 5) : term i ≤ (coeff i*(1+e)*(logRatio i+e))*V := by
    obtain ⟨hProd,hRec⟩ := hRows i
    have hp := (div_le_iff₀ hV).mp hProd
    have hm : 0≤∑ r ∈ marks (B X) i,progressionDensity r := sum_nonneg (fun r hr => by
      have hp : r.Prime := (mem_filter.mp hr).2
      have hTwo : (2:ℝ)≤r := by exact_mod_cast hp.two_le
      rw [progressionDensity_prime hp]
      exact div_nonneg (by norm_num) (by linarith only [hTwo]))
    have hc : 0 ≤ 16/(upperExp i:ℝ) := by positivity
    have hP := mul_le_mul (mul_le_mul_of_nonneg_left hp (block_weight_bounds i).1) hRec hm
      (mul_nonneg (block_weight_bounds i).1 (mul_nonneg (mul_nonneg hc (by linarith)) hV.le))
    dsimp only [term,coeff]
    convert hP using 1
    ring
  have hSum : markedMain (y X) (B X) ≤ ((∑ i : Fin 5,coeff i*logRatio i) +
       (∑ i : Fin 5,coeff i)*e)*(1+e)*V := calc
    _ ≤ ∑ i : Fin 5,(coeff i*(1+e)*(logRatio i+e))*V := sum_le_sum (fun i _ => hOne i)
    _ = (∑ i : Fin 5,coeff i*(logRatio i+e))*(1+e)*V := by
      simp only [sum_mul]
      apply sum_congr rfl
      intro _ _
      ring
    _ = _ := by simp only [mul_add,sum_add_distrib,← sum_mul]
  rw [coefficient_log_sum] at hSum
  apply hSum.trans
  apply mul_le_mul_of_nonneg_right _ hV.le
  dsimp only [e]
  linarith only [five_band_margin,Real.log_two_lt_d9,coefficient_sum]

theorem main_gap {M V J : ℝ} (hM : 0≤M) (hV : 0≤V) (hJ : J≤43/100*V) :
    (3/100)*Real.exp Real.eulerMascheroniConstant*M*V ≤
      (2*Real.exp Real.eulerMascheroniConstant*Real.log 2/3-Real.exp Real.eulerMascheroniConstant/1000)*M*V -
      (Real.exp Real.eulerMascheroniConstant+Real.exp Real.eulerMascheroniConstant/1000)*M*J := by
  let A := Real.exp Real.eulerMascheroniConstant
  have hA : 0<A := Real.exp_pos _
  have hBase : (3/100:ℝ) ≤ 2*Real.log 2/3 - 1/1000 - (1+1/1000)*(43/100) := by
    linarith only [Real.log_two_gt_d9]
  have hb := mul_le_mul_of_nonneg_right hBase (mul_nonneg (mul_nonneg hA.le hM) hV)
  have hj := mul_le_mul_of_nonneg_left hJ (show 0≤(A+A/1000)*M by positivity)
  change (3/100)*A*M*V ≤ (2*A*Real.log 2/3 - A/1000)*M*V - (A+A/1000)*M*J
  linarith only [hb,hj]

theorem physical_main_gap (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℝ, 0≤M →
      let B := richertBase X
      let y := lowCut X K
      let V := bandDensity y (lowerCut B)
      let A := Real.exp Real.eulerMascheroniConstant
      (3/100)*A*M*V ≤ (2*A*Real.log 2/3-A/1000)*M*V - (A+A/1000)*M*markedMain y B := by
  have hy : ∀ᶠ X : ℕ in atTop,lowCut X K < richertBase X^6 := by
    filter_upwards [eventually_richert_radii K] with X hWin
    obtain ⟨hB,_,hy,_⟩ := hWin
    exact hy.trans_le (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0<richertBase X) (by decide : 1≤6))
  filter_upwards [eventually_debit richertBase_tendsto hy] with X hJ M hM
  exact main_gap hM (bandDensity_pos ..).le hJ

#print axioms coefficient_log_sum
#print axioms eventually_debit
#print axioms main_gap
#print axioms physical_main_gap

end
end Chen39FiveBandMain
