import Chen39ThreeFactorSquarefree
import Chen39CofactorPrimeBandsUniform

namespace Chen39SquareRootBand

open Finset Filter
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open QuantRowsToJoint39FourMoment QuantRowsToJoint39Assembly
open Chen39CofactorChenCore Chen39CofactorChenSquarefree Chen39CofactorPrimeBands
open scoped Classical Topology
noncomputable section

open private Chen39CofactorChenTransfer.scale_tends from Chen39CofactorChenTransfer
open private Chen39CofactorChenSquarefree.eventually_absorb from Chen39CofactorChenSquarefree
open private QuantRowsToJoint39Moment.density_nonneg_local from QuantRowsToJoint39Moment
open private Chen39CofactorPrimeBands.factor_band_upper Chen39CofactorPrimeBands.factor_band_lower
  Chen39CofactorPrimeBands.factor_band_card from Chen39CofactorPrimeBandsFinal

def avoids (X : ℕ) (d : ℝ) (q : ℕ) : Prop :=
  ¬ ∃ r ∈ factorBand X (1/2-d) (1/2+d), r ∣ q+6

private theorem band_roundoff {X w : ℕ} {a b : ℝ} (hX : 1 ≤ X)
    (hb : b ≤ 5/8) (hw : w ≤ powerFloor X (1/33024)) :
    ((factorBand X a b).card:ℝ) * (((w^(8*(256+2)) : ℕ):ℝ)^2) ≤ (X:ℝ)^(3/4:ℝ) := by
  have h₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hX
  have h₀ : (0:ℝ) < X := zero_lt_one.trans_le h₁
  have hCard : ((factorBand X a b).card:ℝ) ≤ (X:ℝ)^b :=
    (Nat.cast_le.mpr (Chen39CofactorPrimeBands.factor_band_card X a b)).trans (Nat.floor_le (by positivity))
  have hCut : (w:ℝ) ≤ (X:ℝ)^(1/33024:ℝ) := (Nat.cast_le.mpr hw).trans (Nat.floor_le (by positivity))
  have hPow : (((w^(8*(256+2)) : ℕ):ℝ)^2) ≤ (X:ℝ)^(1/8:ℝ) := calc
    _ = (w:ℝ)^4128 := by rw [Nat.cast_pow, ←pow_mul]
    _ ≤ ((X:ℝ)^(1/33024:ℝ))^4128 := pow_le_pow_left₀ (Nat.cast_nonneg w) hCut _
    _ = _ := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg X)]; norm_num
  calc
    _ ≤ (X:ℝ)^b*(X:ℝ)^(1/8:ℝ) := mul_le_mul hCard hPow (sq_nonneg _) (by positivity)
    _ ≤ _ := by rw [←Real.rpow_add h₀]; exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)

set_option exponentiation.threshold 4128 in
/-- This budget depends only on the sieve density and the allowed primes. It can
    be applied to a progression marking a divisor of any of the three right forms. -/
theorem eventually_budget {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/24 ∧ ∀ᶠ X : ℕ in atTop, ∀ T w : ℕ,
      w ≤ powerFloor X (1/33024) →
        let B := 3*scale X
        let P := factorBand X (1/2-d) (1/2+d)
        (∀ r ∈ P, r.Prime ∧ w < r ∧ 7 < r ∧ r ≤ B) ∧
        8*(B:ℝ)*density (rightRoots T) w*(∑ r ∈ P,1/(r:ℝ)) +
          (P.card:ℝ)*(((w^(8*(256+2)):ℕ):ℝ)^2) ≤ (c/2)*(X:ℝ)*density (rightRoots T) w := by
  obtain ⟨A,hA,hD⟩ := eventually_density_log
  let d : ℝ := min (1/24) (c/1024)
  let a : ℝ := 1/2-d
  let b : ℝ := 1/2+d
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd₁ : d ≤ 1/24 := min_le_left .. 
  have hd₂ : d ≤ c/1024 := min_le_right ..
  have ha : 1/4 ≤ a := by dsimp [a]; linarith
  have ha₀ : 0 < a := (by norm_num : (0:ℝ)<1/4).trans_le ha
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hb : b ≤ 5/8 := by dsimp [b]; linarith
  have hRec := eventually_factor_band_reciprocal ha₀ hab (div_pos hc (by norm_num : (0:ℝ)<128))
  have hCut := ((tendsto_rpow_atTop ha₀).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 8
  have hAbs := Chen39CofactorChenSquarefree.eventually_absorb (α:=1/4) (by norm_num) hA
    (div_pos hc (by norm_num : (0:ℝ)<2))
  refine ⟨d,hd,hd₁,?_⟩
  filter_upwards [Chen39CofactorChenTransfer.scale_tends.eventually hD,hRec,hCut,hAbs,
    eventually_ge_atTop (480:ℕ)] with X hD hRec hCut hAbs hX
  intro T w hwCap B P
  let V := density (rightRoots T) w
  have h₁ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hXB : X ≤ B := by dsimp [B,scale]; omega
  have hBX : B ≤ 2*X := by dsimp [B,scale]; omega
  have hUpper : powerFloor X b ≤ X := by
    unfold powerFloor
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₁ (hb.trans (by norm_num : (5:ℝ)/8 ≤ 1))
  have hwLow : w ≤ powerFloor X a := hwCap.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h₁
    ((by norm_num : (1:ℝ)/33024 ≤ 1/4).trans ha)))
  have hLowHigh : powerFloor X a ≤ powerFloor X b := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h₁ hab)
  have hwB := hwLow.trans (hLowHigh.trans (hUpper.trans hXB))
  have hV : 0 ≤ V := QuantRowsToJoint39Moment.density_nonneg_local _ _ (fun l hl => (rightRoots_local T l hl).2)
  have hFirst : (b-a)/a ≤ 8*d := (div_le_iff₀ ha₀).mpr (by
    have h := mul_le_mul_of_nonneg_right ha (show 0 ≤ 8*d by positivity)
    dsimp only [a,b] at *
    linarith)
  have hSum : (∑ r ∈ P, 1/(r:ℝ)) ≤ c/64 := by
    change (∑ r ∈ P, 1/(r:ℝ)) ≤ (b-a)/a+c/128 at hRec
    linarith only [hRec,hFirst,hd₂]
  have hMain : 8*(B:ℝ)*V*(∑ r ∈ P,1/(r:ℝ)) ≤ (c/4)*(X:ℝ)*V := calc
    _ ≤ 8*(B:ℝ)*V*(c/64) := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = (c/8)*(B:ℝ)*V := by ring
    _ ≤ (c/8)*(2*(X:ℝ))*V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hBX) (by positivity)) hV
    _ = _ := by ring
  have hRound1 : (X:ℝ)^(3/4:ℝ) ≤ (c/4)*(X:ℝ)*(A /Real.log (B:ℝ)^6) := by
    have hCoeff : (X:ℝ)^(3/4:ℝ) ≤ (64/(1/4:ℝ)+12)*(X:ℝ)^(1-1/4:ℝ) := by
      norm_num
      linarith only [Real.rpow_nonneg (Nat.cast_nonneg X) (3/4:ℝ)]
    simpa only [div_div,show (2:ℝ)*2=4 by norm_num] using hCoeff.trans hAbs
  have hRound := (band_roundoff (a:=a) (by omega : 1 ≤ X) hb hwCap).trans
    (hRound1.trans (mul_le_mul_of_nonneg_left (hD T w hwB) (by positivity)))
  have hPrimes (r : ℕ) (hr : r ∈ P) : r.Prime ∧ w < r ∧ 7 < r ∧ r ≤ B := by
    obtain ⟨hp,hU⟩ := Chen39CofactorPrimeBands.factor_band_upper hr
    have hL : powerFloor X a < r := Chen39CofactorPrimeBands.factor_band_lower hr
    have hEight : 8 ≤ powerFloor X a := Nat.le_floor (by exact_mod_cast hCut)
    exact ⟨hp,hwLow.trans_lt hL,by omega,hU.trans (hUpper.trans hXB)⟩
  exact ⟨hPrimes,(add_le_add hMain hRound).trans_eq (by dsimp [V]; ring)⟩

/-- Relative cost on any subset of the true-left, squarefree family. -/
theorem eventually_loss {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/24 ∧ ∀ᶠ X : ℕ in atTop, ∀ T Z w : ℕ, w ≤ Z →
      w ≤ powerFloor X (1/33024) → ∀ S : Finset ℕ, S ⊆ fullSquarefreeChen X T Z w →
        ((hitsBand S (factorBand X (1/2-d) (1/2+d))).card:ℝ) ≤
          (c/2)*(X:ℝ)*density (rightRoots T) w := by
  obtain ⟨d,hd,hd',hBudget⟩ := eventually_budget hc
  refine ⟨d,hd,hd',?_⟩
  filter_upwards [hBudget] with X hBudget T Z w hw hwCap S hS
  obtain ⟨hPrime,hB⟩ := hBudget T w hwCap
  exact (hits_band_upper (hS.trans (full_squarefree_subset_sifted hw
    (show 2*scale X ≤ 3*scale X by omega))) hPrime).trans hB

/-- Every composite surviving this deletion has an actual prime divisor below the
    sub-square-root cutoff. The assertion applies to each individual right endpoint. -/
theorem prime_iff_no_short {X q : ℕ} {d : ℝ} (hX : 1 ≤ X) (hd : 0 ≤ d)
    (ht : q+6 ≤ X) (hL : powerFloor X (1/2-d) < q+6) (hBand : avoids X d q) :
    (q+6).Prime ↔ ∀ r : ℕ, r.Prime → r ≤ powerFloor X (1/2-d) → ¬ r ∣ q+6 := by
  constructor
  · intro hp r hr hrL hrD
    rcases (Nat.dvd_prime hp).mp hrD with h | h
    · exact hr.ne_one h
    · omega
  · intro hNo
    by_contra hComp
    let r := (q+6).minFac
    have hr := Nat.minFac_prime (by omega : q+6≠1)
    have hrD : r ∣ q+6 := Nat.minFac_dvd _
    have hSq : r^2 ≤ X := (Nat.minFac_sq_le_self (by omega) hComp).trans ht
    have hRoot : (r:ℝ) ≤ Real.sqrt (X:ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hSq)
    rw [Real.sqrt_eq_rpow] at hRoot
    have hUpper : r ≤ powerFloor X (1/2+d) := Nat.le_floor (hRoot.trans
      (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hX) (by linarith)))
    have hLower : ¬ r ≤ powerFloor X (1/2-d) := fun h => hNo r hr h hrD
    exact hBand ⟨r,mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hUpper,hr⟩,
      fun h => hLower (Nat.mem_primesLE.mp h).1⟩,hrD⟩

#print axioms eventually_loss
#print axioms eventually_budget
#print axioms prime_iff_no_short

end
end Chen39SquareRootBand
