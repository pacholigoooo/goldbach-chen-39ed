import Chen39SemiprimeLowerWeight
import Chen39SemiprimeInventory

namespace Chen39SemiprimeLogMoment

open Finset Filter Chen39ScaledPrimeBands Chen39SwitchedPrimeInterval Chen39SemiprimeWeight
open Chen39SemiprimeLowerWeight Chen39SemiprimeInventory
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens
open private Chen39SemiprimeWeight.fiber from Chen39SemiprimeWeight
open scoped Topology Classical
noncomputable section

def firstMass (X : ℕ) (a b : ℝ) := ∑ p ∈ smaller X a b, Real.log p/p

def logMass (X : ℕ) (a b : ℝ) :=
  ∑ z ∈ inventory X a b, Real.log (z.1:ℝ)*Real.log (z.2:ℝ)

theorem first_mass_limit {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    Tendsto (fun X : ℕ => firstMass X a b/Real.log X) atTop (𝓝 (b-a)) := by
  obtain ⟨C,hC,hM⟩ := mertensFirst
  have hA := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (2:ℕ),hA.eventually_ge_atTop 2,
    hL.eventually_gt_atTop (2*C/ε)] with X hX hA hL
  have hx : (1:ℝ)<X := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  change (2:ℝ)≤(X:ℝ)^a at hA
  have horder := Real.rpow_le_rpow_of_exponent_le hx.le hab
  have hsub : primesUpTo ⌊(X:ℝ)^a⌋₊ ⊆ primesUpTo ⌊(X:ℝ)^b⌋₊ := by
    intro p hp
    obtain ⟨hpP,hpl⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨hpP,hpl.trans (Nat.floor_mono horder)⟩
  have he := sum_sdiff hsub (f:=fun p : ℕ => Real.log p/p)
  change firstMass X a b+_=_ at he
  have hlo := hM ((X:ℝ)^a) hA
  have hhi := hM ((X:ℝ)^b) (hA.trans horder)
  rw [Real.log_rpow hx₀] at hlo hhi
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hlo
  obtain ⟨hh₁,hh₂⟩ := abs_le.mp hhi
  change 2*C/ε < Real.log X at hL
  have herr := (div_lt_iff₀ hε).mp hL
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add]
  constructor
  · apply (lt_div_iff₀ hlog).mpr
    nlinarith only [he,hh₁,hl₂,herr]
  · apply (div_lt_iff₀ hlog).mpr
    nlinarith only [he,hh₂,hl₁,herr]

theorem weighted_sandwich {a b ε : ℝ} (hb : b<1) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop,
      ((1/24-ε)*(X:ℝ))*firstMass X a b ≤ logMass X a b ∧
      logMass X a b ≤ ((1/24+ε)*(X:ℝ))*firstMass X a b := by
  have hσ : 0<1-b := by linarith
  filter_upwards [factor_weight_lower hσ hε,factor_weight_upper hσ hε,
    eventually_ge_atTop (1:ℕ)] with X hlow hhigh hX
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  have points (r : ℕ) (hr : r∈smaller X a b) :
      0<r ∧ (X:ℝ)^(1-b)≤(X:ℝ)/r := by
    obtain ⟨hp,_,hup⟩ := (mem_between (Real.rpow_nonneg hx.le a) (Real.rpow_nonneg hx.le b)).mp hr
    refine ⟨hp.pos,(le_div_iff₀ (Nat.cast_pos.mpr hp.pos)).mpr ?_⟩
    calc _ ≤ (X:ℝ)^(1-b)*(X:ℝ)^b := mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [←Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  have hsum : logMass X a b =
      ∑ r ∈ smaller X a b,Real.log r*(∑ s ∈ lastPrimes X r, Real.log s) := by
    unfold logMass inventory pairsFrom
    rw [sum_filter,sum_product]
    apply sum_congr rfl
    intro r hr
    rw [←sum_filter,Chen39SemiprimeWeight.fiber (points r hr).1,mul_sum]
  rw [hsum,firstMass,mul_sum,mul_sum]
  constructor <;> apply sum_le_sum <;> intro r hr
  · exact (by ring : (1/24-ε)*(X:ℝ)*(Real.log r/r)=Real.log r*((1/24-ε)*X/r)).trans_le
      (mul_le_mul_of_nonneg_left (hlow r (points r hr).1 (points r hr).2) (Real.log_natCast_nonneg _))
  · exact (mul_le_mul_of_nonneg_left (hhigh r (points r hr).1 (points r hr).2)
      (Real.log_natCast_nonneg _)).trans_eq (by ring)

theorem mass_limit_of_sandwich {a b : ℝ} (ha : 0<a) (hab : a≤b) (mass : ℕ→ℝ)
    (hs : ∀ ε : ℝ, 0<ε → ∀ᶠ X : ℕ in atTop,
      ((1/24-ε)*(X:ℝ))*firstMass X a b ≤ mass X ∧
      mass X ≤ ((1/24+ε)*(X:ℝ))*firstMass X a b) :
    Tendsto (fun X : ℕ => mass X/((X:ℝ)*Real.log X)) atTop (𝓝 ((b-a)/24)) := by
  have hM := first_mass_limit ha hab
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let V := b-a
  have hV : 0≤V := sub_nonneg.mpr hab
  let δ := ε/(2*(V+1))
  have hδ : 0<δ := div_pos hε (by positivity)
  have hcut : δ*(V+1)=ε/2 := by dsimp [δ]; field_simp
  filter_upwards [hs δ hδ,
    Metric.tendsto_nhds.mp hM ε hε,Metric.tendsto_nhds.mp hM 1 one_pos,
    eventually_ge_atTop (2:ℕ)] with X h hnear hbound hX
  have hx : (1:ℝ)<X := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  let m := firstMass X a b/Real.log X
  let z := mass X/((X:ℝ)*Real.log X)
  have hnear' : |m-V|<ε := hnear
  have hMup : m ≤ V+1 := by
    have hh : |m-V|<1 := hbound
    linarith only [(abs_lt.mp hh).2]
  have hδm := (mul_le_mul_of_nonneg_left hMup hδ.le).trans_eq hcut
  have hbounds : (1/24-δ)*m≤z ∧ z≤(1/24+δ)*m := by
    dsimp only [m,z]
    constructor
    · apply (le_div_iff₀ (mul_pos hx₀ hL)).mpr
      convert h.1 using 1
      field_simp
    · apply (div_le_iff₀ (mul_pos hx₀ hL)).mpr
      convert h.2 using 1
      field_simp
  change |z-V/24|<ε
  obtain ⟨hl,hu⟩ := abs_lt.mp hnear'
  obtain ⟨hl',hu'⟩ := hbounds
  rw [abs_lt]
  constructor <;> nlinarith only [hl,hu,hl',hu',hδm,hε]

/-- The true two-prime physical inventory weighted by both factor logarithms
has the linear band constant. -/
theorem log_mass_limit {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1) :
    Tendsto (fun X : ℕ => logMass X a b/((X:ℝ)*Real.log X)) atTop (𝓝 ((b-a)/24)) :=
  mass_limit_of_sandwich ha hab _ (fun _ hε => weighted_sandwich hb hε)

#print axioms first_mass_limit
#print axioms log_mass_limit

end
end Chen39SemiprimeLogMoment
