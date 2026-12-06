import Chen39CompanionCrossSieve
import Chen39CompanionJ2Support
import Chen39NextPositiveSieve

/-! Quantitative finite capacity of the genuine right cofactor moments,
using the unconditional upper sieve on the two left forms. -/

set_option autoImplicit false

namespace Chen39CompanionMassCapacity

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.ChenMinor (powerFloor)
open Chen39CompanionCrossSieve Chen39CompanionJ2Carrier Chen39CompanionJ2Support
open scoped Classical Topology

noncomputable section

open private Chen39NextPositive.twinRoots Chen39NextPositive.twin_roots_admissible
  Chen39NextPositive.twin_density_le from Chen39NextPositiveSieve
open private ChenSquareSample.RoughModel.interval_upper_zero ChenSquareSample.RoughModel.primes_eq
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

def cleanLeft (z X : ℕ) : Finset ℕ :=
  (Icc 0 (2*X)).filter fun p => Clean z p ∧ Clean z (p+2)

def affineRights (R : Finset ℕ) : Finset ℕ :=
  R.filter fun q => q.Prime ∧ 5∣q+8 ∧ (q+2).primeFactorsList.length≤2 ∧ ((q+8)/5).Prime

/-- Fixed-power roughness on the left gives the two logarithms uniformly
over the right endpoint and over every choice of wheel or right window. -/
theorem eventual_left_capacity {σ : ℝ} (hσ : 0<σ) (hσ' : σ≤1/5000) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ X : ℕ in atTop,
      ((cleanLeft (powerFloor X σ) X).card:ℝ)≤C*(X:ℝ)/Real.log X^2 := by
  let C := 24/σ^2+1
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  have hPow := ((tendsto_rpow_atTop hσ).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2:ℝ)
  filter_upwards [hPow,ChenPrescribedProgressions.log_power_le 2 (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<1),eventually_ge_atTop (2:ℕ)] with X hPow hLog hX
  let z := powerFloor X σ
  let L := Real.log (X:ℝ)
  have hReal : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hXp : (0:ℝ)<X := zero_lt_one.trans_le hReal
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hz : 2≤z := Nat.le_floor hPow
  have hS : cleanLeft z X⊆sifted Chen39NextPositive.twinRoots z 0 (2*X) := by
    intro n hn
    obtain ⟨hI,hP,hP₂⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hI,?_⟩
    intro p hp hbad
    rw [ChenSquareSample.RoughModel.primes_eq] at hp
    simp only [Chen39NextPositive.twinRoots,mem_insert,mem_singleton] at hbad
    rcases hbad with h|h
    · exact hP p hp ((ZMod.natCast_eq_zero_iff n p).mp h)
    · have he : ((n+2:ℕ):ZMod p)=0 := by rw [Nat.cast_add,h]; push_cast; ring
      exact hP₂ p hp ((ZMod.natCast_eq_zero_iff _ _).mp he)
  have hC₀ : ((cleanLeft z X).card:ℝ)≤((sifted Chen39NextPositive.twinRoots z 0 (2*X)).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card hS)
  have hC := hC₀.trans
    (ChenSquareSample.RoughModel.interval_upper_zero Chen39NextPositive.twinRoots z (2*X)
      Chen39NextPositive.twin_roots_admissible)
  have hFloor : (X:ℝ)^σ<(z:ℝ)+1 := Nat.lt_floor_add_one _
  have hLower : σ*L≤Real.log ((z:ℝ)+1) := by
    have hOrder := Real.log_le_log (show 0<(X:ℝ)^σ by positivity) hFloor.le
    simpa only [Real.log_rpow hXp,L,mul_comm] using hOrder
  have hTwin : density Chen39NextPositive.twinRoots z ≤ 2/(Real.log ((z:ℝ)+1))^2 := by
    exact Chen39NextPositive.twin_density_le (w:=z) hz
  have hDen : density Chen39NextPositive.twinRoots z ≤ 2/(σ*L)^2 :=
    hTwin.trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos (mul_pos hσ hL) 2)
        (pow_le_pow_left₀ (mul_nonneg hσ.le hL.le) hLower 2))
  have hErr : (((z^(8*(128+2)):ℕ):ℝ)^2)≤(X:ℝ)^(1/2:ℝ) := by
    rw [Nat.cast_pow,←pow_mul]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg z) (Nat.floor_le (Real.rpow_nonneg hXp.le σ)) _).trans ?_
    rw [←Real.rpow_mul_natCast hXp.le]
    apply Real.rpow_le_rpow_of_exponent_le hReal
    norm_num
    linarith only [hσ']
  have hAbsorb : (X:ℝ)^(1/2:ℝ)≤(X:ℝ)/L^2 := by
    apply (le_div_iff₀ (pow_pos hL _)).mpr
    calc
      _ ≤ (X:ℝ)^(1/2:ℝ)*(X:ℝ)^(1/2:ℝ) := by
        simpa only [one_mul,L] using mul_le_mul_of_nonneg_left hLog
          (Real.rpow_nonneg hXp.le (1/2:ℝ))
      _ = _ := by rw [←Real.rpow_add hXp,show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  calc
    _ ≤ _ := hC
    _ ≤ 4*(3*(X:ℝ))*(2/(σ*L)^2)+(X:ℝ)/L^2 := by
      apply add_le_add _ (hErr.trans hAbsorb)
      exact mul_le_mul (by push_cast; linarith only [hReal]) hDen
        (prod_nonneg (fun p hp => by linarith only
          [(Chen39NextPositive.twin_roots_admissible p (Nat.prime_of_mem_primesLE hp)).2]))
        (by positivity)
    _ = _ := by dsimp only [C]; change _ = _/L^2; field_simp [hσ.ne',hL.ne']; ring

/-- Hyperbola incidence identity with the right filter already true.
Allowing several physical pools changes only the ambient finite set. -/
theorem total_hard_moment_le_capacity {T R P : Finset ℕ} {S : ℕ→Finset ℕ}
    (hS : ∀ n∈T,S n⊆R)
    (hData : ∀ n∈T,∀q∈S n,2<q ∧ q.Prime ∧ 5∣q+8 ∧ Squarefree (q+2) ∧ Squarefree (q+8))
    (hLeft : ∀ n∈T,∀q∈S n,q≤n ∧ n-q∈P) :
    ∑ n ∈ T,FullJoint (S n) ≤ (2*Real.log 5)*(P.card:ℝ)*(affineRights R).card := by
  let A := affineRights R
  let G (n : ℕ) := hardCompanions (S n)
  have hSub (n : ℕ) (hn : n∈T) : G n⊆A := by
    intro q hq
    obtain ⟨hq,hV,hU⟩ := mem_filter.mp hq
    obtain ⟨_,hP,hF,_,_⟩ := hData n hn q hq
    exact mem_filter.mpr ⟨hS n hn hq,hP,hF,hV,hU⟩
  have hCol (q : ℕ) : (T.filter (fun n => q∈G n)).card≤P.card := by
    apply card_le_card_of_injOn (fun n => n-q)
    · intro n hn
      obtain ⟨hn,hq⟩ := mem_filter.mp (mem_coe.mp hn)
      exact (hLeft n hn q (mem_filter.mp hq).1).2
    · intro n hn m hm he
      obtain ⟨hn,hqn⟩ := mem_filter.mp (mem_coe.mp hn)
      obtain ⟨hm,hqm⟩ := mem_filter.mp (mem_coe.mp hm)
      have h₁ := (hLeft n hn q (mem_filter.mp hqn).1).1
      have h₂ := (hLeft m hm q (mem_filter.mp hqm).1).1
      change n-q=m-q at he
      omega
  have hCounting : ∑ n ∈ T,(G n).card = ∑ q ∈ A,(T.filter (fun n => q∈G n)).card := by
    calc
      _ = ∑ n ∈ T,∑ q ∈ A,if q∈G n then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro n hn
        rw [←sum_filter]
        have hEq : A.filter (fun q => q∈G n) = G n := by
          ext q
          exact ⟨fun hq => (mem_filter.mp hq).2,fun hq => mem_filter.mpr ⟨hSub n hn hq,hq⟩⟩
        simp [hEq]
      _ = ∑ q ∈ A,∑ n ∈ T,if q∈G n then (1:ℕ) else 0 := sum_comm
      _ = _ := by simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  have hCap : ∑ n ∈ T,(G n).card ≤ A.card*P.card := calc
    _ = _ := hCounting
    _ ≤ ∑ _q ∈ A,P.card := sum_le_sum (fun q _ => hCol q)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  have hK : 0≤2*Real.log (5:ℝ) := by positivity
  calc
    _ ≤ ∑ n ∈ T,(2*Real.log 5)*((G n).card:ℝ) := by
      apply sum_le_sum
      intro n hn
      exact hard_full_joint_le_true_count _ (fun q hq => by
        obtain ⟨hl,_,hf,hv,hu⟩ := hData n hn q hq
        exact ⟨hl,hf,hv,hu⟩)
    _ = (2*Real.log 5)*(∑ n ∈ T,(G n).card:ℝ) := by rw [mul_sum]
    _ ≤ (2*Real.log 5)*((A.card:ℝ)*(P.card:ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hCap) hK
    _ = _ := by ring

/-- At the natural complete-moment threshold, covering a positive density
of hard targets requires at least X/log⁴ X different genuine right points. -/
theorem many_complete_moments_force_affine_supply {σ a b : ℝ}
    (hσ : 0<σ) (hσ' : σ≤1/5000) (ha : 0<a) (hb : 0<b) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ X : ℕ in atTop,∀ (T R : Finset ℕ) (S : ℕ→Finset ℕ),
      T⊆Icc 0 (2*X) → a*(X:ℝ)≤T.card →
      (∀ n∈T,S n⊆R) →
      (∀ n∈T,∀q∈S n,2<q ∧ q.Prime ∧ 5∣q+8 ∧ Squarefree (q+2) ∧ Squarefree (q+8)) →
      (∀ n∈T,∀q∈S n,LeftCleanAt (powerFloor X σ) n q) →
      (∀ n∈T,b*(X:ℝ)/Real.log X^6≤FullJoint (S n)) →
      c*(X:ℝ)/Real.log X^4≤(affineRights R).card := by
  obtain ⟨C,hC,hCap⟩ := eventual_left_capacity hσ hσ'
  let k := 2*Real.log (5:ℝ)
  have hk : 0<k := by dsimp only [k]; positivity
  let c := a*b/(k*C)
  refine ⟨c,by dsimp only [c]; positivity,?_⟩
  filter_upwards [hCap,eventually_ge_atTop (2:ℕ)] with X hCap hX T R S hI hT hS hData hLeft hMoment
  let P := cleanLeft (powerFloor X σ) X
  let L := Real.log (X:ℝ)
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hXp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hIncl (n : ℕ) (hn : n∈T) (q : ℕ) (hq : q∈S n) : q≤n ∧ n-q∈P := by
    obtain ⟨hQ,hP,hP₂⟩ := hLeft n hn q hq
    have hN := (mem_Icc.mp (hI hn)).2
    exact ⟨hQ,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,hP,hP₂⟩⟩
  have hLower : (a*(X:ℝ))*(b*(X:ℝ)/L^6) ≤ ∑ n ∈ T,FullJoint (S n) := calc
    _ ≤ (T.card:ℝ)*(b*(X:ℝ)/L^6) := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = ∑ _n ∈ T,b*(X:ℝ)/L^6 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hMoment
  have hUpper : ∑ n ∈ T,FullJoint (S n) ≤
      (k*(C*(X:ℝ)/L^2))*((affineRights R).card:ℝ) :=
    (total_hard_moment_le_capacity hS hData hIncl).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCap hk.le) (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ (show 0<k*(C*(X:ℝ)/L^2) by positivity)
  change (c*(X:ℝ)/L^4)*(k*(C*(X:ℝ)/L^2)) ≤ _
  calc
    _ = (a*(X:ℝ))*(b*(X:ℝ)/L^6) := by
      dsimp only [c]
      field_simp [hk.ne',hC.ne',hL.ne']
    _ ≤ (k*(C*(X:ℝ)/L^2))*((affineRights R).card:ℝ) := hLower.trans hUpper
    _ = _ := mul_comm ..

end

end Chen39CompanionMassCapacity

#print axioms Chen39CompanionMassCapacity.eventual_left_capacity
#print axioms Chen39CompanionMassCapacity.total_hard_moment_le_capacity
#print axioms Chen39CompanionMassCapacity.many_complete_moments_force_affine_supply
