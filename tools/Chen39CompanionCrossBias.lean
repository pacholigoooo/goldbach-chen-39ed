import Chen39CompanionCrossDeficit
import Chen39HardCentralCount

/-! A deterministic term in the raw short-minus-full companion deficit.
The term is positive even when the two desired companions are prime.
-/

set_option autoImplicit false

namespace Chen39CompanionCrossBias

open Finset Filter ArithmeticFunction ChenSquareSample
open Chen39CompanionCrossDeficit Chen39CompanionJ2Moment Chen39CompanionJ2Carrier
open Chen39PrimeQEarlyBandTransfer Chen39PrimeQForwardTransfer Chen39PrimeQWholeWindow
open Chen39HardCentralCount
open ChenSquareSample.ChenMinor (powerFloor)
open ChenSquareSample.BrunCut (Clean)
open ChenAllResidueRows (stripFive)
open Chen39TrueChenShiftTransfer (rightWheel)
open ChenNearRightProductSquarefree (fullProduct)
open scoped Classical Topology

noncomputable section

open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

def forcedFiveBias (q : ℕ) : ℝ :=
  Real.log q * (Real.log 5)^2/Real.log (q+8:ℕ)^2

theorem forced_five_bias_le_point_deficit {w q : ℕ} (hw : 5≤w) (h : HardData w q) :
    forcedFiveBias q≤pointDeficit w q := by
  obtain ⟨hq,h5,hvS,huS,hv,hu⟩ := h
  have hu' : Clean w ((q+8)/5) := by simpa only [stripFive,ite_eq_left h5] using hu
  have hD := forced_five_exact_deficit hw (by omega) h5 huS hu'
  dsimp only at hD
  have hTerm (u : ℕ) : 0 ≤ 2*Real.log 5*(Real.log (u:ℝ)-vonMangoldt u) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr vonMangoldt_le_log)
  have hLess : (Real.log 5)^2/Real.log (q+8:ℕ)^2 ≤ j2Short w (q+8) - j2 (q+8) := by
    rw [hD]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (hTerm _)) (sq_nonneg _)
  have hPoint : j2Short w (q+8) - j2 (q+8) ≤
      j2Short w (q+8) - j2 (q+2)*j2 (q+8) := by
    apply sub_le_sub_left
    exact mul_le_of_le_one_left (j2_nonneg _) (j2_le_one (by omega) hvS)
  rw [pointDeficit,j2_short_of_clean (by omega) (by omega) hv,one_mul,forcedFiveBias,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hLess.trans hPoint) (Real.log_natCast_nonneg _)

/-- After removing this exact deterministic bias, the only remaining
right term is the missing genuine companion factor on the same q. -/
theorem corrected_deficit_identity {w q : ℕ} (hw : 5≤w) (h : HardData w q) :
    let u := (q+8)/5
    pointDeficit w q-forcedFiveBias q =
      (2*Real.log 5*Real.log (q:ℝ))/Real.log (q+8:ℕ)^2 *
        (Real.log (u:ℝ)-j2 (q+2)*vonMangoldt u) := by
  intro u
  obtain ⟨hq,h5,_,huS,hv,hu⟩ := h
  have hu' : Clean w u := by simpa only [stripFive,ite_eq_left h5,u] using hu
  have hu₀ : 0<u := by dsimp only [u]; omega
  have he : 5*u=q+8 := Nat.mul_div_cancel' h5
  have hShort := j2_short_of_forced_five hw hu₀ hu'
  rw [he] at hShort
  have hLog : Real.log (q+8:ℕ)=Real.log 5+Real.log (u:ℝ) := by
    rw [←he,Nat.cast_mul,Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hu₀.ne')]
    norm_num
  have hB : Real.log (q+8:ℕ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1<q+8 by omega))).ne'
  rw [pointDeficit,forcedFiveBias,j2_short_of_clean (by omega) (by omega) hv,one_mul,hShort,
    j2_of_forced_five (by omega) h5 huS]
  change _ = _ * (Real.log (u:ℝ)-j2 (q+2)*vonMangoldt u)
  field_simp [hB]
  rw [hLog]
  ring


/-- The deterministic-bias-free reference main weight at a forced-five point. -/
def hardMain (q : ℕ) : ℝ :=
  (2*Real.log 5*Real.log (q:ℝ))/Real.log (q+8:ℕ)^2 * Real.log (((q+8)/5:ℕ):ℝ)

theorem hardMain_nonneg (q : ℕ) : 0≤hardMain q := by
  unfold hardMain
  exact mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) (Real.log_natCast_nonneg _)

/-- On the actual hard pool, squarefreeness removes prime powers from the
cofactor test. The two disjoint losses are a composite cofactor or loss
from the companion J₂ on genuine prime cofactors. -/
theorem corrected_deficit_split {w q : ℕ} (hw : 5≤w) (h : HardData w q) :
    pointDeficit w q-forcedFiveBias q =
      (if ((q+8)/5).Prime then hardMain q*(1-j2 (q+2)) else hardMain q) := by
  have ⟨hq,hF,_,hU,_,_⟩ := h
  let u := (q+8)/5
  have he : 5*u=q+8 := Nat.mul_div_cancel' hF
  have hS : Squarefree u := (show Squarefree (5*u) from he ▸ hU).of_mul_right
  rw [corrected_deficit_identity hw h]
  change _ = if u.Prime then _ else _
  by_cases hp : u.Prime
  · rw [ite_eq_left hp,vonMangoldt_apply_prime hp,hardMain]
    change _ = (_ * Real.log (u:ℝ))*_
    ring
  · have hp' : ¬IsPrimePow u := fun hh => hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hS,hh⟩)
    rw [ite_eq_right hp,vonMangoldt_eq_zero_iff.mpr hp',mul_zero,sub_zero]
    rfl

theorem full_hard_moment_atom {w q : ℕ} (h : HardData w q) :
    Real.log q*j2 (q+2)*j2 (q+8) =
      (if ((q+8)/5).Prime then hardMain q*j2 (q+2) else 0) := by
  have ⟨hq,hF,_,hU,_,_⟩ := h
  let u := (q+8)/5
  have he : 5*u=q+8 := Nat.mul_div_cancel' hF
  have hS : Squarefree u := (show Squarefree (5*u) from he ▸ hU).of_mul_right
  rw [j2_of_forced_five (by omega) hF hU]
  change _ = if u.Prime then _ else _
  by_cases hp : u.Prime
  · rw [ite_eq_left hp,vonMangoldt_apply_prime hp,hardMain]
    change _ = (_*Real.log (u:ℝ))*_
    ring
  · have hp' : ¬IsPrimePow u := fun hh => hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hS,hh⟩)
    have hv0 : vonMangoldt ((q+8)/5)=0 := vonMangoldt_eq_zero_iff.mpr hp'
    simp only [ite_eq_right hp,hv0,mul_zero,zero_div]

theorem full_hard_moment_on_prime_cofactors {w : ℕ} {S : Finset ℕ}
    (h : ∀ q∈S,HardData w q) :
    FullJoint S = ∑ q ∈ S.filter (fun q => ((q+8)/5).Prime),hardMain q*j2 (q+2) := by
  rw [sum_filter]
  exact sum_congr rfl fun q hq => full_hard_moment_atom (h q hq)

/-- After summation there are precisely two separate deficit sums over
disjoint parts of the same physical candidate set. -/
theorem corrected_deficit_on_cofactor_partition {w : ℕ} {S : Finset ℕ}
    (hw : 5≤w) (h : ∀ q∈S,HardData w q) :
    JointDeficit w S-(∑ q ∈ S,forcedFiveBias q) =
      (∑ q ∈ S.filter (fun q => ¬((q+8)/5).Prime),hardMain q)+
      ∑ q ∈ S.filter (fun q => ((q+8)/5).Prime),hardMain q*(1-j2 (q+2)) := by
  change (∑ q ∈ S,pointDeficit w q)-_ = _
  rw [←sum_sub_distrib]
  simp only [sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [corrected_deficit_split hw (h q hq)]
  by_cases hp : ((q+8)/5).Prime <;> simp [hp]

theorem bias_scale_lower {q X : ℕ} (hq : 5≤q) (hX : q+8≤X) :
    (Real.log 5)^2/(2*Real.log (X:ℝ))≤forcedFiveBias q := by
  let b := Real.log (q+8:ℕ)
  let L := Real.log (X:ℝ)
  let A := (Real.log 5)^2
  have hA : 0≤A := sq_nonneg _
  have hb : 0<b := Real.log_pos (by exact_mod_cast (show 1<q+8 by omega))
  have hBL : b≤L :=
    Real.log_le_log (by exact_mod_cast (show 0<q+8 by omega)) (by exact_mod_cast hX)
  have hSquare : q+8≤q^2 := calc
    _ ≤ q*4 := by omega
    _ ≤ q*q := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [pow_two]
  have hHalf : b/2≤Real.log (q:ℝ) := by
    have h := Real.log_le_log (show (0:ℝ)<((q+8:ℕ):ℝ) by positivity)
      (show ((q+8:ℕ):ℝ)≤(q:ℝ)^2 by exact_mod_cast hSquare)
    rw [Real.log_pow,Nat.cast_ofNat] at h
    change b≤2*Real.log (q:ℝ) at h
    linarith only [h]
  change A/(2*L)≤Real.log (q:ℝ)*A/b^2
  calc
    _ ≤ A/(2*b) := div_le_div_of_nonneg_left hA (by positivity)
      (mul_le_mul_of_nonneg_left hBL (by norm_num))
    _ = (b/2)*A/b^2 := by field_simp [hb.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hHalf hA) (sq_nonneg _)

theorem raw_deficit_card_lower {w X : ℕ} {S : Finset ℕ} (hw : 5≤w)
    (hS : ∀ q∈S,HardData w q ∧ q+8≤X) :
    ((S.card:ℝ)*(Real.log 5)^2)/(2*Real.log X)≤JointDeficit w S := by
  rw [mul_div_assoc,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro q hq
  exact (bias_scale_lower (hS q hq).1.1 (hS q hq).2).trans
    (forced_five_bias_le_point_deficit hw (hS q hq).1)

/-- The raw second moment of the deficit on the actual proven right-prime
and left-Chen witness families has a deterministic lower bound.
The power-saving target exception sets and all candidate predicates are retained.
-/
theorem actual_raw_deficit_square_lower :
    ∃ (K : ℕ) (c d ρ : ℝ), 0<c ∧ 0<d ∧ 0<ρ ∧ ρ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ (E : Finset ℕ) (S : ℕ→Finset ℕ),
        (E.card:ℝ)≤(X:ℝ)^(1-ρ) ∧
        let T := hardWindow X\E
        let w := powerFloor X (companionExponent K)
        (∀ n∈T, d*(X:ℝ)/Real.log X^6≤((S n).card:ℝ) ∧
          ∀ q∈S n, n-q+q=n ∧ IsChen (n-q) ∧ Squarefree (fullProduct n q) ∧
            q%1050=rightWheel n ∧
            RightData (companionBound K) X w q (921/10000) (companionExponent K) (fun _ _ => True)) ∧
        c*(X:ℝ)^3/Real.log X^14≤ ∑ n ∈ T,(JointDeficit w (S n))^2 := by
  obtain ⟨K,d,ρ,hd,hρ,hρ₁,hh⟩ := true_left_and_prime_q_improved
  let A := (Real.log 5)^2/2
  let M := d*A
  have hA : 0<A := by dsimp only [A]; positivity
  have hM : 0<M := mul_pos hd hA
  let c := M^2/240
  refine ⟨K,c,d,ρ,by dsimp only [c]; positivity,hd,hρ,hρ₁,?_⟩
  have hPow := ((tendsto_rpow_atTop (exponent_pos K)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (5:ℝ)
  have hLin := eventually_power_bound_lt_linear (C:=1) hρ (show (0:ℝ)<1/240 by norm_num)
  filter_upwards [hh,hPow,hLin,eventually_ge_atTop (480:ℕ)] with X hh hPow hLin hX
  obtain ⟨E,hE,hStage⟩ := hh
  let T := hardWindow X\E
  let w := powerFloor X (companionExponent K)
  let L := Real.log (X:ℝ)
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hw : 5≤w := Nat.le_floor hPow
  have hChoose (n : ℕ) :
      ∃ S : Finset ℕ, n∈T →
        d*(X:ℝ)/L^6≤(S.card:ℝ) ∧ ∀ q∈S,n-q+q=n ∧ IsChen (n-q) ∧
          Squarefree (fullProduct n q) ∧ q%1050=rightWheel n ∧
          RightData (companionBound K) X w q (921/10000) (companionExponent K) (fun _ _ => True) := by
    by_cases h : n∈T
    · obtain ⟨hn,hNE⟩ := mem_sdiff.mp h
      obtain ⟨S,hC,hS⟩ := hStage n (mem_filter.mp hn).1 hNE
      exact ⟨S,fun _ => ⟨hC,hS⟩⟩
    · exact ⟨∅,fun ht => (h ht).elim⟩
  choose S hS using hChoose
  refine ⟨E,S,hE,?_⟩
  change _∧_
  refine ⟨hS,?_⟩
  have hEt : (E.card:ℝ)≤(X:ℝ)/240 := by
    calc
      _ ≤ _ := hE
      _ ≤ (1/240:ℝ)*(X:ℝ) := by simpa only [one_mul] using hLin.le
      _ = _ := by ring
  have hT : (X:ℝ)/240≤(T.card:ℝ) := hard_window_sdiff_card_lower (by omega) E hEt
  have hInputs (n : ℕ) (hn : n∈T) (q : ℕ) (hq : q∈S n) :
      HardData w q ∧ q+8≤X := by
    obtain ⟨he,_,_,hRow,dq⟩ := (hS n hn).2 q hq
    obtain ⟨hnW,hHard⟩ := mem_filter.mp (mem_sdiff.mp hn).1
    have hMod := (mem_filter.mp hnW).2
    have hQN : q≤n := by omega
    obtain ⟨_,_,_,_,_,_,_,_,hFive,_⟩ := all_target_rows hMod hQN hRow
    obtain ⟨hLo,hHi⟩ := mem_Ioc.mp dq.window
    change 5*X/6<q at hLo
    change q≤7*(5*X)/40 at hHi
    have hs := dq.squarefree
    change Squarefree ((q*(q+2))*((q+6)*(q+8))) at hs
    exact ⟨⟨by omega,hFive.mpr hHard,hs.of_mul_left.of_mul_right,hs.of_mul_right.of_mul_right,
      dq.cleanV,dq.cleanU⟩,by omega⟩
  have hD (n : ℕ) (hn : n∈T) : M*(X:ℝ)/L^7≤JointDeficit w (S n) := by
    calc
      _ = (d*(X:ℝ)/L^6)*(A/L) := by dsimp only [M]; field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hS n hn).1 (by positivity : 0≤A/L)).trans
        (by
          have ht := raw_deficit_card_lower hw (hInputs n hn)
          dsimp only [A,L] at *
          convert ht using 1
          ring)
  have hM0 : 0 ≤ M*(X:ℝ)/L^7 := by positivity
  calc
    _ = ((X:ℝ)/240)*(M*(X:ℝ)/L^7)^2 := by dsimp only [c]; change M^2/240*(X:ℝ)^3/L^14 = _; field_simp [hL.ne']
    _ ≤ (T.card:ℝ)*(M*(X:ℝ)/L^7)^2 := mul_le_mul_of_nonneg_right hT (sq_nonneg _)
    _ = ∑ _n ∈ T,(M*(X:ℝ)/L^7)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun n hn => pow_le_pow_left₀ hM0 (hD n hn) _)

/-- A logarithmic-scale cubic lower bound eventually exceeds every fixed
positive power saving, with constants selected before the scale. -/
theorem raw_lower_exceeds_power {c C η : ℝ} (hc : 0<c) (hC : 0<C) (hη : 0<η) :
    ∀ᶠ X : ℕ in atTop,
      C*(X:ℝ)^(3-η)<c*(X:ℝ)^3/Real.log X^14 := by
  filter_upwards [ChenPrescribedProgressions.log_power_le 14 hη
    (show 0<c/(2*C) from div_pos hc (by positivity)),eventually_ge_atTop (2:ℕ)] with X hLog hX
  have hXp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hL : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hThree : (X:ℝ)^(3:ℝ)=(X:ℝ)^3 := Real.rpow_natCast _ 3
  apply (lt_div_iff₀ (pow_pos hL 14)).mpr
  calc
    _ ≤ (C*(X:ℝ)^(3-η))*((c/(2*C))*(X:ℝ)^η) :=
      mul_le_mul_of_nonneg_left hLog (by positivity)
    _ = (C*(c/(2*C)))*((X:ℝ)^(3-η)*(X:ℝ)^η) := by ring
    _ = c*(X:ℝ)^3/2 := by
      rw [←Real.rpow_add hXp,show (3-η)+η=3 by ring,hThree]
      field_simp [hC.ne']
    _ < _ := by
      have hp : 0<c*(X:ℝ)^3 := by positivity
      linarith only [hp]

end

end Chen39CompanionCrossBias

#print axioms Chen39CompanionCrossBias.corrected_deficit_identity
#print axioms Chen39CompanionCrossBias.corrected_deficit_on_cofactor_partition
#print axioms Chen39CompanionCrossBias.full_hard_moment_on_prime_cofactors
#print axioms Chen39CompanionCrossBias.raw_lower_exceeds_power
#print axioms Chen39CompanionCrossBias.actual_raw_deficit_square_lower

