import Chen39CompanionJ2Carrier

/-! What positivity of the complete companion moment really demands in a
forced-five row. The final example is on the same literal physical window. -/

set_option autoImplicit false
set_option maxRecDepth 7000

namespace Chen39CompanionJ2Support

open Finset ArithmeticFunction ChenSquareSample
open Chen39CompanionJ2Moment Chen39CompanionJ2Carrier
open Chen39PrimeQTwoCompanions (primeWindow)
open Chen39TrueChenShiftTransfer (rightWheel)
open ChenNearRightProductSquarefree (fullProduct)
open ChenSquareSample.BrunCut (Clean)
open scoped Classical

noncomputable section

open private Chen39BothEndDebits.lambda_two_eq from Chen39BothEndDebits

theorem hard_point_support {q : ℕ} (hq : 2<q) (hFive : 5∣q+8)
    (hV : Squarefree (q+2)) (hU : Squarefree (q+8))
    (h : 0 < j2 (q+2)*j2 (q+8)) :
    (q+2).primeFactorsList.length≤2 ∧ ((q+8)/5).Prime := by
  have hv := pos_of_mul_pos_left h (j2_nonneg _)
  have hu := pos_of_mul_pos_right h (j2_nonneg _)
  have hNZ : ChenForcedFiveLambdaTwo.lambdaTwo (q+8) ≠ 0 := by
    intro hz
    rw [j2,←Chen39BothEndDebits.lambda_two_eq,hz,zero_div] at hu
    exact (lt_irrefl 0) hu
  exact ⟨j2_pos_implies_two hV hv,
    ChenForcedFiveLambdaTwo.forced_five_prime_cofactor hq hFive hU hNZ⟩

theorem hard_point_upper {q : ℕ} (hq : 2<q) (hFive : 5∣q+8)
    (hV : Squarefree (q+2)) (hU : Squarefree (q+8)) :
    Real.log q*j2 (q+2)*j2 (q+8) ≤ 2*Real.log 5 := by
  let b := Real.log (q+8:ℕ)
  let u := (q+8)/5
  have hb : 0<b := Real.log_pos (by exact_mod_cast (show 1<q+8 by omega))
  have hlog : Real.log (q:ℝ)≤b := Real.log_le_log
    (by exact_mod_cast (show 0<q by omega)) (by exact_mod_cast (show q≤q+8 by omega))
  have hu : 0<u := by dsimp [u]; omega
  have hlogU : Real.log (u:ℝ)≤b :=
    Real.log_le_log (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr (Nat.div_le_self ..))
  have hMu : vonMangoldt u≤b := vonMangoldt_le_log.trans hlogU
  have hCap : Real.log (q:ℝ)*vonMangoldt u≤b^2 := by
    rw [pow_two]
    exact mul_le_mul hlog hMu vonMangoldt_nonneg hb.le
  calc
    _ ≤ (Real.log q*1)*j2 (q+8) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (j2_le_one (by omega) hV) (Real.log_natCast_nonneg q))
      (j2_nonneg _)
    _ = (2*Real.log 5*(Real.log q*vonMangoldt u))/b^2 := by
      rw [j2_of_forced_five hq hFive hU]
      dsimp only [b,u]
      ring
    _ ≤ (2*Real.log 5*b^2)/b^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCap (by positivity)) (sq_nonneg _)
    _ = _ := mul_div_cancel_right₀ _ (pow_ne_zero 2 hb.ne')

def hardCompanions (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun q => (q+2).primeFactorsList.length≤2 ∧ ((q+8)/5).Prime)

/-- A full normalized joint moment, if proved at order X/log^6 in a hard
row, gives the same order of actual simultaneous prime/cofactor witnesses. -/
theorem hard_full_joint_le_true_count (S : Finset ℕ)
    (hS : ∀ q ∈ S, 2<q ∧ 5∣q+8 ∧ Squarefree (q+2) ∧ Squarefree (q+8)) :
    FullJoint S≤(2*Real.log 5)*(hardCompanions S).card := by
  calc
    _ ≤ ∑ q ∈ S, if (q+2).primeFactorsList.length≤2 ∧ ((q+8)/5).Prime then 2*Real.log 5 else 0 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hLarge,hFive,hV,hU⟩ := hS q hq
      by_cases hG : (q+2).primeFactorsList.length≤2 ∧ ((q+8)/5).Prime
      · rw [ite_eq_left hG]
        exact hard_point_upper hLarge hFive hV hU
      · rw [ite_eq_right hG, mul_assoc]
        have hh : j2 (q+2)*j2 (q+8)≤0 :=
          le_of_not_gt (fun hp => hG (hard_point_support hLarge hFive hV hU hp))
        exact mul_nonpos_of_nonneg_of_nonpos (Real.log_natCast_nonneg _) hh
    _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl

theorem positive_hard_joint_supplies_affine_primes {X : ℕ} {S : Finset ℕ} (hX : 480≤X)
    (hS : ∀ q ∈ S, q∈primeWindow X ∧ q.Prime ∧ 5∣q+8 ∧ Squarefree (q+2) ∧ Squarefree (q+8))
    (hpos : 0<FullJoint S) :
    ∃ u : ℕ, X/6 < u ∧ u.Prime ∧ (5*u-8).Prime ∧
      (5*u-6).primeFactorsList.length≤2 ∧ 5*u-8∈S := by
  have hCard := hpos.trans_le (hard_full_joint_le_true_count S (fun q hq => by
    obtain ⟨hW,_,hF,hV,hU⟩ := hS q hq
    have hLo := (mem_Ioc.mp hW).1
    change 5*X/6<q at hLo
    exact ⟨by omega,hF,hV,hU⟩))
  have hN : (hardCompanions S).Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have h0 : (hardCompanions S).card=0 := by omega
    simp [h0] at hCard
  obtain ⟨q,hq⟩ := hN
  obtain ⟨hqS,hV,hu⟩ := mem_filter.mp hq
  obtain ⟨hW,hQP,hF,_,_⟩ := hS q hqS
  have hLo := (mem_Ioc.mp hW).1
  change 5*X/6<q at hLo
  let u := (q+8)/5
  have he : 5*u=q+8 := Nat.mul_div_cancel' hF
  have hq' : 5*u-8=q := by omega
  have hv' : 5*u-6=q+2 := by omega
  refine ⟨u,by omega,hu,hq'.symm ▸ hQP,hv'.symm ▸ hV,hq'.symm ▸ hqS⟩

private theorem small_clean_example {m : ℕ} (h2 : ¬2∣m) (h3 : ¬3∣m) (h5 : ¬5∣m) :
    Clean 5 m := by
  intro p hp
  obtain ⟨hp5,hP⟩ := Nat.mem_primesLE.mp hp
  have hp2 := hP.two_le
  interval_cases p <;> first | exact h2 | exact h3 | exact h5 | norm_num at hP

/-- A genuine q and genuine left Chen point with the forced-five long
deficit equal to the entire short joint weight. The left and v constraints
already hold, as do the squarefree right t=P₂ and the six-form condition. -/
theorem actual_example_truncation_gap :
    2914∈ChenPowerRows.window 1940 ∧ 1697∈primeWindow 1940 ∧
    1697%1050=rightWheel 2914 ∧ IsChen (2914-1697) ∧ Nat.Prime 1697 ∧
    Nat.Prime (1697+2) ∧ ((1697+6:ℕ).primeFactorsList.length≤2) ∧
    Squarefree (fullProduct 2914 1697) ∧
    0<ShortJoint 5 {1697} ∧ FullJoint {1697}=0 := by
  have hp : Nat.Prime 1217 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hp53 : Nat.Prime 53 := by decide
  have hq : Nat.Prime 1697 := by decide
  have hv : Nat.Prime 1699 := by decide
  have ht13 : Nat.Prime 13 := by decide
  have ht131 : Nat.Prime 131 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h31 : Nat.Prime 31 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hpShift : Squarefree (23*53:ℕ) :=
    (Nat.squarefree_mul (by decide)).mpr ⟨hp23.squarefree,hp53.squarefree⟩
  have ht : Squarefree (13*131:ℕ) :=
    (Nat.squarefree_mul (by decide)).mpr ⟨ht13.squarefree,ht131.squarefree⟩
  have hu : Squarefree (11*31:ℕ) :=
    (Nat.squarefree_mul (by decide)).mpr ⟨h11.squarefree,h31.squarefree⟩
  have hu5 : Squarefree (5*(11*31):ℕ) :=
    (Nat.squarefree_mul (by decide)).mpr ⟨h5.squarefree,hu⟩
  have hFull : Squarefree (fullProduct 2914 1697) := by
    change Squarefree ((1217*(23*53))*((1697*1699)*((13*131)*(5*(11*31)))))
    exact (Nat.squarefree_mul (by decide)).mpr
      ⟨(Nat.squarefree_mul (by decide)).mpr ⟨hp.squarefree,hpShift⟩,
        (Nat.squarefree_mul (by decide)).mpr
          ⟨(Nat.squarefree_mul (by decide)).mpr ⟨hq.squarefree,hv.squarefree⟩,
            (Nat.squarefree_mul (by decide)).mpr ⟨ht,hu5⟩⟩⟩
  have h5D : 5∣1697+8 := by decide
  have hCleanV : Clean 5 1699 := small_clean_example (by decide) (by decide) (by decide)
  have hCleanU : Clean 5 341 := small_clean_example (by decide) (by decide) (by decide)
  have hTrunc : 0<ShortJoint 5 {1697} := by
    have ht := short_joint_card_lower (w:=5) (S:={1697}) (by decide) (by
      intro q hq
      obtain rfl := mem_singleton.mp hq
      exact ⟨by decide,hCleanV,hCleanU⟩)
    have hl : 0 < Real.log 5 / 2 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
    rw [card_singleton,Nat.cast_one,mul_one] at ht
    exact hl.trans_le ht
  have hMangoldt : vonMangoldt 341=0 := by
    by_contra hn
    exact (by decide : ¬Nat.Prime 341) (Nat.squarefree_and_prime_pow_iff_prime.mp
      ⟨hu,vonMangoldt_ne_zero_iff.mp hn⟩)
  have hZero : j2 (1697+8)=0 := by
    rw [j2_of_forced_five (by decide : 2<1697) h5D (show Squarefree (1697+8:ℕ) from hu5)]
    change (2*Real.log 5*vonMangoldt 341)/Real.log (1705:ℕ)^2=0
    rw [hMangoldt,mul_zero,zero_div]
  refine ⟨by decide,by decide,by decide,⟨hp,(hp23.mul_isAlmostPrime_two hp53).2.le⟩,hq,hv,
    (ht13.mul_isAlmostPrime_two ht131).2.le,hFull,hTrunc,?_⟩
  simp [FullJoint,hZero]

theorem full_joint_zero_on_example_row (S : Finset ℕ)
    (hS : ∀ q ∈ S, q∈primeWindow 1940 ∧ q%1050=rightWheel 2914) : FullJoint S=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hZero⟩ := actual_example_truncation_gap
  simp only [FullJoint,sum_singleton] at hZero
  unfold FullJoint
  apply sum_eq_zero
  intro q hq
  obtain ⟨hW,hRes⟩ := hS q hq
  have hb : rightWheel 2914=647 := by decide
  rw [hb] at hRes
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hW
  change 1616<q at hl
  change q≤1697 at hh
  have he : q=1697 := by omega
  rw [he]
  exact hZero

end

end Chen39CompanionJ2Support

#print axioms Chen39CompanionJ2Support.hard_full_joint_le_true_count
#print axioms Chen39CompanionJ2Support.positive_hard_joint_supplies_affine_primes
#print axioms Chen39CompanionJ2Support.actual_example_truncation_gap
#print axioms Chen39CompanionJ2Support.full_joint_zero_on_example_row

