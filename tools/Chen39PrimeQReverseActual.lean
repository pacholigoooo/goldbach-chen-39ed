import Chen39PrimeQReverseBudget
import Chen39ReverseFareyBrun
import Chen39SwitchedPrimeMainTerm
import Chen39PrimeQWholeWindow

/-! A paid switched debit for the literal true-q sequence in the 39ed window. -/

namespace Chen39PrimeQReverseActual

open Finset Filter
open Chen39TripleSwitch (lowerShift upperShift)
open Chen39TripleBVCompression Chen39TripleBVAssembly Chen39TripleBVStockChange
open Chen39TripleSwitchBV (lowPrimes highPrimes)
open Chen39ReverseBlockWeights Chen39ReverseFareyBrun
open Chen39PrimeQReverseRows
open Chen39PrimeQTwoCompanions (primeWindow)
open Chen39TrueChenShiftTransfer (rightWheel)
open scoped Topology Classical
noncomputable section

open private Chen39TripleBVUpper.sum_upper_of_signed_remainder from Chen39TripleBVUpper

def badPrime (w S t : ℕ) : Finset ℕ :=
  (largePrimes w S).filter (fun p => t%p=6)

def keep (n b w S t : ℕ) : Prop :=
  t%1050=b ∧ badSmall n w t=∅ ∧ badPrime w S t=∅

private theorem condition_blocks {n b w S t : ℕ} {P Q : Finset ℕ}
    (hP : P ⊆ smallPrimes w) (hQ : Q ⊆ largePrimes w S) :
    condition n b (fun _ => 6) (P,Q) t ↔
      t%1050=b ∧ P ⊆ badSmall n w t ∧ Q ⊆ badPrime w S t := by
  unfold condition
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨fun p hp => mem_filter.mpr ⟨hP hp,hl p hp⟩,
      fun p hp => mem_filter.mpr ⟨hQ hp,hr p hp⟩⟩
  · rintro ⟨hl,hr⟩
    exact ⟨fun p hp => (mem_filter.mp (hl hp)).2,fun p hp => (mem_filter.mp (hr hp)).2⟩

private theorem rows_eval {w S D E : ℕ}
    (A : BlockWeight (smallPrimes w) D) (T : BlockWeight (largePrimes w S) E)
    (n b t : ℕ) :
    (∑ R ∈ blockRows A T, if condition n b (fun _ => 6) R t then blockCoeff A T R else 0) =
      if t%1050=b then blockEval A (badSmall n w t) * blockEval T (badPrime w S t) else 0 := by
  unfold blockRows
  rw [sum_product]
  by_cases hh : t%1050=b
  · rw [ite_eq_left hh]
    unfold blockEval
    simp only [sum_filter,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro P hp
    apply sum_congr rfl
    intro Q hq
    rw [condition_blocks (A.subsets P hp) (T.subsets Q hq)]
    by_cases h₁ : P ⊆ badSmall n w t <;> by_cases h₂ : Q ⊆ badPrime w S t <;>
      simp [hh,h₁,h₂,blockCoeff]
  · rw [ite_eq_right hh]
    apply sum_eq_zero
    intro P hp
    apply sum_eq_zero
    intro Q hq
    rw [condition_blocks (A.subsets P hp) (T.subsets Q hq)]
    simp [hh]

private theorem majorizes {n b w S D E : ℕ}
    (A : BlockWeight (smallPrimes w) D) (T : BlockWeight (largePrimes w S) E)
    (hA : UpperBlock A) (hT : UpperBlock T) (t : ℕ) :
    (if keep n b w S t then (1:ℝ) else 0) ≤
      ∑ R ∈ blockRows A T, if condition n b (fun _ => 6) R t then blockCoeff A T R else 0 := by
  rw [rows_eval]
  by_cases hb : t%1050=b
  · rw [ite_eq_left hb]
    have h₁ := hA (badSmall n w t) (filter_subset _ _)
    have h₂ := hT (badPrime w S t) (filter_subset _ _)
    have h₁₀ : 0 ≤ (if badSmall n w t=∅ then (1:ℝ) else 0) := by split <;> norm_num
    have h₂₀ : 0 ≤ (if badPrime w S t=∅ then (1:ℝ) else 0) := by split <;> norm_num
    have hh := mul_le_mul h₁ h₂ h₂₀ (h₁₀.trans h₁)
    by_cases hs : badSmall n w t=∅ <;> by_cases hl : badPrime w S t=∅ <;>
      simpa [keep,hb,hs,hl] using hh
  · simp [keep,hb]

theorem stock_nonneg (X Z Y t : ℕ) : 0 ≤ switchStockWeight X Z Y t := by
  rw [switchStockWeight_eq_multiplicity]
  positivity

theorem stock_le_one (X Z Y t : ℕ) : switchStockWeight X Z Y t ≤ 1 := by
  rw [switchStockWeight_eq_multiplicity]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  rw [one_mul]
  exact_mod_cast Chen39TripleBVSecondMoment.pointMultiplicity_le_two Z Y X t

theorem actual_upper {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊;
      ∀ Z n b w S D E : ℕ, (X:ℝ)^a ≤ Z → b < 1050 → b.Coprime 1050 →
        w < S → S ≤ Y → (D:ℝ) ≤ (X:ℝ)^(1/1000:ℝ) → (E:ℝ) ≤ (X:ℝ)^(249/500:ℝ) →
        ∀ (A : BlockWeight (smallPrimes w) D) (T : BlockWeight (largePrimes w S) E),
          UpperBlock A → UpperBlock T →
          (∑ t ∈ Ioc (lowerShift X) (upperShift X) with keep n b w S t,
            switchStockWeight X Z Y t) ≤
          fullStock X Z Y / (1050:ℕ).totient * smallModel n A * largeModel T +
            ε*(X:ℝ)/Real.log X^(6:ℝ) := by
  filter_upwards [Chen39PrimeQReverseBudget.actual_remainder_small a ε ha hε] with X hX
  dsimp only
  intro Z n b w S D E hZ hb hbU hw hS hD hE A T hA hT
  let Rows := blockRows A T
  have hRow := blockRows_supported A T
  have hRoots (R : SieveRow) (hR : R ∈ Rows) (p : ℕ) (hp : p ∈ R.2) :
      p < ⌈(X:ℝ)^(1/3:ℝ)⌉₊ ∧ 6 < p ∧ (6:ℕ) ≠ 0 :=
    ⟨(blockRows_big_cut A T R hR p hp).trans_le hS,
      (by decide : 6 < 7).trans ((hRow R hR).2 p hp).2.1,by decide⟩
  have hErr := hX Z n b w D E hZ hb hbU (hw.trans_le hS) hD hE
    (fun _ => 6) Rows hRow (blockRows_levels A T) hRoots
    (blockCoeff A T) (blockCoeff_abs A T)
  let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
  have h := Chen39TripleBVUpper.sum_upper_of_signed_remainder
    (Ioc (lowerShift X) (upperShift X)) Rows (switchStockWeight X Z Y)
    (fun t _ => stock_nonneg X Z Y t) (condition n b (fun _ => 6)) (blockCoeff A T)
    (fun R => (classes n b (fun _ => 6) R).card * (fullStock X Z Y / (rowModulus R).totient))
    (keep n b w S) (fun t _ => majorizes A T hA hT t) hErr
  refine h.trans (add_le_add ?_ le_rfl)
  rw [← full_main_term_eq_product A T n (fullStock X Z Y)]
  apply sum_le_sum
  intro R hR
  rw [classes_card (hRow R hR) hb (fun p hp => (hRoots R hR p hp).2.1),
    rowResidues_card (hRow R hR)]

private theorem actual_depth_two {a ε η : ℝ} (ha : 0 < a) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊;
      let S := ⌊(X:ℝ)^(249/1000:ℝ)⌋₊
      ∀ Z n b w D : ℕ, (X:ℝ)^a ≤ Z → b < 1050 → b.Coprime 1050 →
        w < S → (D:ℝ) ≤ (X:ℝ)^(1/1000:ℝ) →
        ∀ A : BlockWeight (smallPrimes w) D, UpperBlock A → 0 ≤ smallModel n A →
          (∑ t ∈ Ioc (lowerShift X) (upperShift X) with keep n b w S t,
            switchStockWeight X Z Y t) ≤
          fullStock X Z Y / (1050:ℕ).totient * smallModel n A *
            ((Real.exp Real.eulerMascheroniConstant+η)*largeSiftDensity w S) +
            ε*(X:ℝ)/Real.log X^(6:ℝ) := by
  obtain ⟨S₀,hLarge⟩ := large_rosser_upper_at_two η hη
  have hGrow := (tendsto_rpow_atTop (show 0<(249/1000:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [actual_upper ha hε,hGrow.eventually_ge_atTop ((max 2 S₀:ℕ):ℝ),
    eventually_ge_atTop (1:ℕ)] with X hX hG hOne
  let S := ⌊(X:ℝ)^(249/1000:ℝ)⌋₊
  let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
  have hX₁ : (1:ℝ) ≤ X := by exact_mod_cast hOne
  have hS₀ : max 2 S₀ ≤ S := Nat.le_floor hG
  have hS₂ : 2 ≤ S := (le_max_left ..).trans hS₀
  have hS : (S:ℝ) ≤ (X:ℝ)^(249/1000:ℝ) := Nat.floor_le (by positivity)
  have hSY : S ≤ Y := by
    exact_mod_cast hS.trans
      ((Real.rpow_le_rpow_of_exponent_le hX₁ (show (249/1000:ℝ) ≤ 1/3 by norm_num)).trans
        (Nat.le_ceil _))
  have hLevel : ((S^2:ℕ):ℝ) ≤ (X:ℝ)^(249/500:ℝ) := by
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg S) hS _).trans_eq ?_
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X),show (249/1000:ℝ)*((2:ℕ):ℝ)=249/500 by norm_num]
  dsimp only
  intro Z n b w D hZ hb hbU hw hD A hA hn
  let T := rosserUpper (largePrimes w S) (S^2)
  have hT : UpperBlock T := rosserUpper_is_upper (fun p hp => (mem_largePrimes.mp hp).1)
    (by nlinarith) (fun p hp => ((mem_largePrimes.mp hp).2.2.2).trans_le (by nlinarith))
  have hh := hX Z n b w S D (S^2) hZ hb hbU hw hSY hD hLevel A T hA hT
  have hm : 0 ≤ fullStock X Z Y := sum_nonneg (fun t _ => stock_nonneg X Z Y t)
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (hLarge S ((le_max_right ..).trans hS₀) w) (mul_nonneg (div_nonneg hm (Nat.cast_nonneg _)) hn))
    le_rfl)

/-- Paid full-centered reverse upper term with the main coefficient on the
same small block as the forward prime row. The high root is literally (6). -/
theorem reverse_stock_bound (K : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, let Z := ⌈(X:ℝ)^(1/11:ℝ)⌉₊
      let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
      let S := ⌊(X:ℝ)^(249/1000:ℝ)⌋₊
      let w := sharedCut K X
      ∀ n b : ℕ, b < 1050 → b.Coprime 1050 →
        (∑ t ∈ Ioc (lowerShift X) (upperShift X) with keep n b w S t,
            switchStockWeight X Z Y t) ≤
          ((548263/1000000:ℝ)/24 * (X:ℝ) / Real.log X) /
            (1050:ℕ).totient * forwardFareyModel n K w *
            ((Real.exp Real.eulerMascheroniConstant+η)*largeSiftDensity w S) +
            ε*(X:ℝ)/Real.log X^(6:ℝ) := by
  filter_upwards [actual_depth_two (a:=1/11) (by norm_num) hε hη,
    shared_cut_eventually K, Chen39SwitchedPrimeMainTerm.at_one_eleventh] with X hX hK hInv
  dsimp only
  intro n b hb hbU
  obtain ⟨hw,_,hS,hLevel⟩ := hK
  let w := sharedCut K X
  have hw₂ : 2 ≤ w := by dsimp [w]; omega
  let A := fareyUpper K w hw₂
  have hn := common_farey_model_nonneg n K w hw₂
  have hn' : 0 ≤ smallModel n A := by
    rw [small_model_eq_forward]
    exact hn
  have hh := hX _ n b w (fareyLevel K w) (Nat.le_ceil _) hb hbU hS hLevel
    A (fareyUpper_is_upper K w hw₂) hn'
  rw [small_model_eq_forward] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hInv.1 (Nat.cast_nonneg _)) hn
  · exact mul_nonneg (add_nonneg (Real.exp_nonneg _) hη.le)
      (prod_nonneg (fun p hp => by
        have hp' := (mem_largePrimes.mp hp).2.1
        have hpR : (7:ℝ)<p := by exact_mod_cast hp'
        exact sub_nonneg.mpr ((div_le_one (by linarith : 0<(p:ℝ)-1)).mpr (by linarith))))

/-- The actual bad triples with true q and the original small-root masks. -/
def switchPoints (X n b w Z Y : ℕ) : Finset ℕ :=
  (primeWindow X).filter (fun q => q.Prime ∧ q%1050=b ∧ badSmall n w (q+6)=∅ ∧
    ∃ r ∈ lowPrimes Z Y, ∃ s ∈ highPrimes Y X, ∃ v ∈ highPrimes Y X,
      s ≠ v ∧ r*s*v = q+6)

theorem prime_avoids_six {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hp₆ : 6 < p)
    (hpq : p < q) : (q+6)%p ≠ 6 := by
  intro h
  have hm : q+6 ≡ 0+6 [MOD p] := by
    change (q+6)%p = (0+6)%p
    rw [zero_add,Nat.mod_eq_of_lt hp₆]
    exact h
  have hq₀ := Nat.ModEq.add_right_cancel' 6 hm
  change q%p = 0%p at hq₀
  rw [Nat.zero_mod] at hq₀
  have hd : p ∣ q := Nat.dvd_of_mod_eq_zero hq₀
  exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)

theorem switch_weight_le_stock {X n b w Z Y S : ℕ} (hX : 480 ≤ X) (hS : 2*S ≤ X) :
    (∑ q ∈ switchPoints X n b w Z Y, Real.log q) ≤ Real.log X *
      ((∑ t ∈ Ioc (lowerShift X) (upperShift X) with keep n ((b+6)%1050) w S t,
          switchStockWeight X Z Y t) + 12) := by
  let U := upperShift X
  let I := ((Ioc (lowerShift X) U) ∪ Ioc U (U+12)).filter (keep n ((b+6)%1050) w S)
  let F := switchPoints X n b w Z Y
  let shift (q : ℕ) := q+6
  have hMember : ∀ q ∈ F, shift q ∈ I ∧ switchStockWeight X Z Y (shift q)=1 := by
    intro q hq
    obtain ⟨hqI,hPrime,hRow,hSmall,r,hr,s,hs,v,hv,hsne,hProd⟩ := mem_filter.mp hq
    have hWindow := mem_Ioc.mp hqI
    have hqS : S<q := by omega
    have hBig : badPrime w S (q+6)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpP, hp₇,_,hpS⟩ := mem_largePrimes.mp (mem_filter.mp hp).1
      exact prime_avoids_six hPrime hpP (by omega) (hpS.trans hqS) (mem_filter.mp hp).2
    have hR : (q+6)%1050=(b+6)%1050 := by
      calc
        _ = (q%1050+6%1050)%1050 := Nat.add_mod _ _ _
        _ = _ := by rw [hRow]
    refine ⟨mem_filter.mpr ⟨?_,hR,hSmall,hBig⟩,
      Chen39TripleBVReverseSieve.switchStockWeight_eq_one_of_distinct_high hr hs hv hsne hProd⟩
    by_cases hU : q+6≤U
    · apply mem_union_left _ (mem_Ioc.mpr ⟨?_,hU⟩)
      dsimp [lowerShift,primeWindow] at *
      omega
    · apply mem_union_right _ (mem_Ioc.mpr ⟨lt_of_not_ge hU,?_⟩)
      dsimp [U,upperShift,primeWindow] at *
      omega
  have hInj : Set.InjOn shift (F : Set ℕ) := fun p _ q _ h => by dsimp [shift] at h; omega
  have hCard : (F.card:ℝ) ≤ ∑ t ∈ I, switchStockWeight X Z Y t := by
    calc
      _ = ∑ q ∈ F, switchStockWeight X Z Y (shift q) := by
        symm
        rw [show (∑ q ∈ F, switchStockWeight X Z Y (shift q)) = ∑ _q ∈ F,(1:ℝ)
          from sum_congr rfl (fun q hq => (hMember q hq).2)]
        simp
      _ = ∑ t ∈ F.image shift, switchStockWeight X Z Y t :=
        (sum_image (f:=switchStockWeight X Z Y) hInj).symm
      _ ≤ _ := by
        exact sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.mpr (fun q hq => (hMember q hq).1)) (fun t _ _ => stock_nonneg X Z Y t)
  have hPartition : (Ioc (lowerShift X) U).filter (keep n ((b+6)%1050) w S) ∪
      (Ioc U (U+12)).filter (keep n ((b+6)%1050) w S) = I := by
    ext t
    simp only [I,mem_filter,mem_union]
    tauto
  have hDisj : Disjoint ((Ioc (lowerShift X) U).filter (keep n ((b+6)%1050) w S))
      ((Ioc U (U+12)).filter (keep n ((b+6)%1050) w S)) := by
    apply disjoint_left.mpr
    intro t h₁ h₂
    exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2
  have hTail : (∑ t ∈ (Ioc U (U+12)).filter (keep n ((b+6)%1050) w S),
      switchStockWeight X Z Y t) ≤ 12 := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => stock_nonneg X Z Y t)).trans
    exact (sum_le_sum (fun t (_ : t ∈ Ioc U (U+12)) => stock_le_one X Z Y t)).trans_eq (by simp)
  have hLog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1≤X by omega))
  calc
    _ ≤ ∑ _q ∈ F,Real.log X := by
      apply sum_le_sum
      intro q hq
      have hI := (mem_Ioc.mp (mem_filter.mp hq).1).2
      have hQ : (q:ℝ)≤X := by exact_mod_cast (show q≤X by omega)
      have hp := (mem_filter.mp hq).2.1
      exact Real.log_le_log (by exact_mod_cast hp.pos) hQ
    _ = Real.log X*(F.card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ Real.log X*(∑ t ∈ I,switchStockWeight X Z Y t) := mul_le_mul_of_nonneg_left hCard hLog
    _ ≤ _ := by
      rw [← hPartition,sum_union hDisj]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hTail) hLog

#print axioms reverse_stock_bound
#print axioms switch_weight_le_stock

/-- The actual distinct-three-prime debit for the true-q mother list. The
factor 1/2 here is the pointwise Chen penalty. The stock already counts
the two high-prime orders with combined weight one. -/
theorem actual_weighted_switch_debit (K : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, let Z := ⌈(X:ℝ)^(1/11:ℝ)⌉₊
      let Y := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
      let S := ⌊(X:ℝ)^(249/1000:ℝ)⌋₊
      let w := sharedCut K X
      ∀ n : ℕ,
        (∑ q ∈ switchPoints X n (rightWheel n) w Z Y, Real.log q)/2 ≤
          Real.log X/2 *
            (((548263/1000000:ℝ)/24 * (X:ℝ) / Real.log X) /
                (1050:ℕ).totient * forwardFareyModel n K w *
                ((Real.exp Real.eulerMascheroniConstant+η)*largeSiftDensity w S) +
              ε*(X:ℝ)/Real.log X^(6:ℝ) + 12) := by
  have hGrow := (tendsto_rpow_atTop (show 0<(751/1000:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [reverse_stock_bound K hε hη, hGrow.eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (480:ℕ)] with X hX hS hLower
  have hX₁ : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
  have hX₀ : (0:ℝ)<X := zero_lt_one.trans_le hX₁
  let S := ⌊(X:ℝ)^(249/1000:ℝ)⌋₊
  have hS' : 2*S≤X := by
    have h := Nat.floor_le (Real.rpow_nonneg hX₀.le (249/1000:ℝ))
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ (X:ℝ)^(751/1000:ℝ)*(X:ℝ)^(249/1000:ℝ) :=
        mul_le_mul hS h (Nat.cast_nonneg S) (Real.rpow_nonneg hX₀.le _)
      _ = X := by rw [← Real.rpow_add hX₀,show (751/1000+249/1000:ℝ)=1 by norm_num,Real.rpow_one]
  dsimp only
  intro n
  let b := (rightWheel n+6)%1050
  have hb : b<1050 := Nat.mod_lt _ (by decide)
  have hbU : b.Coprime 1050 := (ZMod.coprime_mod_iff_coprime _ _).mpr
    (Chen39PrimeQWholeWindow.wheel_and_shift_unit n).2
  have hUpper := hX n b hb hbU
  refine (div_le_div_of_nonneg_right (switch_weight_le_stock hLower hS') (by norm_num)).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add hUpper le_rfl)
    (div_nonneg (Real.log_nonneg hX₁) (by norm_num))

#print axioms actual_weighted_switch_debit

end
end Chen39PrimeQReverseActual
