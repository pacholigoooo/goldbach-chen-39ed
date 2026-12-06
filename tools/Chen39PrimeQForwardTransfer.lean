import Chen39PrimeQForwardP2
import Chen39PrimeQWholeWindow
import Chen39FixedCofactorSquarefree

/-! Fixed companion factor bounds and true left Chen on the same q. -/

set_option autoImplicit false

namespace Chen39PrimeQForwardTransfer

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut
open Chen39PrimeQForwardP2 Chen39PrimeQForwardSupport
open Chen39PrimeQReverseNormalize (anchored)
open Chen39PrimeQWholeWindow Chen39CofactorChenCore Chen39CofactorCommonDensity
open Chen39CofactorP4Hybrid (lowExponent lowExponent_pos)
open Chen39ReverseFareyBrun (sharedCut)
open Chen39PrimeQForwardPositive (cutoff_le_scale)
open Chen39TrueChenShiftTransfer (rightWheel narrow_row_geometry)
open ChenNearRightProductSquarefree (fullProduct)
open ChenSquareSample.ChenMinor (powerFloor)
open ChenAllResidueRows (stripFive)
open ChenSquareTailLarge
open scoped Classical Topology

noncomputable section

open private Chen39CofactorRoughSupply.factor_count_lt_of_clean_power from Chen39CofactorRoughSupply
open private Chen39FixedCofactorSquarefree.absorb from Chen39FixedCofactorSquarefree
open private ChenNearRightProductSquarefree.shift_coprime ChenNearRightProductSquarefree.squarefree_of_join
  from ChenNearRightProductSquarefree

def companionBound (K : ℕ) : ℕ := 16000 * (K+2)

def companionExponent (K : ℕ) : ℝ := lowExponent K/5

theorem exponent_eq (K : ℕ) : companionExponent K = 1/(companionBound K:ℝ) := by
  unfold companionExponent companionBound lowExponent
  push_cast
  have h : (0:ℝ) < (K:ℝ)+2 := by positivity
  field_simp [h.ne']
  ring

theorem exponent_pos (K : ℕ) : 0 < companionExponent K := div_pos (lowExponent_pos K) (by norm_num)

theorem exponent_le (K : ℕ) : companionExponent K ≤ 91/1000 := by
  rw [exponent_eq]
  have h : (16000:ℝ) ≤ (companionBound K:ℝ) := by
    exact_mod_cast (show 16000 ≤ companionBound K by unfold companionBound; omega)
  apply (div_le_iff₀ (show 0 < (companionBound K:ℝ) by positivity)).mpr
  linarith only [h]

theorem reduced_companion_omega {K X t : ℕ} (ht : 0 < t) (htX : t ≤ X)
    (hc : Clean (sharedCut K X) t) : t.primeFactorsList.length < companionBound K := by
  have hc' : Clean (powerFloor X (companionExponent K)) t := hc
  rw [exponent_eq] at hc'
  exact Chen39CofactorRoughSupply.factor_count_lt_of_clean_power
    (by unfold companionBound; positivity) ht htX hc'

def rightSquareBad (X w : ℕ) : Finset ℕ :=
  largeSquareTail X 2 w ∪ largeSquareTail X 8 w

private theorem right_square_bad_card {X : ℕ} {κ : ℝ} (hX : 8 ≤ X)
    (hCut : (8:ℝ) ≤ (X:ℝ)^κ) :
    ((rightSquareBad X (powerFloor X κ)).card:ℝ) ≤ 8*(X:ℝ)^(1-κ) := by
  let R := powerFloor X κ
  let T := (X:ℝ)^κ
  have hXpos : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hT : 0<T := Real.rpow_pos_of_pos hXpos _
  have hR : T/2 ≤ (R:ℝ) := by
    have h : T<(R:ℝ)+1 := Nat.lt_floor_add_one _
    change 8≤T at hCut
    linarith only [hCut,h]
  have hRpos : 0<R := Nat.cast_pos.mp ((half_pos hT).trans_le hR)
  have hBound (s : ℕ) (hs : 0 < s) (hsX : s≤X) :
      ((largeSquareTail X s R).card:ℝ) ≤ 4*(X:ℝ)^(1-κ) := by
    calc
      _ ≤ ((X+s:ℕ):ℝ)/R := large_square_tail_card_le hs hRpos
      _ ≤ 2*(X:ℝ)/(T/2) := div_le_div₀ (by positivity)
        (by exact_mod_cast (show X+s≤2*X by omega)) (half_pos hT) hR
      _ = _ := by
        dsimp only [T]
        rw [div_div_eq_mul_div,show (2*(X:ℝ))*2=4*(X:ℝ) by ring,
          mul_div_assoc, Real.rpow_sub hXpos, Real.rpow_one]
  calc
    _ ≤ ((largeSquareTail X 2 R).card:ℝ)+ (largeSquareTail X 8 R).card := by
      exact_mod_cast (card_union_le (s:=largeSquareTail X 2 R) (t:=largeSquareTail X 8 R))
    _ ≤ _ := (add_le_add (hBound 2 (by decide) (by omega)) (hBound 8 (by decide) hX)).trans_eq (by ring)

theorem right_squarefree {X q w : ℕ} (hX : q ≤ X) (hw : 8 ≤ w) (h25 : ¬25∣q+8)
    (hq : Squarefree q) (ht : Squarefree (q+6))
    (hq₀ : Clean w q) (hq₂ : Clean w (q+2)) (hq₆ : Clean w (q+6))
    (hu : Clean w (stripFive (q+8))) (hBad : q∉rightSquareBad X w) :
    Squarefree (Chen39OneSidedSquarefree.rightProduct q) := by
  have hs₂ : Squarefree (q+2) := by
    refine Nat.squarefree_iff_prime_squarefree.mpr (fun r hp hd => ?_)
    by_cases hr : r≤w
    · exact hq₂ r (Nat.mem_primesLE.mpr ⟨hr,hp⟩) ((dvd_mul_right r r).trans hd)
    · exact hBad (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),r,by omega,
        by simpa only [pow_two] using hd⟩))
  have hs₈ : Squarefree (q+8) := by
    refine Nat.squarefree_iff_prime_squarefree.mpr (fun r hp hd => ?_)
    by_cases hr : r≤w
    · have hr₅ : r≠5 := by
        rintro rfl
        exact h25 hd
      have hd' := (prime_sq_dvd_stripFive_iff hp hr₅).mpr (by simpa only [pow_two] using hd)
      exact hu r (Nat.mem_primesLE.mpr ⟨hr,hp⟩) ((dvd_pow_self r (by decide : (2:ℕ)≠0)).trans hd')
    · exact hBad (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),r,by omega,
        by simpa only [pow_two] using hd⟩))
  have cp {i j : ℕ} (hi : i<j) (hj : j≤8) (hc : Clean w (q+i)) : (q+i).Coprime (q+j) :=
    ChenNearRightProductSquarefree.shift_coprime (M:=8) hi (by omega)
      (fun r hr h => hc r (Nat.mem_primesLE.mpr ⟨h.trans hw,hr⟩))
  have c₀ (j : ℕ) (h : 0<j) (h' : j≤8) : q.Coprime (q+j) := by
    simpa only [Nat.add_zero] using cp h h' (by simpa only [Nat.add_zero] using hq₀)
  have c₂ (j : ℕ) (h : 2<j) (h' : j≤8) := cp h h' hq₂
  exact ChenNearRightProductSquarefree.squarefree_of_join
    (ChenNearRightProductSquarefree.squarefree_of_join hq hs₂ (c₀ 2 (by decide) (by decide)))
    (ChenNearRightProductSquarefree.squarefree_of_join ht hs₈ (cp (by decide : 6<8) (by decide) hq₆))
    (((c₀ 6 (by decide) (by decide)).mul_right (c₀ 8 (by decide) (by decide))).symm.mul_right
       ((c₂ 6 (by decide) (by decide)).mul_right (c₂ 8 (by decide) (by decide))).symm).symm

private theorem candidate_into_right_row {K X n q : ℕ} (hX : 480 ≤ X) (hw : 8 ≤ sharedCut K X)
    (hn : n∈ChenPowerRows.window X) (hA : anchored K X n q) (ht : Squarefree (q+6))
    (ht₂ : (q+6).primeFactorsList.length≤2) (hBad : q∉rightSquareBad X (sharedCut K X)) :
    q ∈ (roughFiber X n (powerFloor X (companionExponent K))
      (rights (companionBound K) (91/1000) (companionExponent K) (fun _ _ => True)
        X (powerFloor X (companionExponent K)))).filter (fun s => s%1050=rightWheel n) := by
  let w := sharedCut K X
  obtain ⟨hW,hqP,hqRow,hqn,hq₀,hv,hu,hp,hp₂,hHigh⟩ := hA
  have hnI := mem_Icc.mp (mem_filter.mp hn).1
  have h6 := (mem_filter.mp hn).2
  have hWin : q∈Ioc (5*X/6) (7*X/8) := by
    obtain ⟨hL,hU⟩ := mem_Ioc.mp hW
    change q≤7*(5*X)/40 at hU
    exact mem_Ioc.mpr ⟨hL,by omega⟩
  have hNarrow : X+X/2<n ∧ n≤2*X := ⟨by omega,hnI.2⟩
  obtain ⟨_,hqC,hpC⟩ := narrow_row_geometry hX hNarrow hWin
  obtain ⟨hRows,_,_,_,_,_,_,_,_,h25⟩ := all_target_rows h6 hqn hqRow
  have hqX : q+8≤X := by have := (mem_Ioc.mp hWin).2; omega
  have hXr : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have hz : w ≤ powerFloor X (91/1000) := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hXr (exponent_le K))
  have hLowT : Clean w (q+6) := clean_mono hz hHigh
  have hSF := right_squarefree (by omega) hw h25 hqP.squarefree ht hq₀ hv hLowT hu hBad
  have hUpos : 0<stripFive (q+8) := Nat.pos_of_dvd_of_pos (stripFive_dvd _) (by omega)
  have hUX : stripFive (q+8)≤X := (Nat.le_of_dvd (by omega : 0<q+8) (stripFive_dvd _)).trans hqX
  have hvΩ := (reduced_companion_omega (K:=K) (by omega : 0<q+2) (by omega : q+2≤X) hv).le
  have huΩ := (reduced_companion_omega (K:=K) hUpos hUX hu).le
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨hqC,hW,hRows,hqP,hq₀,hv,hLowT,hu,hHigh,hv,hu,hSF,ht₂,hvΩ,huΩ,trivial⟩,
      hqn,hpC,hp,hp₂⟩,hqRow⟩

/-- Supply on the full target window, with all right data on the same q.
The companion cutoff and the two multiplicity bounds are fixed. -/
theorem exists_row_supply :
    ∃ K : ℕ, RowSupply (companionExponent K) (companionBound K) (91/1000)
      (companionExponent K) (fun _ _ => True) := by
  obtain ⟨K,c,hc,hCount⟩ := relative_true_prime_q_p2
  obtain ⟨v,hv,hDensity⟩ := commonDensity_inverse_log_lower
  let κ := companionExponent K
  let a := c/2
  have ha : 0<a := half_pos hc
  refine ⟨K,a,ha,?_⟩
  have hNat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hLg := Real.tendsto_log_atTop.comp hNat
  have hPow := (tendsto_rpow_atTop (exponent_pos K)).comp hNat
  have hTail := Chen39FixedCofactorSquarefree.absorb (exponent_pos K) (by norm_num : 0<(8:ℝ))
    (show 0<a*v by positivity)
  filter_upwards [hCount,hTail,cutoff_le_scale K,hLg.eventually_ge_atTop (1:ℝ),
    hPow.eventually_ge_atTop (8:ℝ),eventually_ge_atTop (480:ℕ)] with X hCount hTail hwX hLog hCut hX n hn
  let w := sharedCut K X
  let A := p2Candidates K X n
  let B := rightSquareBad X w
  have hw : 8≤w := Nat.le_floor hCut
  have hD := hDensity X n w (by omega) hwX hLog
  have hDebit : (B.card:ℝ) ≤ a*(X:ℝ)*commonDensity n w := by
    calc
      _ ≤ 8*(X:ℝ)^(1-κ) := right_square_bad_card (by omega) hCut
      _ ≤ (a*v)*(X:ℝ)/Real.log (X:ℝ)^6 := hTail
      _ = (a*(X:ℝ))*(v/Real.log (X:ℝ)^6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
  have hGone : ((A∩B).card:ℝ) ≤ B.card := Nat.cast_le.mpr (card_le_card inter_subset_right)
  have hCards : ((A\B).card:ℝ)+ (A∩B).card = A.card := by exact_mod_cast card_sdiff_add_card_inter A B
  have hN := (hCount n hn).1
  have hArith : a*(X:ℝ)*commonDensity n w ≤ ((A\B).card:ℝ) := by
    change c*(X:ℝ)*commonDensity n w ≤ (A.card:ℝ) at hN
    dsimp only [a] at hDebit ⊢
    linarith only [hDebit,hGone,hCards,hN]
  refine hArith.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro q hq
  obtain ⟨hqA,hqB⟩ := mem_sdiff.mp hq
  obtain ⟨hA,hT,hΩ⟩ := (hCount n hn).2 q hqA
  exact candidate_into_right_row hX hw hn hA hT hΩ hqB

/-- True left Chen and true right q, with q+6 squarefree P₂, on the
same representations outside a power-saving target exception set. -/
theorem whole_window_true_prime_q_p2 :
    ∃ (K Q : ℕ) (c ρ : ℝ), 0<c ∧ 0<ρ ∧ ρ<1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card:ℝ)≤(X:ℝ)^(1-ρ) ∧
        ∀ n ∈ ChenPowerRows.window X, n∉E →
          let Z := powerFloor X (companionExponent K)
          let w := ChenSquareSample.ChenMinor.smallCut (3*scale X) Q
          let S := Chen39DHRSevenTransfer.squarefreeFiber X n w
            (rights (companionBound K) (91/1000) (companionExponent K) (fun _ _ => True) X Z)
          c*(X:ℝ)/Real.log X^6≤(S.card:ℝ) ∧
          ∀ q ∈ S, n-q+q=n ∧ IsChen (n-q) ∧ Squarefree (fullProduct n q) ∧
            RightData (companionBound K) X Z q (91/1000) (companionExponent K) (fun _ _ => True) := by
  obtain ⟨K,hK⟩ := exists_row_supply
  obtain ⟨Q,c,ρ,hc,hρ,hρ₁,h⟩ := whole_window_transfer (exponent_pos K)
    ((exponent_le K).trans (by norm_num)) hK
  exact ⟨K,Q,c,ρ,hc,hρ,hρ₁,h⟩

end

end Chen39PrimeQForwardTransfer

#print axioms Chen39PrimeQForwardTransfer.exists_row_supply
#print axioms Chen39PrimeQForwardTransfer.whole_window_true_prime_q_p2

