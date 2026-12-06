import Chen39MixedBVRows
import Chen39CaiSwitchedRows

/-! A prime-weighted marked CRT estimate on the original right window. -/

namespace Chen39MixedBVWheel1050

open Finset Filter Chen39CofactorBVRows Chen39CofactorBVWeight
open Chen39CofactorBrunWeights Chen39CaiCRT GoldbachRoughFifth
open scoped Classical Topology
noncomputable section

private theorem wheel_coprime {p : ℕ} (hp : p.Prime) (h7 : 7 < p) :
    Nat.Coprime 1050 p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hd
  change p ∣ (2 * 3 * (5 * 5)) * 7 at hd
  have hSmall (a : ℕ) (ha : 0 < a) (ha7 : a ≤ 7) : ¬ p ∣ a :=
    Nat.not_dvd_of_pos_of_lt ha (ha7.trans_lt h7)
  simp only [hp.dvd_mul, hSmall 2 (by decide) (by decide), hSmall 3 (by decide) (by decide),
    hSmall 5 (by decide) (by decide), hSmall 7 (by decide) (by decide), or_self] at hd

def directRowError (X a : ℕ) (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ) : ℝ :=
  intersectionMass (wheelRow 1050 a (5 * X / 6) (7 * X / 8)) bvPrimeWeight
      (fun p q => (q : ZMod p) ∈ R p) s -
    ((((7 * X / 8 : ℕ) : ℝ) - ((5 * X / 6 : ℕ) : ℝ)) / ((1050 : ℕ).totient : ℝ)) *
      ∏ p ∈ s, primeLocalMass R p

/-- Absorb the fixed wheel into any positive power gap in a level cap. -/
theorem eventually_wheel_level {a θ : ℝ} (haθ : a < θ) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, (d : ℝ) ≤ (X : ℝ) ^ a →
      1050 * d ≤ ⌊(X : ℝ) ^ θ⌋₊ := by
  have hT := ((tendsto_rpow_atTop (sub_pos.mpr haθ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1050 : ℝ)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hT] with X hX hT
  intro d hd
  have hX₀ : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ (X : ℝ) ^ (θ - a) * (X : ℝ) ^ a :=
      mul_le_mul hT hd (Nat.cast_nonneg _) (Real.rpow_nonneg hX₀.le _)
    _ = _ := by rw [← Real.rpow_add hX₀]; congr 1; ring

set_option maxHeartbeats 1000000 in
/-- Uniform total absolute error for CRT tests on the actual log-weighted
prime variable q. The labels identify the sieve rows. Their values may all
be divisors of the same squarefree increment. -/
theorem eventually_original_direct_rows {ι : Type*} {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2)
    (k c A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ z ≤ X, ∀ n a : ℕ, a < 1050 → a.Coprime 1050 →
      ∀ (I : Finset ι) (s : ι → Finset ℕ) (label : ι → Fin k → ℕ)
        (R : (i : ι) → (p : ℕ) → Finset (ZMod p)) (w : ι → ℝ),
      Set.InjOn label (I : Set ι) →
      (∀ i ∈ I, s i ⊆ z.primesLE) →
      (∀ i ∈ I, ∀ p ∈ s i, 7 < p) →
      (∀ i ∈ I, ∀ p ∈ s i, R i p ⊆ reducedRoots n p 0) →
      (∀ i ∈ I, 1050 * (s i).prod id ≤ ⌊(X : ℝ) ^ θ⌋₊) →
      (∀ i ∈ I, ∀ j, label i j ∣ (s i).prod id) →
      (∀ i ∈ I, |w i| ≤ (c : ℝ) ^ (s i).card) →
      (∑ i ∈ I, |w i * directRowError X a (R i) (s i)|) ≤
        C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  obtain ⟨K, hK, hBV⟩ := Chen39MixedBVRows.marked_rows (ι := ι) hθ hhalf k c 5 A
  have hTimes : Tendsto (fun X : ℕ => 5 * X) atTop atTop := by
    apply tendsto_atTop.mpr
    intro L
    exact (eventually_ge_atTop L).mono fun X hX => by omega
  refine ⟨5 * K, by positivity, ?_⟩
  filter_upwards [hTimes.eventually hBV, eventually_ge_atTop (2 : ℕ)] with X hBV hX
  intro z hz n a ha haC I s label R w hInj hS h7 hR hLev hLab hW
  let d (i : ι) := (s i).prod id
  let err (i : ι) := directRowError X a (R i) (s i)
  have hXX : X ≤ 5 * X := by omega
  have hFloor : ⌊(X : ℝ) ^ θ⌋₊ ≤ ⌊((5 * X : ℕ) : ℝ) ^ θ⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hXX) hθ.le)
  have hEqU : 7 * (5 * X) / 40 = 7 * X / 8 := by omega
  have hLU : 5 * X / 6 ≤ 7 * X / 8 := by omega
  have hPrime (i : ι) (hi : i ∈ I) (p : ℕ) (hp : p ∈ s i) : p.Prime :=
    Nat.prime_of_mem_primesLE (hS i hi hp)
  have hFactors (i : ι) (hi : i ∈ I) : (d i).primeFactors = s i :=
    Nat.primeFactors_prod (hPrime i hi)
  have hMap (i : ι) (hi : i ∈ I) : d i ∈ bvModuli z ⌊((5 * X : ℕ) : ℝ) ^ θ⌋₊ 1050 := by
    refine mem_filter.mpr ⟨?_, (hLev i hi).trans hFloor⟩
    exact Nat.mem_divisors.mpr
      ⟨prod_dvd_prod_of_subset _ _ id (hS i hi), (prod_pos fun p hp =>
        (Nat.prime_of_mem_primesLE hp).pos).ne'⟩
  have hErr (i : ι) (hi : i ∈ I) :
      |err i| ≤ (5 : ℝ) ^ (d i).primeFactors.card * classError (5 * X / 6) (7 * X / 8) (1050 * d i) := by
    have hRow := wheel_row_intersection (R i) (s i) ha haC hLU
      (fun p hp => ⟨hPrime i hi p hp, wheel_coprime (hPrime i hi p hp) (h7 i hi p hp)⟩)
      (fun p hp v hv => reduced_roots_nonzero (hR i hi p hp hv))
    apply hRow.trans
    apply mul_le_mul_of_nonneg_right _ (classError_nonneg ..)
    rw [hFactors i hi, ← prod_const]
    apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    intro p hp
    have hCard := card_le_card (hR i hi p hp)
    rw [reduced_roots_count (h7 i hi p hp) (Or.inl rfl)] at hCard
    have hSix := (QuantRowsToJoint39FourMoment.rightRoots_local n p (hPrime i hi p hp)).1
    exact_mod_cast (show (R i p).card ≤ 5 by omega)
  have hSum := hBV z (hz.trans hXX) 1050 (by decide) I d label hInj hMap hLab
    (fun i => |w i|) (fun i => |err i|)
    (fun i hi => by simpa only [abs_abs, hFactors i hi] using hW i hi)
    (fun i hi => by simpa only [abs_abs, hEqU, Nat.cast_ofNat] using hErr i hi)
  have hNN : 0 ≤ ∑ i ∈ I, |w i| * |err i| :=
    sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg hNN] at hSum
  simp only [← abs_mul, err] at hSum
  refine hSum.trans ?_
  push_cast
  have hLog : Real.log (X : ℝ) ≤ Real.log (5 * (X : ℝ)) :=
    Real.log_le_log (by positivity) (by nlinarith only [Nat.cast_nonneg (α := ℝ) X])
  rw [show K * (5 * (X : ℝ)) = 5 * K * (X : ℝ) by ring]
  apply div_le_div_of_nonneg_left (by positivity)
    (pow_pos (Real.log_pos (by exact_mod_cast (show 1 < X by omega))) A)
  exact pow_le_pow_left₀ (Real.log_natCast_nonneg _) hLog A

set_option maxHeartbeats 1000000 in
/-- Read each endpoint from a separate scale of the existing BV theorem.
The estimate is uniform in the location of the window at scale X. -/
theorem eventually_comparable_class_error {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2)
    (r A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ L U : ℕ, X / 2 ≤ L → L ≤ U → U ≤ 2 * X → ∀ z ≤ X, ∀ W : ℕ, 0 < W →
      (∑ d ∈ bvModuli z ⌊(X : ℝ) ^ θ⌋₊ W,
        (r : ℝ) ^ d.primeFactors.card * classError L U (W * d)) ≤
          C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  obtain ⟨K, hK, hBV⟩ := Chen39MixedBV.weighted_class_error hθ hhalf r A
  obtain ⟨N, hBV⟩ := eventually_atTop.mp hBV
  refine ⟨24 * K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 2)] with X hX
  intro L U hLo hLU hUp z hz W hW
  let lowScale := 6 * L
  let highScale := 40 * U / 7 + 1
  have hN : N ≤ X := (le_max_left N 2).trans hX
  have hTwo : 2 ≤ X := (le_max_right N 2).trans hX
  have hLow₁ : X ≤ lowScale := by dsimp [lowScale]; omega
  have hLow₂ : lowScale ≤ 12 * X := by dsimp [lowScale]; omega
  have hHigh₁ : X ≤ highScale := by dsimp [highScale]; omega
  have hHigh₂ : highScale ≤ 12 * X := by dsimp [highScale]; omega
  let G := bvModuli z ⌊(X : ℝ) ^ θ⌋₊ W
  let cost (Y d : ℕ) := (r : ℝ) ^ d.primeFactors.card * classError (Y / 6) (7 * Y / 40) (W * d)
  have hCost (Y : ℕ) (hY : X ≤ Y) (hYX : Y ≤ 12 * X) :
      (∑ d ∈ G, cost Y d) ≤ 12 * K * (X : ℝ) / Real.log (X : ℝ) ^ A := by
    have hErr := hBV Y (hN.trans hY) z (hz.trans hY) W hW
    have hf : ⌊(X : ℝ) ^ θ⌋₊ ≤ ⌊(Y : ℝ) ^ θ⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hY) hθ.le)
    have hSub : G ⊆ bvModuli z ⌊(Y : ℝ) ^ θ⌋₊ W := fun d hd =>
      mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.trans hf⟩
    have hLog : Real.log (X : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by positivity) (Nat.cast_le.mpr hY)
    have hNum : K * (Y : ℝ) ≤ 12 * K * (X : ℝ) := by
      calc
        _ ≤ K * (12 * (X : ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hYX) hK.le
        _ = _ := by ring
    calc
      _ ≤ K * (Y : ℝ) / Real.log (Y : ℝ) ^ A :=
        (sum_le_sum_of_subset_of_nonneg hSub (fun d _ _ =>
          mul_nonneg (by positivity) (classError_nonneg ..))).trans hErr
      _ ≤ 12 * K * (X : ℝ) / Real.log (Y : ℝ) ^ A :=
        div_le_div_of_nonneg_right hNum (pow_nonneg (Real.log_natCast_nonneg _) _)
      _ ≤ _ :=
        div_le_div_of_nonneg_left (by positivity)
          (pow_pos (Real.log_pos (by exact_mod_cast (show 1 < X by omega))) A)
          (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hLog A)
  have hL : lowScale / 6 = L := by
    dsimp only [lowScale]
    omega
  have hU : 7 * highScale / 40 = U := by
    dsimp only [highScale]
    omega
  have hMajorant (m : ℕ) :
      classError L U m ≤
        classError (lowScale / 6) (7 * lowScale / 40) m +
          classError (highScale / 6) (7 * highScale / 40) m := by
    simp only [classError, hL, hU]
    linarith only [(OAI.LargePrimeGaps.endpointError (7 * lowScale / 40 : ℕ) m).coe_nonneg,
      (OAI.LargePrimeGaps.endpointError (highScale / 6 : ℕ) m).coe_nonneg,
      Chebyshev.theta_le_psi ((7 * lowScale / 40 : ℕ) : ℝ)]
  have h₁ := hCost lowScale hLow₁ hLow₂
  have h₂ := hCost highScale hHigh₁ hHigh₂
  calc
    _ ≤ ∑ d ∈ G, (cost lowScale d + cost highScale d) := by
      apply sum_le_sum
      intro d _
      simp only [cost, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hMajorant (W * d)) (by positivity)
    _ = _ := sum_add_distrib
    _ ≤ _ := by
      calc
        _ ≤ 12 * K * (X : ℝ) / Real.log (X : ℝ) ^ A +
              12 * K * (X : ℝ) / Real.log (X : ℝ) ^ A := add_le_add h₁ h₂
        _ = _ := by ring

/-- The prime-error budget at either fixed shift of the right window. -/
theorem eventually_shifted_class_error {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2)
    (j r A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ z ≤ X, ∀ W : ℕ, 0 < W →
      (∑ d ∈ bvModuli z ⌊(X : ℝ) ^ θ⌋₊ W,
        (r : ℝ) ^ d.primeFactors.card * classError (5 * X / 6 + j) (7 * X / 8 + j) (W * d)) ≤
          C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  obtain ⟨C, hC, hBV⟩ := eventually_comparable_class_error hθ hhalf r A
  refine ⟨C, hC, ?_⟩
  filter_upwards [hBV, eventually_ge_atTop (j + 2)] with X hBV hX
  exact hBV (5 * X / 6 + j) (7 * X / 8 + j) (by omega) (by omega) (by omega)

theorem mem_reflected_window_iff {X n p : ℕ} (hn : 7 * X / 8 < n) (hp : p ≤ n) :
    n - p ∈ Ioc (5 * X / 6) (7 * X / 8) ↔
      p ∈ Ioc (n - (7 * X / 8) - 1) (n - (5 * X / 6) - 1) := by
  rw [mem_Ioc, mem_Ioc]
  omega

/-- The exact reflected window for the left prime variable p=n-q. -/
theorem eventually_reflected_class_error {θ : ℝ} (hθ : 0 < θ) (hhalf : θ < 1/2)
    (r A : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ n : ℕ, X + X / 2 < n → n ≤ 2 * X → ∀ z ≤ X, ∀ W : ℕ, 0 < W →
      (∑ d ∈ bvModuli z ⌊(X : ℝ) ^ θ⌋₊ W,
        (r : ℝ) ^ d.primeFactors.card *
          classError (n - (7 * X / 8) - 1) (n - (5 * X / 6) - 1) (W * d)) ≤
          C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  obtain ⟨C, hC, hBV⟩ := eventually_comparable_class_error hθ hhalf r A
  refine ⟨C, hC, hBV.mono ?_⟩
  intro X hBV n hn hTop
  exact hBV (n - (7 * X / 8) - 1) (n - (5 * X / 6) - 1) (by omega) (by omega) (by omega)

#print axioms eventually_wheel_level
#print axioms eventually_comparable_class_error
#print axioms eventually_shifted_class_error
#print axioms eventually_reflected_class_error
#print axioms mem_reflected_window_iff
#print axioms eventually_original_direct_rows

end
end Chen39MixedBVWheel1050
