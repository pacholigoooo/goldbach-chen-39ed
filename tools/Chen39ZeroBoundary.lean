import ChenZeroTransfer
import Chen39NextPositive

/-!
# Right-endpoint restrictions for the one-sided zero-representation estimate
-/

namespace Chen39ZeroBoundary

open Finset Filter
open ChenZeroTransfer ChenSquareSample ChenSquareSample.ChenMinor
open Sol39ChenObstruction
open scoped Classical Topology

noncomputable def adaptiveLevel (N : ℕ) (κ σ : ℝ) : ℝ :=
  (N : ℝ) ^ ((1 - 2 * κ + σ) / 2) * Real.sqrt (max 1 ((endpoints N).card : ℝ))

noncomputable def adaptiveLowTargets (X : ℕ) (κ σ : ℝ) (m v : ℕ → ℝ) : Finset ℕ :=
  (window X).filter (fun n => surplus (scale X) m v n < adaptiveLevel (scale X) κ σ)

private noncomputable def adaptiveHighFailures (X : ℕ) (κ σ : ℝ) (m v : ℕ → ℝ) : Finset ℕ :=
  (failures X).filter (fun n => adaptiveLevel (scale X) κ σ ≤ surplus (scale X) m v n)

private theorem endpoints_card_le (N : ℕ) : (endpoints N).card ≤ N := by
  have h := card_le_card (filter_subset (fun q => IsChen q ∧ IsChen (q + 6)) (Ioc N (2 * N)))
  simpa only [endpoints, Nat.card_Ioc, show 2 * N - N = N by omega] using h

private theorem adaptive_level_pos {N : ℕ} (hN : 0 < (N : ℝ)) (κ σ : ℝ) : 0 < adaptiveLevel N κ σ :=
  mul_pos (Real.rpow_pos_of_pos hN _) (Real.sqrt_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)))

private theorem adaptive_level_sq (N : ℕ) (κ σ : ℝ) :
    adaptiveLevel N κ σ ^ 2 = (N : ℝ) ^ (1 - 2 * κ + σ) * max 1 ((endpoints N).card : ℝ) := by
  rw [adaptiveLevel, mul_pow, Real.sq_sqrt (zero_le_one.trans (le_max_left _ _)),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  congr 2
  push_cast
  ring

private theorem adaptive_energy_identity {N : ℕ} (hx : 0 < (N : ℝ)) (κ σ : ℝ) :
    ((N : ℝ) ^ (1 - κ)) ^ 2 * max 1 ((endpoints N).card : ℝ) =
      (N : ℝ) ^ (1 - σ) * adaptiveLevel N κ σ ^ 2 := by
  rw [adaptive_level_sq, ← Real.rpow_mul_natCast hx.le, ← mul_assoc, ← Real.rpow_add hx]
  congr 2
  push_cast
  ring

private theorem scale_bounds {X : ℕ} (hX : 20 ≤ X) : 5 ≤ scale X ∧ (scale X : ℝ) ≤ X := by
  constructor
  · unfold scale; omega
  · exact_mod_cast (show scale X ≤ X by unfold scale; omega)

private theorem window_le_range {X : ℕ} (hX : 20 ≤ X) : window X ⊆ range (4 * scale X + 1) := by
  intro n hn
  have h := (mem_Icc.mp (mem_filter.mp hn).1).2
  apply mem_range.mpr
  unfold scale
  omega

theorem adaptive_level_le_original {N : ℕ} (hN : 0 < N) (κ : ℝ) :
    adaptiveLevel N κ κ ≤ level N κ := by
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hOne : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hCap : max 1 ((endpoints N).card : ℝ) ≤ N :=
    max_le hOne (Nat.cast_le.mpr (endpoints_card_le N))
  apply (sq_le_sq₀ (adaptive_level_pos hx κ κ).le (Real.rpow_nonneg hx.le _)).mp
  change adaptiveLevel N κ κ ^ 2 ≤ ((N : ℝ) ^ (1 - κ / 2)) ^ 2
  rw [adaptive_level_sq, ← Real.rpow_mul_natCast hx.le]
  calc
    _ ≤ (N : ℝ) ^ (1 - 2 * κ + κ) * (N : ℝ) := mul_le_mul_of_nonneg_left hCap (by positivity)
    _ = _ := by
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hx]
      congr 1
      push_cast
      ring

theorem adaptive_low_subset_original {X : ℕ} (hX : 20 ≤ X) (κ : ℝ) (m v : ℕ → ℝ) :
    adaptiveLowTargets X κ κ m v ⊆ lowTargets X κ m v := by
  intro n hn
  obtain ⟨hWin, hSur⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hWin, hSur.trans_le (adaptive_level_le_original (by have := (scale_bounds hX).1; omega) κ)⟩

/-- Using the exact energy of the right endpoint set gives a lower required model threshold. -/
theorem failures_le_adaptive_low_add_power {X : ℕ} (hX : 20 ≤ X) {κ e σ : ℝ} (hσ : σ ≤ 1)
    {ν m u v : ℕ → ℝ} (hb : SieveBlock (scale X) κ e ν m u v) :
    ((failures X).card : ℝ) ≤ ((adaptiveLowTargets X κ σ m v).card : ℝ) + (X : ℝ) ^ (1 - σ) := by
  let N := scale X
  let A := adaptiveHighFailures X κ σ m v
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr (by have := (scale_bounds hX).1; omega)
  have hSub : A ⊆ range (4 * N + 1) := by
    intro n hn
    obtain ⟨hnFail, _⟩ := mem_filter.mp hn
    obtain ⟨hI, h₆, _⟩ := mem_filter.mp hnFail
    exact window_le_range hX (mem_filter.mpr ⟨hI, h₆⟩)
  have hNo (n : ℕ) (hn : n ∈ A) : ¬ ChenZeroTransfer.Shared n :=
    (mem_filter.mp (mem_filter.mp hn).1).2.2
  have hLevel := adaptive_level_pos hx κ σ
  have hLo : (A.card : ℝ) * adaptiveLevel N κ σ ^ 2 ≤ ∑ n ∈ A, (max 0 (surplus N m v n)) ^ 2 := by
    calc
      _ = ∑ _n ∈ A, adaptiveLevel N κ σ ^ 2 := by simp
      _ ≤ _ := sum_le_sum fun n hn => pow_le_pow_left₀ hLevel.le
        ((mem_filter.mp hn).2.trans (le_max_right 0 (surplus N m v n))) 2
  have hS := hLo.trans ((square_surplus_on_failures hb A hSub hNo).trans
    (mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) ((endpoints N).card : ℝ)) (sq_nonneg _)))
  rw [adaptive_energy_identity hx κ σ] at hS
  have hHigh : (A.card : ℝ) ≤ (X : ℝ) ^ (1 - σ) :=
    (le_of_mul_le_mul_right hS (pow_pos hLevel 2)).trans
      (Real.rpow_le_rpow hx.le (scale_bounds hX).2 (sub_nonneg.mpr hσ))
  have hCover : failures X ⊆ adaptiveLowTargets X κ σ m v ∪ A := by
    intro n hn
    obtain ⟨hI, h₆, _⟩ := mem_filter.mp hn
    by_cases h : surplus (scale X) m v n < adaptiveLevel (scale X) κ σ
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hI, h₆⟩, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, le_of_not_gt h⟩)
  have hCards : ((failures X).card : ℝ) ≤ ((adaptiveLowTargets X κ σ m v).card : ℝ) + (A.card : ℝ) := by
    exact_mod_cast (card_le_card hCover).trans (card_union_le _ _)
  linarith only [hCards, hHigh]

def AdaptiveModelEstimate : Prop :=
  ∃ κ σ η C : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < σ ∧ σ < 1 ∧ 0 < η ∧ 0 < C ∧
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ ν m u v, SieveBlock (scale X) κ (κ / 8) ν m u v ∧
      ((adaptiveLowTargets X κ σ m v).card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

theorem adaptive_of_model_estimate (h : ModelEstimate) : AdaptiveModelEstimate := by
  obtain ⟨κ, η, C, hκ, hκ₁, hη, hC, X₀, hM⟩ := h
  refine ⟨κ, κ, η, C, hκ, hκ₁, hκ, by linarith, hη, hC, max X₀ 20, ?_⟩
  intro X hX
  obtain ⟨ν, m, u, v, hB, hLow⟩ := hM X ((le_max_left _ _).trans hX)
  have hCard := card_le_card (adaptive_low_subset_original ((le_max_right _ _).trans hX) κ m v)
  exact ⟨ν, m, u, v, hB, (Nat.cast_le.mpr hCard).trans hLow⟩

theorem frozen_of_adaptive_model_estimate (h : AdaptiveModelEstimate) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((failures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, σ, η, C, _, _, hσ, hσ₁, hη, hC, X₀, hM⟩ := h
  let δ := min σ η
  refine ⟨δ, C + 1, lt_min hσ hη, (min_le_left σ η).trans_lt hσ₁, by positivity,
    max X₀ 20, ?_⟩
  intro X hX
  have h20 := (le_max_right X₀ 20).trans hX
  obtain ⟨ν, m, u, v, hB, hLow⟩ := hM X ((le_max_left _ _).trans hX)
  have hOne : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hSig := Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_left σ η) (1 : ℝ))
  have hEta := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_right σ η) (1 : ℝ))) hC.le
  linarith only [failures_le_adaptive_low_add_power h20 hσ₁.le hB, hLow, hSig, hEta]

#print axioms frozen_of_adaptive_model_estimate

/-- The actual gap-six Chen endpoints in the calibrated block that satisfy a lifted prime triple. -/
noncomputable def liftedInBlock (N : ℕ) : Finset ℕ := (endpoints N).filter LiftedTriple

noncomputable def branch17 (N : ℕ) : Finset ℕ := (liftedInBlock N).filter (fun q => q % 30 = 17)

/-- The residue restriction of the original rough left sieve weight at the prime five. -/
def CleanModFiveWeight (ν : ℕ → ℝ) : Prop := ∀ p, ν p ≠ 0 → p % 5 ≠ 0 ∧ p % 5 ≠ 3

private theorem genuine_weight_zero_outside {N : ℕ} {κ e : ℝ} {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) (p : ℕ) (hp : p ∉ Ioc N (2 * N)) : ν p = 0 := by
  linarith only [(hb.1 p).1, (hb.1 p).2, (hb.2.2.2.1 p hp).2]

private theorem genuine_weight_le {N : ℕ} {κ e : ℝ} {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) (p : ℕ) : ν p ≤ (N : ℝ) ^ e := by
  by_cases hp : p ∈ Ioc N (2 * N)
  · exact (le_add_of_nonneg_right (hb.1 p).2).trans
      ((le_abs_self _).trans (hb.2.2.2.2.1 p hp).2)
  · rw [genuine_weight_zero_outside hb p hp]
    positivity

private theorem active_endpoint_lifted {N n q : ℕ} (hN : 5 ≤ N) (hn : n % 30 = 16)
    {κ e : ℝ} {ν m u v : ℕ → ℝ} (hb : SieveBlock N κ e ν m u v)
    (hq : q ∈ endpoints N) (hqn : q ≤ n) (hLeft : ν (n - q) ≠ 0) : q ∈ liftedInBlock N := by
  obtain ⟨hqInt, hqChen, hqSix⟩ := mem_filter.mp hq
  have hpInt : n - q ∈ Ioc N (2 * N) := by
    by_contra hp
    exact hLeft (genuine_weight_zero_outside hb _ hp)
  have hpLarge : 5 < n - q := hN.trans_lt (mem_Ioc.mp hpInt).1
  have hqLarge : 5 < q := hN.trans_lt (mem_Ioc.mp hqInt).1
  exact mem_filter.mpr ⟨hq, lifted_of_representation hn (hb.2.1 _ hLeft).2.1 hpLarge hqLarge
    ⟨hqChen, hqSix⟩ (by omega)⟩

private theorem active_endpoint_branch17 {N n q : ℕ} (hN : 5 ≤ N) (hn : n % 30 = 16)
    {κ e : ℝ} {ν m u v : ℕ → ℝ} (hb : SieveBlock N κ e ν m u v)
    (hClean : CleanModFiveWeight ν) (hq : q ∈ endpoints N)
    (hqn : q ≤ n) (hLeft : ν (n - q) ≠ 0) : q ∈ branch17 N := by
  have hLift := active_endpoint_lifted hN hn hb hq hqn hLeft
  have hp := (hClean (n - q) hLeft).2
  refine mem_filter.mpr ⟨hLift, ?_⟩
  rcases (mem_filter.mp hLift).2 with ⟨a, heq, _⟩ | ⟨a, heq, _⟩ <;> omega

private theorem pairValue_right_sum (n : ℕ) (f g : ℕ → ℝ) :
    pairValue n f g = ∑ q ∈ range (n + 1), g q * f (n - q) := by
  unfold pairValue
  rw [← sum_range_reflect (fun q => g q * f (n - q)) (n + 1)]
  apply sum_congr rfl
  intro q hq
  have hle := Nat.lt_succ_iff.mp (mem_range.mp hq)
  rw [show n + 1 - 1 - q = n - q by omega, show n - (n - q) = q by omega, mul_comm]

private theorem pairValue_restrict_endpoints {N n : ℕ} {ν : ℕ → ℝ} {Q : Finset ℕ}
    (hSub : Q ⊆ endpoints N)
    (hQ : ∀ q ∈ endpoints N, q ≤ n → ν (n - q) ≠ 0 → q ∈ Q) :
    pairValue n ν (endpointWeight N) = ∑ q ∈ (range (n + 1)).filter (· ∈ Q), ν (n - q) := by
  rw [pairValue_right_sum, sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases hIn : q ∈ Q
  · simp [hIn, endpointWeight, hSub hIn]
  · by_cases hEndpoint : q ∈ endpoints N
    · have hZero : ν (n - q) = 0 := by
        by_contra h
        exact hIn (hQ q hEndpoint (Nat.lt_succ_iff.mp (mem_range.mp hq)) h)
      simp [hIn, hZero]
    · simp [hIn, endpointWeight, hEndpoint]

/-- In the residue-sixteen class, a left weight rough at five can only use the genuine first triple. -/
theorem genuine_pair_eq_branch17_sum {N n : ℕ} (hN : 5 ≤ N) (hn : n % 30 = 16)
    {κ e : ℝ} {ν m u v : ℕ → ℝ} (hb : SieveBlock N κ e ν m u v) (hClean : CleanModFiveWeight ν) :
    pairValue n ν (endpointWeight N) = ∑ q ∈ (range (n + 1)).filter (· ∈ branch17 N), ν (n - q) :=
  pairValue_restrict_endpoints ((filter_subset _ _).trans (filter_subset _ _))
    (fun _ hq hqn hLeft => active_endpoint_branch17 hN hn hb hClean hq hqn hLeft)

private theorem capacity_of_endpoint_restriction {N n : ℕ} {κ e : ℝ} {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) (Q : Finset ℕ)
    (hValue : pairValue n ν (endpointWeight N) = ∑ q ∈ (range (n + 1)).filter (· ∈ Q), ν (n - q)) :
    pairValue n ν (endpointWeight N) ≤ (Q.card : ℝ) * (N : ℝ) ^ e := by
  rw [hValue]
  calc
    _ ≤ ∑ _q ∈ (range (n + 1)).filter (· ∈ Q), (N : ℝ) ^ e :=
      sum_le_sum (fun q _ => genuine_weight_le hb (n - q))
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr (card_le_card (fun q hq => (mem_filter.mp hq).2))

private theorem genuine_pair_le_lifted_capacity {N n : ℕ} (hN : 5 ≤ N) (hn : n % 30 = 16)
    {κ e : ℝ} {ν m u v : ℕ → ℝ} (hb : SieveBlock N κ e ν m u v) :
    pairValue n ν (endpointWeight N) ≤ ((liftedInBlock N).card : ℝ) * (N : ℝ) ^ e :=
  capacity_of_endpoint_restriction hb (liftedInBlock N) (pairValue_restrict_endpoints (filter_subset _ _)
    (fun _ hq hqn hLeft => active_endpoint_lifted hN hn hb hq hqn hLeft))

private theorem model_add_error_le_genuine {N n : ℕ} {κ e : ℝ} {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) :
    surplus N m v n + pairValue n u (endpointWeight N) ≤ pairValue n ν (endpointWeight N) := by
  obtain ⟨hNonneg, _, hMinor, hOut, _, _, _⟩ := hb
  have hPoint (p : ℕ) : leftModel N m v p + u p ≤ ν p := by
    by_cases hp : p ∈ Ioc N (2 * N)
    · simp only [leftModel, hp, ite_true]
      linarith only [hMinor p]
    · simp only [leftModel, hp, ite_false, (hOut p hp).1, zero_add]
      exact (hNonneg p).1
  have hWeight (q : ℕ) : 0 ≤ endpointWeight N q := by
    unfold endpointWeight
    split <;> norm_num
  simp only [surplus, pairValue, ← sum_add_distrib, ← add_mul]
  exact sum_le_sum (fun p _ => mul_le_mul_of_nonneg_right (hPoint p) (hWeight _))

private theorem right_weight_energy (N : ℕ) :
    ∑ q ∈ Ioc N (2 * N), (endpointWeight N q) ^ 2 = ((endpoints N).card : ℝ) := by
  simp only [endpointWeight, ite_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [← sum_filter]
  have hSets : (Ioc N (2 * N)).filter (· ∈ endpoints N) = endpoints N := by
    ext q
    simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hq => (mem_filter.mp hq).1
  rw [hSets]
  simp

private noncomputable def largeErrorTargets (N : ℕ) (s : ℝ) (u : ℕ → ℝ) : Finset ℕ :=
  (range (4 * N + 1)).filter (fun n => s ≤ |pairValue n u (endpointWeight N)|)

private theorem large_error_energy {N : ℕ} {κ e s : ℝ} (hs : 0 ≤ s) {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) :
    ((largeErrorTargets N s u).card : ℝ) * s ^ 2 ≤
      ((N : ℝ) ^ (1 - κ)) ^ 2 * ((endpoints N).card : ℝ) := by
  have hOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : endpointWeight N q = 0 := by
    have h : q ∉ endpoints N := fun h => hq (mem_filter.mp h).1
    simp [endpointWeight, h]
  have hL2 := Chen39NextPositive.block_convolution_energy N u (endpointWeight N)
    (fun p hp => (hb.2.2.2.1 p hp).1) hOut hb.2.2.2.2.2.1
  rw [right_weight_energy] at hL2
  calc
    _ = ∑ _n ∈ largeErrorTargets N s u, s ^ 2 := by simp
    _ ≤ ∑ n ∈ largeErrorTargets N s u, (pairValue n u (endpointWeight N)) ^ 2 := by
      apply sum_le_sum
      intro n hn
      simpa only [sq_abs] using pow_le_pow_left₀ hs (mem_filter.mp hn).2 2
    _ ≤ ∑ n ∈ range (4 * N + 1), (pairValue n u (endpointWeight N)) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hL2

private theorem large_error_level_card {X : ℕ} (hX : 20 ≤ X) {κ e : ℝ} (hκ : κ ≤ 1 / 4)
    {ν m u v : ℕ → ℝ} (hb : SieveBlock (scale X) κ e ν m u v) :
    ((largeErrorTargets (scale X) (level (scale X) κ / 2) u).card : ℝ) ≤ 4 * (X : ℝ) ^ (1 - κ) := by
  let N := scale X
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by have := (scale_bounds hX).1; omega)
  have hLevel : (0 : ℝ) < level N κ / 2 := div_pos (Real.rpow_pos_of_pos hN _) (by norm_num)
  have hPow : ((N : ℝ) ^ (1 - κ)) ^ 2 * (N : ℝ) = (4 * (N : ℝ) ^ (1 - κ)) * (level N κ / 2) ^ 2 := by
    change _ = _ * (((N : ℝ) ^ (1 - κ / 2)) / 2) ^ 2
    calc
      _ = (N : ℝ) ^ (((1 - κ) + (1 - κ)) + 1) := by
        rw [Real.rpow_add hN, Real.rpow_add hN, Real.rpow_one, sq]
      _ = (N : ℝ) ^ ((1 - κ) + ((1 - κ / 2) + (1 - κ / 2))) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hN, Real.rpow_add hN]; ring
  have hBound := (large_error_energy hLevel.le hb).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (endpoints_card_le N)) (sq_nonneg _))
  rw [hPow] at hBound
  exact (le_of_mul_le_mul_right hBound (pow_pos hLevel 2)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le (scale_bounds hX).2 (by linarith)) (by norm_num))

private theorem large_error_adaptive_card {X : ℕ} (hX : 20 ≤ X) {κ e σ : ℝ} (hσ : σ ≤ 1)
    {ν m u v : ℕ → ℝ} (hb : SieveBlock (scale X) κ e ν m u v) :
    ((largeErrorTargets (scale X) (adaptiveLevel (scale X) κ σ / 2) u).card : ℝ) ≤
      4 * (X : ℝ) ^ (1 - σ) := by
  let N := scale X
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (by have := (scale_bounds hX).1; omega)
  have hLevel := div_pos (adaptive_level_pos hN κ σ) (show (0 : ℝ) < 2 by norm_num)
  have hBound := (large_error_energy hLevel.le hb).trans (mul_le_mul_of_nonneg_left
    (le_max_right (1 : ℝ) ((endpoints N).card : ℝ)) (sq_nonneg _))
  rw [adaptive_energy_identity hN κ σ] at hBound
  have hIdentity : (N : ℝ) ^ (1 - σ) * adaptiveLevel N κ σ ^ 2 =
      (4 * (N : ℝ) ^ (1 - σ)) * (adaptiveLevel N κ σ / 2) ^ 2 := by ring
  rw [hIdentity] at hBound
  exact (le_of_mul_le_mul_right hBound (pow_pos hLevel 2)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le (scale_bounds hX).2 (sub_nonneg.mpr hσ)) (by norm_num))

private theorem saving_eventually_small {η : ℝ} (hη : 0 < η) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, C * (X : ℝ) ^ (1 - η) ≤ (X : ℝ) / 1000 := by
  have hGrow := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hGrow.eventually_ge_atTop (1000 * C)] with X hX hLarge
  have hPos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hProduct := mul_le_mul_of_nonneg_left hLarge (Real.rpow_nonneg hPos.le (1 - η))
  have hIdentity : (X : ℝ) ^ (1 - η) * (X : ℝ) ^ η = X := by
    rw [← Real.rpow_add hPos, sub_add_cancel, Real.rpow_one]
  calc
    _ = ((X : ℝ) ^ (1 - η) * (1000 * C)) / 1000 := by ring
    _ ≤ (X : ℝ) / 1000 := div_le_div_of_nonneg_right (hProduct.trans_eq hIdentity) (by norm_num)

private theorem eventually_genuine_target_at_level {κ η γ C : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (s : ℕ → ℝ) (hErrorCard : ∀ X ≥ 20, ∀ ν m u v, SieveBlock (scale X) κ (κ / 8) ν m u v →
      ((largeErrorTargets (scale X) (s X / 2) u).card : ℝ) ≤ 4 * (X : ℝ) ^ (1 - γ)) :
    ∀ᶠ X : ℕ in atTop, ∀ ν m u v, SieveBlock (scale X) κ (κ / 8) ν m u v →
      (((window X).filter (fun n => surplus (scale X) m v n < s X)).card : ℝ) ≤ C * (X : ℝ) ^ (1 - η) →
      ∃ n ∈ ChenInverseMomentBoundary.matchedSixteen X,
        s X / 2 ≤ pairValue n ν (endpointWeight (scale X)) := by
  filter_upwards [eventually_ge_atTop (20 : ℕ), ChenInverseMomentBoundary.eventually_many_matched_sixteen,
    saving_eventually_small hη C, saving_eventually_small hγ 4] with X h20 hMany hSmall hError
  intro ν m u v hb hLow
  let A := ChenInverseMomentBoundary.matchedSixteen X
  let B := (window X).filter (fun n => surplus (scale X) m v n < s X)
  let D := largeErrorTargets (scale X) (s X / 2) u
  have hD : (D.card : ℝ) ≤ (X : ℝ) / 1000 := (hErrorCard X h20 ν m u v hb).trans hError
  have hUnion : ((B ∪ D).card : ℝ) ≤ (B.card : ℝ) + (D.card : ℝ) := by exact_mod_cast card_union_le B D
  have hPos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hFewer : (B ∪ D).card < A.card := by
    exact_mod_cast (show ((B ∪ D).card : ℝ) < (A.card : ℝ) by
      linarith only [hUnion, hLow.trans hSmall, hD, hMany, hPos])
  obtain ⟨n, hn, hNo⟩ := exists_mem_notMem_of_card_lt_card hFewer
  have hnWindow : n ∈ window X := by
    obtain ⟨hIn, hResidue⟩ := mem_filter.mp (mem_filter.mp hn).1
    exact mem_filter.mpr ⟨hIn, by omega⟩
  have hSurplus : s X ≤ surplus (scale X) m v n := by
    by_contra! h
    exact hNo (mem_union_left _ (mem_filter.mpr ⟨hnWindow, h⟩))
  have hErr : |pairValue n u (endpointWeight (scale X))| < s X / 2 := by
    by_contra! h
    exact hNo (mem_union_right _ (mem_filter.mpr ⟨window_le_range h20 hnWindow, h⟩))
  exact ⟨n, hn, by
    have hLower := (neg_le_abs (pairValue n u (endpointWeight (scale X)))).trans_lt hErr
    linarith only [hSurplus, hLower, model_add_error_le_genuine (n := n) hb]⟩

private theorem eventually_genuine_target {κ η C : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 4) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ ν m u v, SieveBlock (scale X) κ (κ / 8) ν m u v →
      ((lowTargets X κ m v).card : ℝ) ≤ C * (X : ℝ) ^ (1 - η) →
      ∃ n ∈ ChenInverseMomentBoundary.matchedSixteen X,
        level (scale X) κ / 2 ≤ pairValue n ν (endpointWeight (scale X)) :=
  eventually_genuine_target_at_level hκ hη (fun X => level (scale X) κ)
    (fun _ h20 _ _ _ _ hb => large_error_level_card h20 hκ₁ hb)

private theorem power_count_of_capacity {N : ℕ} (hN : 0 < N) (κ : ℝ) {L : ℝ}
    (h : level N κ / 2 ≤ L * (N : ℝ) ^ (κ / 8)) : (N : ℝ) ^ (1 - 5 * κ / 8) / 2 ≤ L := by
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hId : ((N : ℝ) ^ (1 - 5 * κ / 8) / 2) * (N : ℝ) ^ (κ / 8) = level N κ / 2 := by
    rw [div_mul_eq_mul_div, ← Real.rpow_add hx]
    change _ / 2 = (N : ℝ) ^ (1 - κ / 2) / 2
    rw [show 1 - 5 * κ / 8 + κ / 8 = 1 - κ / 2 by ring]
  rw [← hId] at h
  exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos hx _)

/-- A high model surplus on almost every target forces a power-size supply of genuine lifted triples
    in every sufficiently large calibrated interval. -/
theorem model_forces_lifted_count (h : ModelEstimate) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ᶠ X : ℕ in atTop,
      (scale X : ℝ) ^ (1 - 5 * κ / 8) / 2 ≤ ((liftedInBlock (scale X)).card : ℝ) := by
  obtain ⟨κ, η, C, hκ, hκ₁, hη, _, X₀, hModel⟩ := h
  refine ⟨κ, hκ, hκ₁, ?_⟩
  filter_upwards [eventually_ge_atTop (20 : ℕ), eventually_ge_atTop X₀,
    eventually_genuine_target (C := C) hκ hκ₁ hη] with X h20 hStart hGood
  obtain ⟨ν, m, u, v, hb, hLow⟩ := hModel X hStart
  obtain ⟨n, hn, hValue⟩ := hGood ν m u v hb hLow
  have hN := (scale_bounds h20).1
  have hResidue : n % 30 = 16 := (mem_filter.mp (mem_filter.mp hn).1).2
  exact power_count_of_capacity (by omega) κ (hValue.trans (genuine_pair_le_lifted_capacity hN hResidue hb))

/-- The same consequence in the first branch, when the left weight uses its genuine mod-five sieve restriction. -/
theorem rough_model_forces_branch17_count
    (h : ∃ κ η C : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < η ∧ 0 < C ∧ ∃ X₀ : ℕ,
      ∀ X ≥ X₀, ∃ ν m u v, SieveBlock (scale X) κ (κ / 8) ν m u v ∧ CleanModFiveWeight ν ∧
        ((lowTargets X κ m v).card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ ∀ᶠ X : ℕ in atTop,
      (scale X : ℝ) ^ (1 - 5 * κ / 8) / 2 ≤ ((branch17 (scale X)).card : ℝ) := by
  obtain ⟨κ, η, C, hκ, hκ₁, hη, _, X₀, hModel⟩ := h
  refine ⟨κ, hκ, hκ₁, ?_⟩
  filter_upwards [eventually_ge_atTop (20 : ℕ), eventually_ge_atTop X₀,
    eventually_genuine_target (C := C) hκ hκ₁ hη] with X h20 hStart hGood
  obtain ⟨ν, m, u, v, hb, hClean, hLow⟩ := hModel X hStart
  obtain ⟨n, hn, hValue⟩ := hGood ν m u v hb hLow
  have hN := (scale_bounds h20).1
  have hResidue : n % 30 = 16 := (mem_filter.mp (mem_filter.mp hn).1).2
  exact power_count_of_capacity (by omega) κ (hValue.trans (capacity_of_endpoint_restriction hb _
    (genuine_pair_eq_branch17_sum hN hResidue hb hClean)))

#print axioms genuine_pair_eq_branch17_sum
#print axioms model_forces_lifted_count
#print axioms rough_model_forces_branch17_count

private theorem adaptive_count_of_capacity {N : ℕ} (hN : 0 < N) (κ σ : ℝ) {L : ℝ}
    (hCap : L ≤ ((endpoints N).card : ℝ))
    (h : adaptiveLevel N κ σ / 2 ≤ L * (N : ℝ) ^ (κ / 8)) :
    (N : ℝ) ^ (1 - 9 * κ / 4 + σ) / 4 ≤ L := by
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hLevel : 0 < adaptiveLevel N κ σ / 2 := div_pos (adaptive_level_pos hx κ σ) (by norm_num)
  have hL : 0 < L := pos_of_mul_pos_left (hLevel.trans_le h) (by positivity)
  have hSelected := pow_le_pow_left₀ hLevel.le h 2
  have hSquared : (N : ℝ) ^ (1 - 2 * κ + σ) * L ≤ 4 * (L * (N : ℝ) ^ (κ / 8)) ^ 2 := by
    calc
      _ ≤ _ * max 1 ((endpoints N).card : ℝ) := mul_le_mul_of_nonneg_left
        (hCap.trans (le_max_right _ _)) (by positivity)
      _ = adaptiveLevel N κ σ ^ 2 := (adaptive_level_sq N κ σ).symm
      _ = 4 * (adaptiveLevel N κ σ / 2) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSelected (by norm_num)
  have hPow : ((N : ℝ) ^ (κ / 8)) ^ 2 = (N : ℝ) ^ (κ / 4) := by
    rw [← Real.rpow_mul_natCast hx.le]; congr 1; push_cast; ring
  have hCancel : ((N : ℝ) ^ (1 - 9 * κ / 4 + σ) / 4) * (4 * L * (N : ℝ) ^ (κ / 4)) =
      (N : ℝ) ^ (1 - 2 * κ + σ) * L := by
    calc
      _ = ((N : ℝ) ^ (1 - 9 * κ / 4 + σ) * (N : ℝ) ^ (κ / 4)) * L := by ring
      _ = _ := by
        rw [← Real.rpow_add hx, show 1 - 9 * κ / 4 + σ + κ / 4 = 1 - 2 * κ + σ by ring]
  apply le_of_mul_le_mul_right _ (show 0 < 4 * L * (N : ℝ) ^ (κ / 4) by positivity)
  calc
    _ = _ := hCancel
    _ ≤ _ := hSquared
    _ = _ := by rw [mul_pow, hPow]; ring

/-- Even the endpoint-adapted threshold forces a positive power of the scale many lifted triples. -/
theorem adaptive_model_forces_lifted_count (h : AdaptiveModelEstimate) :
    ∃ κ σ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < σ ∧ σ < 1 ∧ ∀ᶠ X : ℕ in atTop,
      (scale X : ℝ) ^ (1 - 9 * κ / 4 + σ) / 4 ≤ ((liftedInBlock (scale X)).card : ℝ) := by
  obtain ⟨κ, σ, η, C, hκ, hκ₁, hσ, hσ₁, hη, _, X₀, hModel⟩ := h
  refine ⟨κ, σ, hκ, hκ₁, hσ, hσ₁, ?_⟩
  have hEvent := eventually_genuine_target_at_level (κ := κ) (C := C) hσ hη
    (fun X => adaptiveLevel (scale X) κ σ) (fun _ h20 _ _ _ _ hb => large_error_adaptive_card h20 hσ₁.le hb)
  filter_upwards [eventually_ge_atTop (20 : ℕ), eventually_ge_atTop X₀, hEvent] with X h20 hStart hGood
  obtain ⟨ν, m, u, v, hb, hLow⟩ := hModel X hStart
  obtain ⟨n, hn, hValue⟩ := hGood ν m u v hb hLow
  have hN := (scale_bounds h20).1
  have hResidue : n % 30 = 16 := (mem_filter.mp (mem_filter.mp hn).1).2
  have hCap : ((liftedInBlock (scale X)).card : ℝ) ≤ ((endpoints (scale X)).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  exact adaptive_count_of_capacity (by omega) κ σ hCap
    (hValue.trans (genuine_pair_le_lifted_capacity hN hResidue hb))

#print axioms adaptive_model_forces_lifted_count

end Chen39ZeroBoundary
