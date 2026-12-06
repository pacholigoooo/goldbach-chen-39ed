import ChenCorrelationReduction
import ChenHitsLogarithmic

/-!
# Lower-tail tests for the inverse moment of genuine Chen representations
-/

namespace ChenInverseMomentBoundary

open Filter Finset ChenCorrelationReduction ChenResidueTransfer Sol39ChenObstruction
open scoped Classical Topology

noncomputable def lowMultiplicity (X : ℕ) (B : ℝ) : Finset ℕ :=
  (matchedTargets X).filter (fun n => (R n : ℝ) ≤ B)

theorem low_multiplicity_card_le (X : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ((lowMultiplicity X B).card : ℝ) ≤ (1 + B) * inverseMoment X := by
  unfold inverseMoment
  calc
    _ = ∑ n ∈ lowMultiplicity X B, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ lowMultiplicity X B, (1 + B) * (1 / (1 + (R n : ℝ))) := by
      apply sum_le_sum
      intro n hn
      rw [mul_one_div]
      apply (le_div_iff₀ (show (0 : ℝ) < 1 + (R n : ℝ) by positivity)).mpr
      simpa using add_le_add_left (mem_filter.mp hn).2 (1 : ℝ)
    _ ≤ ∑ n ∈ matchedTargets X, (1 + B) * (1 / (1 + (R n : ℝ))) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => by positivity)
    _ = _ := by rw [mul_sum]

theorem inverse_moment_le_low_multiplicity_add (X : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    inverseMoment X ≤ ((lowMultiplicity X B).card : ℝ) +
      ((matchedTargets X).card : ℝ) / (1 + B) := by
  let A := matchedTargets X
  let P : ℕ → Prop := fun n => (R n : ℝ) ≤ B
  let F : ℕ → ℝ := fun n => 1 / (1 + (R n : ℝ))
  have hLow : (∑ n ∈ A.filter P, F n) ≤ ((A.filter P).card : ℝ) := by
    calc
      _ ≤ ∑ n ∈ A.filter P, (1 : ℝ) := by
        apply sum_le_sum
        intro n _
        change 1 / (1 + (R n : ℝ)) ≤ 1
        apply (div_le_iff₀ (show (0 : ℝ) < 1 + (R n : ℝ) by positivity)).mpr
        have : (0 : ℝ) ≤ (R n : ℝ) := by positivity
        linarith
      _ = _ := by simp
  have hHigh : (∑ n ∈ A.filter (fun n => ¬ P n), F n) ≤ (A.card : ℝ) / (1 + B) := by
    calc
      _ ≤ ∑ n ∈ A.filter (fun n => ¬ P n), 1 / (1 + B) := by
        apply sum_le_sum
        intro n hn
        have h := (lt_of_not_ge (mem_filter.mp hn).2).le
        exact one_div_le_one_div_of_le (by positivity) (by linarith only [h])
      _ ≤ ∑ _n ∈ A, 1 / (1 + B) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by simp [div_eq_mul_inv]
  change (∑ n ∈ A, F n) ≤ ((A.filter P).card : ℝ) + (A.card : ℝ) / (1 + B)
  rw [← sum_filter_add_sum_filter_not A P F]
  exact add_le_add hLow hHigh

section Genuine

open ChenSquareSample ChenSquareSample.ChenMinor

private theorem clean_mod_five_ne_zero {w a : ℕ} (hw : 5 ≤ w) (ha : BrunCut.Clean w a) :
    a % 5 ≠ 0 :=
  fun h => ha 5 (Nat.mem_primesLE.mpr ⟨hw, by decide⟩) (Nat.dvd_of_mod_eq_zero h)

/-- At cutoffs including five, a nonzero product of three genuine weights can only
occur in the three indicated residue classes of its target. -/
theorem genuine_shift_six_target_residues {B w p q : ℕ} (hw : 5 ≤ w)
    (hp : genuine B w p ≠ 0) (hq : genuine B w q ≠ 0) (hq₆ : genuine B w (q + 6) ≠ 0) :
    (p + q) % 5 = 0 ∨ (p + q) % 5 = 2 ∨ (p + q) % 5 = 3 := by
  obtain ⟨_, _, hp₀, hp₂⟩ := genuine_support hp
  obtain ⟨_, _, hq₀, hq₂⟩ := genuine_support hq
  obtain ⟨_, _, hq₆, hq₈⟩ := genuine_support hq₆
  have hq₁ : q % 5 = 1 := by
    have h₀ := clean_mod_five_ne_zero hw hq₀
    have h₂ := clean_mod_five_ne_zero hw hq₂
    have h₆ := clean_mod_five_ne_zero hw hq₆
    have h₈ := clean_mod_five_ne_zero hw hq₈
    omega
  have hp₀ := clean_mod_five_ne_zero hw hp₀
  have hp₂ := clean_mod_five_ne_zero hw hp₂
  omega

theorem genuine_shift_six_sum_eq_zero (B w n : ℕ) (hw : 5 ≤ w)
    (hn : n % 5 = 1 ∨ n % 5 = 4) :
    ∑ p ∈ range (n + 1), genuine B w p * genuine B w (n - p) * genuine B w ((n - p) + 6) = 0 := by
  apply sum_eq_zero
  intro p hp
  have hsum : p + (n - p) = n := by have := mem_range.mp hp; omega
  by_contra hProduct
  have hp' : genuine B w p ≠ 0 := fun h => hProduct (by simp [h])
  have hq' : genuine B w (n - p) ≠ 0 := fun h => hProduct (by simp [h])
  have hq₆' : genuine B w ((n - p) + 6) ≠ 0 := fun h => hProduct (by simp [h])
  have h := genuine_shift_six_target_residues hw hp' hq' hq₆'
  rw [hsum] at h
  omega

end Genuine

private theorem window_matched_or_mismatch {X n : ℕ}
    (hW : n ∈ Icc (X + X / 2 + 1) (2 * X)) (hSix : n % 6 = 4) :
    n ∈ matchedTargets X ∨ n ∈ anyMismatch X 1 := by
  by_cases hFull : ∀ d : ℕ, d.Coprime 30 → 7 ≤ d →
      (d : ℝ) ≤ Real.log (X : ℝ) → Matched d n
  · exact Or.inl (mem_filter.mpr ⟨hW, hSix, hFull⟩)
  · push Not at hFull
    obtain ⟨d, hd, hSeven, hLog, hMiss⟩ := hFull
    exact Or.inr (mem_filter.mpr ⟨hW, hSix, d, hd, hSeven, by simpa using hLog, hMiss⟩)

noncomputable def matchedSixteen (X : ℕ) : Finset ℕ :=
  (Candidates X).filter (fun n => n ∈ matchedTargets X)

private theorem candidates_card_lower (X : ℕ) (hX : 360 ≤ X) :
    (X : ℝ) / 120 ≤ ((Candidates X).card : ℝ) := by
  let f := fun j : ℕ => 30 * (X / 20 + 1 + j) + 16
  have hCard : (range (X / 60 - 2)).card ≤ (Candidates X).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      have hj' := mem_range.mp hj
      apply mem_filter.mpr
      exact ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, by dsimp [f]; omega⟩
    · intro i _ j _ h
      dsimp [f] at h
      omega
  simp only [card_range] at hCard
  have hNat : X ≤ 120 * (Candidates X).card := by omega
  have h : (X : ℝ) ≤ 120 * ((Candidates X).card : ℝ) := by exact_mod_cast hNat
  linarith

private theorem candidate_cover (X : ℕ) : Candidates X ⊆ matchedSixteen X ∪ anyMismatch X 1 := by
  intro n hn
  obtain ⟨hW, hThirty⟩ := mem_filter.mp hn
  have hSix : n % 6 = 4 := by omega
  rcases window_matched_or_mismatch hW hSix with hMatch | hMiss
  · exact mem_union_left _ (mem_filter.mpr ⟨hn, hMatch⟩)
  · exact mem_union_right _ hMiss

theorem eventually_many_matched_sixteen :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / 240 ≤ ((matchedSixteen X).card : ℝ) := by
  obtain ⟨γ, hγ, _, T, hMatch⟩ := simultaneous_matching 1
  have hGrow := (tendsto_rpow_atTop hγ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (360 : ℕ),
    hGrow.eventually_ge_atTop 240] with X hX hX₀ hLarge
  have hPos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSmall : (X : ℝ) ^ (1 - γ) ≤ (X : ℝ) / 240 := by
    apply (le_div_iff₀ (show (0 : ℝ) < 240 by norm_num)).mpr
    calc
      _ ≤ (X : ℝ) ^ (1 - γ) * (X : ℝ) ^ γ := by
        exact mul_le_mul_of_nonneg_left hLarge (by positivity)
      _ = _ := by rw [← Real.rpow_add hPos, sub_add_cancel, Real.rpow_one]
  have hCover := (card_le_card (candidate_cover X)).trans
    (card_union_le (matchedSixteen X) (anyMismatch X 1))
  have hCard : ((Candidates X).card : ℝ) ≤
      ((matchedSixteen X).card : ℝ) + ((anyMismatch X 1).card : ℝ) := by exact_mod_cast hCover
  linarith only [hCard, (hMatch X hX).trans hSmall, candidates_card_lower X hX₀]

private theorem matched_sixteen_card_upper (X : ℕ) : (matchedSixteen X).card ≤ X := by
  have hSubset : matchedSixteen X ⊆ Icc (X + X / 2 + 1) (2 * X) := by
    intro n hn
    exact (mem_filter.mp (mem_filter.mp hn).1).1
  exact (card_le_card hSubset).trans (by rw [Nat.card_Icc]; omega)

/-- In the residue-sixteen targets, counting genuine ordered representations forces
a lifted right triple, except when one of the two summands is at most five. -/
theorem sum_R_le_lifted_capacity {X : ℕ} {S : Finset ℕ} (hS : S ⊆ Candidates X) :
    (∑ n ∈ S, R n) ≤ (2 * X).primeCounting * (12 + (LiftedUpTo (2 * X)).card) := by
  let P := Nat.primesLE (2 * X)
  let Q := range 6 ∪ LiftedUpTo (2 * X)
  let V := (P ×ˢ Q) ∪ (range 6 ×ˢ P)
  let A := S.sigma representingPrimes
  have hCard : A.card ≤ V.card := by
    apply card_le_card_of_injOn (fun z : (Σ _n : ℕ, ℕ) => (z.2, z.1 - z.2))
    · rintro ⟨n, p⟩ hz
      obtain ⟨hn, hp⟩ := mem_sigma.mp hz
      obtain ⟨hpR, hpC, hqC⟩ := mem_filter.mp hp
      obtain ⟨hW, hThirty⟩ := mem_filter.mp (hS hn)
      let q := n - p
      have hTop := (mem_Icc.mp hW).2
      have hpLe : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hpR)
      have hqLe : q ≤ n := Nat.sub_le ..
      have hSum : p + q = n := Nat.add_sub_of_le hpLe
      have hpP : p ∈ P := Nat.mem_primesLE.mpr ⟨hpLe.trans hTop, hpC.1⟩
      have hqP : q ∈ P := Nat.mem_primesLE.mpr ⟨hqLe.trans hTop, hqC.1.1⟩
      change (p, q) ∈ V
      by_cases hpBig : 5 < p
      · have hqQ : q ∈ Q := by
          by_cases hqBig : 5 < q
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hqLe.trans hTop)),
              lifted_of_representation hThirty hpC.1 hpBig hqBig hqC hSum⟩)
          · exact mem_union_left _ (mem_range.mpr (by omega))
        exact mem_union_left _ (mem_product.mpr ⟨hpP, hqQ⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨mem_range.mpr (by omega), hqP⟩)
    · rintro ⟨n, p⟩ hnp ⟨m, r⟩ hmr hEq
      have hp := (mem_filter.mp (mem_sigma.mp hnp).2).1
      have hr := (mem_filter.mp (mem_sigma.mp hmr).2).1
      have hpLe : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
      have hrLe : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hpEq : p = r := congrArg Prod.fst hEq
      have hqEq : n - p = m - r := congrArg Prod.snd hEq
      have hnEq : n = m := by omega
      subst m
      subst r
      rfl
  have hQ : Q.card ≤ 6 + (LiftedUpTo (2 * X)).card := by
    simpa only [card_range] using card_union_le (range 6) (LiftedUpTo (2 * X))
  have hA : A.card = ∑ n ∈ S, R n := card_sigma _ _
  rw [← hA, ← Nat.primesLE_card_eq_primeCounting]
  calc
    _ ≤ V.card := hCard
    _ ≤ P.card * Q.card + 6 * P.card := by
      simpa only [card_range, card_product] using card_union_le (P ×ˢ Q) (range 6 ×ˢ P)
    _ ≤ P.card * (6 + (LiftedUpTo (2 * X)).card) + 6 * P.card :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hQ) _
    _ = _ := by change _ = P.card * (12 + (LiftedUpTo (2 * X)).card); ring

private theorem card_sq_le_representation_mass_mul_moment (X : ℕ) :
    ((matchedSixteen X).card : ℝ) ^ 2 ≤
      (∑ n ∈ matchedSixteen X, (1 + (R n : ℝ))) * inverseMoment X := by
  let A := matchedSixteen X
  let f : ℕ → ℝ := fun n => 1 + (R n : ℝ)
  have hf (n : ℕ) : 0 < f n := by dsimp [f]; positivity
  have hCauchy : (A.card : ℝ) ^ 2 ≤ (∑ n ∈ A, f n) * (∑ n ∈ A, 1 / f n) := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) A
      (r := fun _ => 1) (f := f) (g := fun n => 1 / f n)
      (fun n _ => (hf n).le) (fun n _ => div_nonneg zero_le_one (hf n).le)
      (fun n _ => by rw [one_pow, mul_one_div, div_self (hf n).ne'])
    simpa using h
  refine hCauchy.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun n _ => (hf n).le))
  exact sum_le_sum_of_subset_of_nonneg (fun n hn => (mem_filter.mp hn).2)
    (fun n _ _ => div_nonneg zero_le_one (hf n).le)

private theorem eventually_prime_count_log :
    ∀ᶠ X : ℕ in atTop, ((2 * X).primeCounting : ℝ) * Real.log (X : ℝ) ≤ 4 * (X : ℝ) := by
  have hDoubleNat : Tendsto (fun X : ℕ => 2 * X) atTop atTop := tendsto_atTop.mpr
    (fun a => (eventually_ge_atTop a).mono (fun X hX => show a ≤ 2 * X by omega))
  have hDouble := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hDoubleNat
  have hPi := Chebyshev.eventually_primeCounting_le (ε := (1 : ℝ) / 2) (by norm_num)
  filter_upwards [hDouble.eventually hPi, eventually_ge_atTop (2 : ℕ)] with X hPiX hX
  change ((⌊((2 * X : ℕ) : ℝ)⌋₊).primeCounting : ℝ) ≤
    (Real.log 4 + 1 / 2) * ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) at hPiX
  rw [Nat.floor_natCast] at hPiX
  have hXPos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLogPos : 0 < Real.log ((2 * X : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * X))
  have hCoef : Real.log 4 + 1 / 2 ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  calc
    _ ≤ ((2 * X).primeCounting : ℝ) * Real.log ((2 * X : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hXPos (Nat.cast_le.mpr (by omega))) (by positivity)
    _ ≤ (Real.log 4 + 1 / 2) * ((2 * X : ℕ) : ℝ) := (le_div_iff₀ hLogPos).mp hPiX
    _ ≤ 2 * ((2 * X : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hCoef (by positivity)
    _ = _ := by push_cast; ring

/-- With the same exponent and constant as a proposed inverse-moment bound, the
two fixed prime-triple families must have polynomially many witnesses. -/
theorem inverse_moment_forces_many_lifted {η C : ℝ} (hη : 0 < η) (hC : 0 < C)
    (hMoment : ∀ᶠ X : ℕ in atTop, inverseMoment X ≤ C * (X : ℝ) ^ (1 - η)) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ η * Real.log (X : ℝ) / (460800 * C) ≤
      12 + ((LiftedUpTo (2 * X)).card : ℝ) := by
  have hGrow := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hMoment, eventually_many_matched_sixteen, eventually_prime_count_log,
    eventually_ge_atTop (2 : ℕ), hGrow.eventually_ge_atTop (115200 * C)]
    with X hMX hDensity hPi hX hLarge
  let A := matchedSixteen X
  let x : ℝ := X
  let P : ℝ := (2 * X).primeCounting
  let L : ℝ := 12 + ((LiftedUpTo (2 * X)).card : ℝ)
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hOne : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ X)
  have hl : 0 ≤ Real.log x := Real.log_nonneg hOne
  have hPL : 0 ≤ P * L := by dsimp [P, L]; positivity
  have hA : (A.card : ℝ) ≤ x := Nat.cast_le.mpr (matched_sixteen_card_upper X)
  have hCapacityNat := sum_R_le_lifted_capacity (X := X) (S := A) (filter_subset _ _)
  have hCapacity : (∑ n ∈ A, (R n : ℝ)) ≤ P * L := by
    dsimp only [P, L]
    exact_mod_cast hCapacityNat
  have hMass : (∑ n ∈ A, (1 + (R n : ℝ))) ≤ x + P * L := by
    rw [sum_add_distrib]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact add_le_add hA hCapacity
  have hProduct : (x / 240) ^ 2 ≤ (x + P * L) * (C * x ^ (1 - η)) := by
    calc
      _ ≤ (A.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hDensity _
      _ ≤ _ := (card_sq_le_representation_mass_mul_moment X).trans
        (mul_le_mul hMass hMX (sum_nonneg fun _ _ => by positivity) (add_nonneg hx.le hPL))
  have hCancel : x * x ^ η / (57600 * C) ≤ x + P * L := by
    apply le_of_mul_le_mul_right _ (show 0 < C * x ^ (1 - η) by positivity)
    calc
      _ = x / 57600 * (x ^ η * x ^ (1 - η)) := by field_simp [hC.ne']
      _ = (x / 240) ^ 2 := by
        rw [← Real.rpow_add hx, show η + (1 - η) = 1 by ring, Real.rpow_one]
        ring
      _ ≤ _ := hProduct
  have hLarge' : 115200 * C ≤ x ^ η := hLarge
  have hOneMass : x ≤ x * x ^ η / (115200 * C) := by
    apply (le_div_iff₀ (show 0 < 115200 * C by positivity)).mpr
    exact mul_le_mul_of_nonneg_left hLarge' hx.le
  have hMain : x * x ^ η / (115200 * C) ≤ P * L := by
    rw [show x * x ^ η / (57600 * C) = 2 * (x * x ^ η / (115200 * C)) by ring] at hCancel
    linarith only [hCancel, hOneMass]
  change x ^ η * Real.log x / (460800 * C) ≤ L
  apply le_of_mul_le_mul_right _ (show 0 < 4 * x by positivity)
  calc
    _ = (x * x ^ η / (115200 * C)) * Real.log x := by ring
    _ ≤ (P * L) * Real.log x := mul_le_mul_of_nonneg_right hMain hl
    _ = (P * Real.log x) * L := by ring
    _ ≤ (4 * x) * L := mul_le_mul_of_nonneg_right hPi (by dsimp [L]; positivity)
    _ = _ := by ring

theorem inverse_moment_estimate_forces_polynomial_lifted_count (h : InverseMomentEstimate) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) ^ η * Real.log (X : ℝ) ≤ ((LiftedUpTo (2 * X)).card : ℝ) := by
  obtain ⟨η, C, hη, hC, X₀, hM⟩ := h
  have hBound := inverse_moment_forces_many_lifted hη hC (eventually_atTop.mpr ⟨X₀, hM⟩)
  have hGrow := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨η, 1 / (921600 * C), hη, by positivity, ?_⟩
  filter_upwards [hBound, hGrow.eventually_ge_atTop (24 * (460800 * C)),
    hLog.eventually_ge_atTop 1] with X hX hPow hLogX
  change 24 * (460800 * C) ≤ (X : ℝ) ^ η at hPow
  change 1 ≤ Real.log (X : ℝ) at hLogX
  have hA : 24 ≤ (X : ℝ) ^ η * Real.log (X : ℝ) / (460800 * C) := by
    apply (le_div_iff₀ (show 0 < 460800 * C by positivity)).mpr
    exact hPow.trans (le_mul_of_one_le_right (by positivity) hLogX)
  have hIdentity : 1 / (921600 * C) * (X : ℝ) ^ η * Real.log (X : ℝ) =
      ((X : ℝ) ^ η * Real.log (X : ℝ) / (460800 * C)) / 2 := by ring
  rw [hIdentity]
  linarith only [hA, hX]

noncomputable def positiveMultiplicity (X : ℕ) : Finset ℕ :=
  (matchedTargets X).filter (fun n => 0 < R n)

theorem inverse_moment_le_card_sub_half (X : ℕ) :
    inverseMoment X ≤ ((matchedTargets X).card : ℝ) - ((positiveMultiplicity X).card : ℝ) / 2 := by
  let A := matchedTargets X
  let F : ℕ → ℝ := fun n => 1 / (1 + (R n : ℝ))
  let P := positiveMultiplicity X
  let Z := A.filter (fun n => ¬ 0 < R n)
  have hP : (∑ n ∈ P, F n) ≤ (P.card : ℝ) / 2 := by
    calc
      _ ≤ ∑ _n ∈ P, (1 / 2 : ℝ) := by
        apply sum_le_sum
        intro n hn
        have hR : (1 : ℝ) ≤ (R n : ℝ) := by
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hn).2.ne')
        exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hR])
      _ = _ := by simp [div_eq_mul_inv]
  have hZ : (∑ n ∈ Z, F n) = (Z.card : ℝ) := by
    calc
      _ = ∑ _n ∈ Z, (1 : ℝ) := by
        apply sum_congr rfl
        intro n hn
        have hn' : R n = 0 := Nat.eq_zero_of_not_pos ((mem_filter.mp hn).2)
        simp [F, hn']
      _ = _ := by simp
  have hDecomp : (∑ n ∈ P, F n) + (∑ n ∈ Z, F n) = inverseMoment X :=
    sum_filter_add_sum_filter_not A (fun n => 0 < R n) F
  have hCardNat : P.card + Z.card = A.card := card_filter_add_card_filter_not (fun n => 0 < R n)
  have hCard : (P.card : ℝ) + (Z.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hCardNat
  change inverseMoment X ≤ (A.card : ℝ) - (P.card : ℝ) / 2
  linarith only [hP, hZ, hDecomp, hCard]

private noncomputable def logDen (X : ℕ) : ℝ := 1 + Real.log (((3 * X : ℕ) : ℝ) + 1)

private theorem logDen_pos (X : ℕ) : 0 < logDen X := by
  unfold logDen
  have := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (3 * X)))
  linarith

private theorem eventually_log_den_pow_le {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, logDen X ^ 4 ≤ c * (X : ℝ) ^ ε := by
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hSmall := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) hε).bound (show 0 < c / 256 by positivity)
  filter_upwards [hCast.eventually hSmall, hLog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with X hSmallX hLogX hX
  change 1 ≤ Real.log (X : ℝ) at hLogX
  change ‖Real.log (X : ℝ) ^ (4 : ℝ)‖ ≤ c / 256 * ‖(X : ℝ) ^ ε‖ at hSmallX
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hLogX) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hSmallX
  have hX₁ : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXPos : 0 < (X : ℝ) := zero_lt_one.trans_le hX₁
  have hArg : ((3 * X : ℕ) : ℝ) + 1 ≤ 4 * (X : ℝ) := by push_cast; linarith
  have hLogLe := Real.log_le_log (show 0 < ((3 * X : ℕ) : ℝ) + 1 by positivity) hArg
  rw [Real.log_mul (by norm_num) hXPos.ne'] at hLogLe
  have hLog₄ : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have hDen : logDen X ≤ 4 * Real.log (X : ℝ) := by
    unfold logDen
    linarith only [hLogLe, hLog₄, hLogX]
  calc
    _ ≤ (4 * Real.log (X : ℝ)) ^ 4 := pow_le_pow_left₀ (logDen_pos X).le hDen _
    _ = 256 * (Real.log (X : ℝ)) ^ 4 := by ring
    _ ≤ 256 * (c / 256 * (X : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hSmallX (by norm_num)
    _ = _ := by ring

theorem positive_multiplicity_eq_right_hits (X : ℕ) :
    positiveMultiplicity X = GoldbachChenRightWindow.RightWindowHits X := by
  ext n
  constructor
  · intro hn
    obtain ⟨hM, hR⟩ := mem_filter.mp hn
    obtain ⟨hW, hSix, _⟩ := mem_filter.mp hM
    have hRep : HasRepresentation n := by
      by_contra hFail
      exact hR.ne' ((R_eq_zero_iff n).2 hFail)
    exact mem_filter.mpr ⟨hW, hSix, hRep⟩
  · intro hn
    obtain ⟨hW, hSix, hRep⟩ := mem_filter.mp hn
    have hR : 0 < R n := Nat.pos_of_ne_zero (fun hZero => (R_eq_zero_iff n).1 hZero hRep)
    have hShared : Shared n := by
      obtain ⟨p, hp, hLeft, hRight⟩ := hRep
      have hSum : p + (n - p) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hp))
      exact ⟨p, n - p, hLeft, hRight.1, hSum, hRight.2⟩
    have hM : n ∈ matchedTargets X :=
      mem_filter.mpr ⟨hW, hSix, fun d _ _ _ => shared_implies_matched hShared d⟩
    exact mem_filter.mpr ⟨hM, hR⟩

theorem eventually_many_matched_hits :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℕ in atTop,
      a * (X : ℝ) / logDen X ^ 4 ≤ ((positiveMultiplicity X).card : ℝ) := by
  obtain ⟨a, ha, X₀, hRight⟩ := GoldbachChenRightWindow.right_window_hits_log
  refine ⟨a, ha, (eventually_ge_atTop X₀).mono ?_⟩
  intro X hX
  rw [positive_multiplicity_eq_right_hits]
  exact hRight X hX

private theorem matched_targets_upper (X : ℕ) : ((matchedTargets X).card : ℝ) ≤ (X : ℝ) / 12 + 1 := by
  let base := X + X / 2 + 1
  let f : ℕ → ℕ := fun n => (n - base) / 6
  have hCard : (matchedTargets X).card ≤ (range (X / 12 + 1)).card := by
    apply card_le_card_of_injOn f
    · intro n hn
      have hW := mem_Icc.mp (mem_filter.mp hn).1
      exact mem_range.mpr (by dsimp [f, base]; omega)
    · intro n hn m hm hEq
      obtain ⟨hnW, hnSix, _⟩ := mem_filter.mp hn
      obtain ⟨hmW, hmSix, _⟩ := mem_filter.mp hm
      have hnL := (mem_Icc.mp hnW).1
      have hmL := (mem_Icc.mp hmW).1
      dsimp [f, base] at hEq
      omega
  simp only [card_range] at hCard
  have h : (matchedTargets X).card * 12 ≤ X + 12 := by omega
  have hR : ((matchedTargets X).card : ℝ) * 12 ≤ (X : ℝ) + 12 := by exact_mod_cast h
  linarith

/-- A subtractive improvement on the linear bound for the actual inverse moment. -/
theorem inverse_moment_le_linear_sub_log_four :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℕ in atTop,
      inverseMoment X ≤ (X : ℝ) / 12 -
        a * (X : ℝ) / (1 + Real.log (((3 * X : ℕ) : ℝ) + 1)) ^ 4 := by
  obtain ⟨a, ha, hPos⟩ := eventually_many_matched_hits
  have hGrowth := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨a / 4, by positivity, ?_⟩
  filter_upwards [hPos, eventually_log_den_pow_le (show (0 : ℝ) < 1 / 2 by norm_num) zero_lt_one,
    hGrowth.eventually_ge_atTop (4 / a), eventually_ge_atTop (1 : ℕ)] with X hHit hDen hG hX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hG' : 4 / a ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hG
  have hDen' : logDen X ^ 4 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by simpa using hDen
  have hMargin : 1 ≤ (a / 4) * (X : ℝ) / logDen X ^ 4 := by
    apply (le_div_iff₀ (pow_pos (logDen_pos X) _)).mpr
    have hG₁ : 1 ≤ (a / 4) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h := (div_le_iff₀ ha).mp hG'
      linarith only [h]
    calc
      _ = logDen X ^ 4 := one_mul _
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hDen'
      _ ≤ (a / 4 * (X : ℝ) ^ (1 / 2 : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) :=
        by simpa only [one_mul] using mul_le_mul_of_nonneg_right hG₁ (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx]; norm_num
  have hHit' : 4 * (a / 4 * (X : ℝ) / logDen X ^ 4) ≤ ((positiveMultiplicity X).card : ℝ) := by
    convert hHit using 1
    ring
  change inverseMoment X ≤ (X : ℝ) / 12 - (a / 4) * (X : ℝ) / logDen X ^ 4
  linarith only [inverse_moment_le_card_sub_half X, matched_targets_upper X, hHit', hMargin]

#print axioms low_multiplicity_card_le
#print axioms inverse_moment_le_low_multiplicity_add
#print axioms genuine_shift_six_sum_eq_zero
#print axioms inverse_moment_estimate_forces_polynomial_lifted_count
#print axioms positive_multiplicity_eq_right_hits
#print axioms inverse_moment_le_linear_sub_log_four

end ChenInverseMomentBoundary
