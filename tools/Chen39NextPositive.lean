import Chen39NextPositiveBlocks
import ChenInverseMomentBoundary

/-!
# Right-window counts at the two-logarithm scale

The Fourier convolution and finite reindexing below are adapted from the
Apache-2.0 verified ChenPrescribedProgressions proof and its local
right-window logarithmic application.
-/

namespace Chen39NextPositive

open Finset Filter MeasureTheory
open ChenSquareSample ChenSquareSample.ChenMinor GoldbachChenRightWindow
open scoped Classical Topology

private theorem primeSum_eq_sum (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    primeSum S w x = ∑ a ∈ S, (w a : ℂ) * GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) :=
  rfl

private theorem primeSum_continuous (S : Finset ℕ) (w : ℕ → ℝ) : Continuous (primeSum S w) := by
  rw [show primeSum S w = _ from funext (primeSum_eq_sum S w)]
  apply continuous_finsetSum
  intro a _
  unfold GoldbachTripleMomentCharacter.E
  fun_prop

private theorem primeSum_mul_eq_conv (N : ℕ) (u g : ℕ → ℝ)
    (hu : ∀ n, n ∉ Ioc N (2 * N) → u n = 0) (hg : ∀ n, n ∉ Ioc N (2 * N) → g n = 0) (x : ℝ) :
    primeSum (Ioc N (2 * N)) u x * primeSum (Ioc N (2 * N)) g x =
      primeSum (range (4 * N + 1)) (fun T => pairValue T u g) x := by
  let I := Ioc N (2 * N)
  let F : ℕ × ℕ → ℂ := fun p => ((u p.1 * g p.2 : ℝ) : ℂ) *
    GoldbachTripleMomentCharacter.E (((-((p.1 + p.2 : ℕ) : ℤ) : ℤ) : ℝ) * x)
  have hmaps : ∀ p ∈ I ×ˢ I, p.1 + p.2 ∈ range (4 * N + 1) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have ha := (mem_Ioc.mp h1).2
    have hb := (mem_Ioc.mp h2).2
    exact mem_range.mpr (by omega)
  have hlhs : primeSum I u x * primeSum I g x = ∑ p ∈ I ×ˢ I, F p := by
    simp only [primeSum_eq_sum, sum_mul_sum, Finset.sum_product]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    dsimp only [F]
    rw [Complex.ofReal_mul]
    have hph : GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) *
        GoldbachTripleMomentCharacter.E (((-(b : ℤ) : ℤ) : ℝ) * x) =
        GoldbachTripleMomentCharacter.E (((-((a + b : ℕ) : ℤ) : ℤ) : ℝ) * x) := by
      rw [← GoldbachTripleMomentCharacter.phase_add]
      congr 1
      push_cast
      ring
    calc
      (u a : ℂ) * GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) *
          ((g b : ℂ) * GoldbachTripleMomentCharacter.E (((-(b : ℤ) : ℤ) : ℝ) * x)) =
          ((u a : ℂ) * (g b : ℂ)) *
          (GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) *
            GoldbachTripleMomentCharacter.E (((-(b : ℤ) : ℤ) : ℝ) * x)) := by ring
      _ = _ := by rw [hph]
  rw [hlhs, ← Finset.sum_fiberwise_of_maps_to hmaps, primeSum_eq_sum]
  apply sum_congr rfl
  intro T _
  have hfib : (∑ p ∈ (I ×ˢ I).filter (fun p => p.1 + p.2 = T), F p) =
      ∑ a ∈ (range (T + 1)).filter (fun a => a ∈ I ∧ T - a ∈ I),
        ((u a * g (T - a) : ℝ) : ℂ) * GoldbachTripleMomentCharacter.E (((-(T : ℤ) : ℤ) : ℝ) * x) := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hprod, heq⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hprod
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), h1, ?_⟩
      simpa only [show T - p.1 = p.2 by omega] using h2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (mem_filter.mp hp₁).2
      have h2 := (mem_filter.mp hp₂).2
      exact Prod.ext heq (by omega)
    · intro a ha
      obtain ⟨hr, h1, h2⟩ := mem_filter.mp ha
      have haT := mem_range.mp hr
      exact ⟨(a, T - a), mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, by omega⟩, rfl⟩
    · intro p hp
      have heq := (mem_filter.mp hp).2
      dsimp only [F]
      rw [heq, show T - p.1 = p.2 by omega]
  rw [hfib]
  have hsub : (∑ a ∈ (range (T + 1)).filter (fun a => a ∈ I ∧ T - a ∈ I),
        ((u a * g (T - a) : ℝ) : ℂ) * GoldbachTripleMomentCharacter.E (((-(T : ℤ) : ℤ) : ℝ) * x)) =
      ∑ a ∈ range (T + 1),
        ((u a * g (T - a) : ℝ) : ℂ) * GoldbachTripleMomentCharacter.E (((-(T : ℤ) : ℤ) : ℝ) * x) := by
    apply sum_subset (filter_subset ..)
    intro a ha hnot
    have hzero : u a * g (T - a) = 0 := by
      by_cases h1 : a ∈ I
      · have h2 : T - a ∉ I := fun h2 => hnot (mem_filter.mpr ⟨ha, h1, h2⟩)
        rw [hg (T - a) h2, mul_zero]
      · rw [hu a h1, zero_mul]
    simp [hzero]
  rw [hsub, ← sum_mul, ← Complex.ofReal_sum]
  rfl

/-- Parseval's energy bound for the convolution of two weights on the same block. -/
theorem block_convolution_energy (N : ℕ) (u g : ℕ → ℝ) {M : ℝ}
    (hu : ∀ n, n ∉ Ioc N (2 * N) → u n = 0) (hg : ∀ n, n ∉ Ioc N (2 * N) → g n = 0)
    (hF : FourierBound (Ioc N (2 * N)) u M) :
    (∑ T ∈ range (4 * N + 1), (pairValue T u g) ^ 2) ≤ M ^ 2 * (∑ n ∈ Ioc N (2 * N), (g n) ^ 2) := by
  let I := Ioc N (2 * N)
  rw [← prime_sum_energy (range (4 * N + 1)) (fun T => pairValue T u g),
    ← prime_sum_energy I g, ← intervalIntegral.integral_const_mul]
  have heq : (fun x => ‖primeSum (range (4 * N + 1)) (fun T => pairValue T u g) x‖ ^ 2) =
      fun x => ‖primeSum I u x‖ ^ 2 * ‖primeSum I g x‖ ^ 2 := by
    funext x
    rw [← primeSum_mul_eq_conv N u g hu hg x, norm_mul, mul_pow]
  rw [heq]
  have hc1 : Continuous (fun x => ‖primeSum I u x‖ ^ 2 * ‖primeSum I g x‖ ^ 2) :=
    ((primeSum_continuous I u).norm.pow 2).mul ((primeSum_continuous I g).norm.pow 2)
  have hc2 : Continuous (fun x => M ^ 2 * ‖primeSum I g x‖ ^ 2) :=
    continuous_const.mul ((primeSum_continuous I g).norm.pow 2)
  refine intervalIntegral.integral_mono zero_le_one (hc1.intervalIntegrable ..) (hc2.intervalIntegrable ..) ?_
  intro x
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF x) 2) (sq_nonneg _)


private theorem convolution_as_pairs (n : ℕ) (S : Finset ℕ) (u w : ℕ → ℝ)
    (hu : ∀ a, a ∉ S → u a = 0) (hw : ∀ a, a ∉ S → w a = 0) :
    (∑ a ∈ S, ∑ b ∈ S, if a + b = n then u a * w b else 0) = pairValue n u w := by
  have hRow (a : ℕ) : (∑ b ∈ S, if a + b = n then u a * w b else 0) =
      if a ≤ n then u a * w (n - a) else 0 := by
    by_cases ha : a ≤ n
    · have he (b : ℕ) : a + b = n ↔ b = n - a := by omega
      by_cases hb : n - a ∈ S
      · simp [he, ha, hb]
      · simp [he, ha, hb, hw _ hb]
    · have he (b : ℕ) : a + b ≠ n := by omega
      simp [ha, he]
  simp_rw [hRow]
  rw [← sum_filter]
  unfold pairValue
  refine sum_subset (fun a ha => mem_range.mpr (by have := (mem_filter.mp ha).2; omega)) ?_
  intro a ha hNot
  have hOutside : a ∉ S := by
    intro hIn
    exact hNot (mem_filter.mpr ⟨hIn, Nat.lt_succ_iff.mp (mem_range.mp ha)⟩)
  simp [hu a hOutside]

private theorem block_square_energy (N : ℕ) (e : ℝ) (hN : 0 < N) (f : ℕ → ℝ)
    (hBound : ∀ a ∈ Ioc N (2 * N), |f a| ≤ (N : ℝ) ^ e) :
    (∑ a ∈ Ioc N (2 * N), f a ^ 2) ≤ (N : ℝ) ^ (1 + 2 * e) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hCard : (Ioc N (2 * N)).card = N := by rw [Nat.card_Ioc]; omega
  calc
    _ ≤ ∑ _a ∈ Ioc N (2 * N), ((N : ℝ) ^ e) ^ 2 := by
      apply sum_le_sum
      intro a ha
      rw [← sq_abs (f a)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound a ha) 2
    _ = (N : ℝ) * ((N : ℝ) ^ e) ^ 2 := by rw [sum_const, nsmul_eq_mul, hCard]
    _ = (N : ℝ) ^ (1 + 2 * e) := by
      rw [← Real.rpow_mul_natCast hn.le]
      nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hn]
      congr 1
      norm_num
      ring


private theorem prime_mod_ne_zero {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hdp : d < p) :
    p % d ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega


private theorem prime_pair_mod_six {p q T : ℕ} (hSum : p + q = T) (hMod : T % 6 = 4)
    (hp : p.Prime) (hq : q.Prime) (hpLarge : 3 < p) (hqLarge : 3 < q) :
    p % 6 = 5 ∧ q % 6 = 5 := by
  have hp2 := prime_mod_ne_zero hp (d := 2) (by decide) (by omega)
  have hq2 := prime_mod_ne_zero hq (d := 2) (by decide) (by omega)
  have hp3 := prime_mod_ne_zero hp (d := 3) (by decide) hpLarge
  have hq3 := prime_mod_ne_zero hq (d := 3) (by decide) hqLarge
  have hResidueThree : p % 3 = 2 ∧ q % 3 = 2 := by constructor <;> omega
  exact ⟨by omega, by omega⟩


noncomputable def RightWindowSixteenFiveHits (N : ℕ) : Finset ℕ :=
  (RightWindowFiveHits N).filter (fun n => n % 30 = 16)

private noncomputable def rightChensResidue (N r : ℕ) : Finset ℕ :=
  (RightChens N).filter (fun p => p % 5 = r)

private theorem right_chens_le_hits_add (N : ℕ) :
    (rightChensResidue N 1).card ≤ (RightWindowSixteenFiveHits N).card + 5 := by
  let P := rightChensResidue N 1
  let A := P.filter (fun p => p + 5 ≤ 2 * N)
  let B := P.filter (fun p => ¬ p + 5 ≤ 2 * N)
  have hA : A.card ≤ (RightWindowSixteenFiveHits N).card := by
    apply card_le_card_of_injOn (fun p => p + 5)
    · intro p hp
      obtain ⟨hpR, hpTop⟩ := mem_filter.mp hp
      obtain ⟨hpOld, hp₅⟩ := mem_filter.mp hpR
      obtain ⟨hpI, hpChen, hpMod⟩ := mem_filter.mp hpOld
      have hpLo := (mem_Icc.mp hpI).1
      change p + 5 ∈ RightWindowSixteenFiveHits N
      apply mem_filter.mpr
      refine ⟨?_, by omega⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpTop⟩, (success_at_five hpChen hpMod).1, by omega, ?_⟩
      rwa [show p + 5 - 5 = p by omega]
    · intro p _ q _ h
      change p + 5 = q + 5 at h
      omega
  have hB : B.card ≤ 5 := by
    have hSubset : B ⊆ Icc (2 * N - 4) (2 * N) := by
      intro p hp
      obtain ⟨hpR, hpAbove⟩ := mem_filter.mp hp
      have hpTop := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hpR).1).1).2
      exact mem_Icc.mpr ⟨by omega, hpTop⟩
    exact (card_le_card hSubset).trans (by rw [Nat.card_Icc]; omega)
  have hAdd : A.card + B.card = P.card := card_filter_add_card_filter_not _
  change P.card ≤ (RightWindowSixteenFiveHits N).card + 5
  omega

private def bandResidue (r : ℕ) : ℕ := if r = 1 then 22 else 4

private def linearBand (N r : ℕ) : Finset ℕ :=
  (range (N / 120)).image (fun j => 30 * (N / 10 + 1 + j) + bandResidue r)

private theorem linear_band_size {N : ℕ} (hN : 240 ≤ N) (r : ℕ) :
    (N : ℝ) / 240 ≤ ((linearBand N r).card : ℝ) := by
  have hCard : (linearBand N r).card = N / 120 := by
    rw [linearBand, card_image_of_injective _ (fun i j h => by omega), card_range]
  have hCast : (N : ℝ) ≤ 240 * ((linearBand N r).card : ℝ) := by
    exact_mod_cast (show N ≤ 240 * (linearBand N r).card by rw [hCard]; omega)
  linarith

private theorem band_residue_mod_six (r : ℕ) : bandResidue r % 6 = 4 := by
  unfold bandResidue
  split <;> decide

private theorem linear_band_geometry {N T r : ℕ} (hN : 240 ≤ N) (hT : T ∈ linearBand N r) :
    3 * N < T ∧ 4 * T ≤ 7 * (2 * N) ∧ T % 30 = bandResidue r ∧ T ∈ range (4 * N + 1) := by
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hT
  have hj' := mem_range.mp hj
  have hResidue : bandResidue r ≤ 22 := by unfold bandResidue; split <;> decide
  refine ⟨by omega, by omega, by omega, mem_range.mpr (by omega)⟩

private theorem eventually_linear_error_cap (κ e : ℝ) (hGap : 0 < 2 * κ - 4 * e) (r : ℕ) :
    ∀ᶠ N : ℕ in atTop, 240 ≤ N ∧ ∀ u w : ℕ → ℝ,
      (∀ a, a ∉ Ioc N (2 * N) → u a = 0 ∧ w a = 0) →
      (∀ a ∈ Ioc N (2 * N), |w a| ≤ (N : ℝ) ^ e) →
      FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) →
      (∑ T ∈ linearBand N r, |pairValue T u w|) ≤ ((linearBand N r).card : ℝ) * (N : ℝ) ^ (1 - e) / 2 := by
  have hGrow := (tendsto_rpow_atTop hGap).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (240 : ℕ), hGrow.eventually_ge_atTop 960] with N hN hLarge
  refine ⟨hN, ?_⟩
  intro u w hOut hIn hFourier
  let S := linearBand N r
  let E (T : ℕ) := pairValue T u w
  let x : ℝ := N
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hSquare : (∑ T ∈ S, E T ^ 2) ≤ x ^ (3 - 2 * κ + 2 * e) := by
    have hSub : S ⊆ range (4 * N + 1) := fun T hT => (linear_band_geometry hN hT).2.2.2
    calc
      _ ≤ ∑ T ∈ range (4 * N + 1), E T ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hSub (fun T _ _ => sq_nonneg _)
      _ ≤ (x ^ (1 - κ)) ^ 2 * (∑ a ∈ Ioc N (2 * N), w a ^ 2) :=
        block_convolution_energy N u w (fun a ha => (hOut a ha).1) (fun a ha => (hOut a ha).2) hFourier
      _ ≤ (x ^ (1 - κ)) ^ 2 * x ^ (1 + 2 * e) :=
        mul_le_mul_of_nonneg_left (block_square_energy N e (by omega) w hIn) (sq_nonneg _)
      _ = _ := by
        rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
        congr 1
        push_cast
        ring
  have hPad : x ^ (3 - 2 * κ + 2 * e) ≤ (S.card : ℝ) * (x ^ (1 - e)) ^ 2 / 4 := by
    have hLarge' : (960 : ℝ) ≤ x ^ (2 * κ - 4 * e) := hLarge
    have hScaled : x ^ (3 - 2 * κ + 2 * e) ≤ x ^ (3 - 2 * e) / 960 := by
      apply (le_div_iff₀ (show (0 : ℝ) < 960 by norm_num)).mpr
      calc
        _ ≤ x ^ (3 - 2 * κ + 2 * e) * x ^ (2 * κ - 4 * e) :=
          mul_le_mul_of_nonneg_left hLarge' (by positivity)
        _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
    calc
      _ ≤ x ^ (3 - 2 * e) / 960 := hScaled
      _ = (x / 240) * (x ^ (1 - e)) ^ 2 / 4 := by
        rw [← Real.rpow_mul_natCast hx.le]
        have h: x ^ (3 - 2 * e) = x * x ^ ((1 - e) * ((2 : ℕ) : ℝ)) := by
          nth_rewrite 2 [← Real.rpow_one x]
          rw [← Real.rpow_add hx]
          congr 1
          push_cast
          ring
        rw [h]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (linear_band_size hN r) (sq_nonneg _)) (by norm_num)
  have hCS : (∑ T ∈ S, |E T|) ^ 2 ≤ (S.card : ℝ) * ∑ T ∈ S, E T ^ 2 := by
    simpa using sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) S
      (r := fun T => |E T|) (f := fun _ => 1) (g := fun T => E T ^ 2)
      (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun T _ => by simp [sq_abs])
  change (∑ T ∈ S, |E T|) ≤ (S.card : ℝ) * x ^ (1 - e) / 2
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).mp
  calc
    _ ≤ (S.card : ℝ) * ∑ T ∈ S, E T ^ 2 := hCS
    _ ≤ (S.card : ℝ) * ((S.card : ℝ) * (x ^ (1 - e)) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left (hSquare.trans hPad) (by positivity)
    _ = _ := by ring

private theorem sum_convolution_le_right_mass (N : ℕ) (S : Finset ℕ) {r : ℕ} (hr : r = 1 ∨ r = 2) {G : ℝ}
    (hT : ∀ T ∈ S, 3 * N < T ∧ T % 30 = bandResidue r) (ν : ℕ → ℝ)
    (hν₀ : ∀ n, 0 ≤ ν n) (hνOut : ∀ n, n ∉ Ioc N (2 * N) → ν n = 0)
    (hChen : ∀ n, ν n ≠ 0 → 3 < n ∧ LeftEndpoint n ∧ n % 5 ≠ 0 ∧ n % 5 ≠ 3)
    (hWeight : ∀ n, ν n ≤ Real.log ((3 * N : ℕ) : ℝ))
    (hMass : (∑ n ∈ Ioc N (2 * N), ν n) ≤ G * (N : ℝ) / scaleLog N) :
    (∑ T ∈ S, pairValue T ν ν) ≤ 2 * G * (N : ℝ) * ((rightChensResidue N r).card : ℝ) := by
  let I := Ioc N (2 * N)
  let R := rightChensResidue N r
  let onlyRight : ℕ → ℝ := fun n => if n ∈ R then ν n else 0
  have hOnlyRight₀ (a : ℕ) : 0 ≤ onlyRight a := by
    dsimp [onlyRight]
    split_ifs <;> first | exact hν₀ a | exact le_rfl
  have hPair (a b : ℕ) (ha : a ∈ I) (hb : b ∈ I) :
      (if a + b ∈ S then ν a * ν b else 0) ≤ onlyRight a * ν b + ν a * onlyRight b := by
    by_cases hS : a + b ∈ S
    · rw [ite_eq_left hS]
      by_cases hA : ν a = 0
      · simp [onlyRight, hA]
      by_cases hB : ν b = 0
      · simp [onlyRight, hB]
      obtain ⟨haLarge, haChen, ha₀, ha₃⟩ := hChen a hA
      obtain ⟨hbLarge, hbChen, hb₀, hb₃⟩ := hChen b hB
      obtain ⟨hSum, hThirty⟩ := hT (a + b) hS
      have hBand := band_residue_mod_six r
      have hSix : (a + b) % 6 = 4 := by omega
      have hBoth : a % 5 = r ∧ b % 5 = r := by
        rcases hr with rfl | rfl <;> simp [bandResidue] at hThirty <;> omega
      obtain ⟨haMod, hbMod⟩ := prime_pair_mod_six rfl hSix haChen.1 hbChen.1 haLarge hbLarge
      by_cases haRight : N + N / 2 < a
      · have hRa : a ∈ R := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp ha).2⟩, haChen, haMod⟩, hBoth.1⟩
        have heq : onlyRight a = ν a := ite_eq_left hRa
        rw [heq]
        exact le_add_of_nonneg_right (mul_nonneg (hν₀ a) (hOnlyRight₀ b))
      · have hRb : b ∈ R := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (mem_Ioc.mp hb).2⟩, hbChen, hbMod⟩, hBoth.2⟩
        have heq : onlyRight b = ν b := ite_eq_left hRb
        rw [heq]
        exact le_add_of_nonneg_left (mul_nonneg (hOnlyRight₀ a) (hν₀ b))
    · rw [ite_eq_right hS]
      exact add_nonneg (mul_nonneg (hOnlyRight₀ a) (hν₀ b)) (mul_nonneg (hν₀ a) (hOnlyRight₀ b))
  have hReindex : (∑ T ∈ S, pairValue T ν ν) =
      ∑ a ∈ I, ∑ b ∈ I, if a + b ∈ S then ν a * ν b else 0 := by
    simp_rw [← convolution_as_pairs _ I ν ν hνOut hνOut]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp
  have hRMass : (∑ a ∈ I, onlyRight a) ≤ scaleLog N * (R.card : ℝ) := by
    unfold onlyRight
    rw [← sum_filter]
    have hSubset : I.filter (· ∈ R) ⊆ R := fun a ha => (mem_filter.mp ha).2
    calc
      _ ≤ ∑ _a ∈ I.filter (· ∈ R), scaleLog N :=
        sum_le_sum fun a _ => (hWeight a).trans (scale_log_ge_block_log N)
      _ = ((I.filter (· ∈ R)).card : ℝ) * scaleLog N := by simp
      _ ≤ _ := by
        rw [mul_comm (scaleLog N)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hSubset)) (scale_log_pos N).le
  calc
    _ = ∑ a ∈ I, ∑ b ∈ I, if a + b ∈ S then ν a * ν b else 0 := hReindex
    _ ≤ ∑ a ∈ I, ∑ b ∈ I, (onlyRight a * ν b + ν a * onlyRight b) :=
      sum_le_sum fun a ha => sum_le_sum fun b hb => hPair a b ha hb
    _ = 2 * ((∑ a ∈ I, onlyRight a) * ∑ b ∈ I, ν b) := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
      ring
    _ ≤ 2 * ((scaleLog N * (R.card : ℝ)) * (G * (N : ℝ) / scaleLog N)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hRMass hMass (sum_nonneg fun n _ => hν₀ n)
        (mul_nonneg (scale_log_pos N).le (Nat.cast_nonneg _))
    _ = _ := by field_simp [(scale_log_pos N).ne']; ring

private theorem scale_log_le_three_block_log {N : ℕ} (hL : 1 ≤ Real.log ((3 * N : ℕ) : ℝ)) :
    scaleLog N ≤ 3 * Real.log ((3 * N : ℕ) : ℝ) := by
  have hB : 0 < ((3 * N : ℕ) : ℝ) := by
    by_contra! hz
    have h := (Nat.cast_nonneg (α := ℝ) (3 * N)).antisymm hz
    rw [← h, Real.log_zero] at hL
    norm_num at hL
  have hOne : (1 : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (fun h => hB.ne' (by simp [h])))
  have hLog := Real.log_le_log (show 0 < ((3 * N : ℕ) : ℝ) + 1 by positivity)
    (show ((3 * N : ℕ) : ℝ) + 1 ≤ 2 * ((3 * N : ℕ) : ℝ) by linarith)
  rw [Real.log_mul (by norm_num) hB.ne'] at hLog
  unfold scaleLog
  linarith only [hL, hLog, Real.log_two_lt_d9]

private theorem eventually_scale_ratio_ge (k : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ N : ℕ in atTop, B ≤ c * (N : ℝ) / scaleLog N ^ k := by
  have hHalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hGrowth := (tendsto_rpow_atTop hHalf).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hGrowth.eventually_ge_atTop (B / c),
    eventually_scale_log_pow_le k hHalf zero_lt_one, eventually_ge_atTop (1 : ℕ)] with N hBig hDen hN
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hBig' : B / c ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hBig
  have hDen' : scaleLog N ^ k ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by simpa using hDen
  apply (le_div_iff₀ (pow_pos (scale_log_pos N) _)).mpr
  calc
    _ ≤ B * (N : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hDen' hB
    _ ≤ ((N : ℝ) ^ (1 / 2 : ℝ) * c) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hBig') (by positivity)
    _ = c * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hx]; norm_num

private theorem right_window_chen_residue_log_two_of_blocks (hBlocks : RoughLogBlockSaving)
    {r : ℕ} (hr : r = 1 ∨ r = 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c' * (N : ℝ) / scaleLog N ^ 2 ≤ ((rightChensResidue N r).card : ℝ) := by
  obtain ⟨κ, c, K, G, hκ, _, hc, hK, hG, hBlock⟩ := hBlocks
  let e : ℝ := κ / 8
  have he : 0 < e := by dsimp [e]; positivity
  have hGap : 0 < 2 * κ - 4 * e := by dsimp [e]; linarith
  have hKPos : 0 < K := zero_lt_one.trans_le hK
  let a : ℝ := c / (3 * K ^ 4)
  have ha : 0 < a := by dsimp [a]; positivity
  let b : ℝ := a / (960 * G)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b, hb, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hBlock e he, eventually_linear_error_cap κ e hGap r, hLog.eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 he ha] with N hBlockN hLin hLogN hSmall
  obtain ⟨ν, m, u, v, hPositive, hChen, hMinor, hOut, hPoint, hFourier, hWeight, hMass, hMain⟩ := hBlockN
  obtain ⟨hN, hLin⟩ := hLin
  let S := linearBand N r
  let w : ℕ → ℝ := fun n => ν n + m n
  let D := scaleLog N
  let L := Real.log ((3 * N : ℕ) : ℝ)
  let H := a * (N : ℝ) / D ^ 2
  have hD : 0 < D := scale_log_pos N
  have hx : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 1 ≤ L := (show 1 ≤ Real.log (N : ℝ) from hLogN).trans
    (Real.log_le_log hx (Nat.cast_le.mpr (by omega)))
  have hH : 0 < H := by dsimp [H]; positivity
  have hLinSmall := hLin u w hOut (fun a ha' => (hPoint a ha').2) hFourier
  have hHGe : (N : ℝ) ^ (1 - e) ≤ H := by
    apply (le_div_iff₀ (sq_pos_of_pos hD)).mpr
    calc
      _ ≤ (N : ℝ) ^ (1 - e) * (a * (N : ℝ) ^ e) := mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = a * ((N : ℝ) ^ (1 - e) * (N : ℝ) ^ e) := by ring
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hFloor : H ≤ c * L ^ 2 * ((3 * N : ℕ) : ℝ) / (K * D) ^ 4 := by
    have hDLe : D ≤ 3 * L := scale_log_le_three_block_log hL
    have hD₂ : D ^ 2 / 9 ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ hD.le hDLe 2
      nlinarith only [h]
    calc
      _ = c * (D ^ 2 / 9) * ((3 * N : ℕ) : ℝ) / (K * D) ^ 4 := by
        dsimp only [H, a]
        push_cast
        field_simp [hKPos.ne', hD.ne']
        ring
      _ ≤ _ := by gcongr
  have hRow (T : ℕ) (hTMem : T ∈ S) : H + pairValue T u w ≤ pairValue T ν ν := by
    obtain ⟨hT, hu, hThirty, _⟩ := linear_band_geometry hN hTMem
    have hBand := band_residue_mod_six r
    have hModel := hMain T (by omega) hu (by omega)
    change c * L ^ 2 * ((3 * N : ℕ) : ℝ) / (K * D) ^ 4 + pairValue T v w ≤ pairValue T m m at hModel
    have hSieve := lower_sieve_pair T ν m u v (fun a => (hPositive a).1) (fun a => (hPositive a).2) hMinor
    change pairValue T m m + pairValue T u w - pairValue T v w ≤ pairValue T ν ν at hSieve
    linarith only [hModel, hSieve, hFloor]
  have hEMinus : -((S.card : ℝ) * H / 2) ≤ ∑ T ∈ S, pairValue T u w := by
    have hLargeE : (∑ T ∈ S, |pairValue T u w|) ≤ (S.card : ℝ) * H / 2 :=
      hLinSmall.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hHGe (by positivity)) (by norm_num))
    calc
      _ ≤ -(∑ T ∈ S, |pairValue T u w|) := neg_le_neg hLargeE
      _ = ∑ T ∈ S, -|pairValue T u w| := by rw [sum_neg_distrib]
      _ ≤ _ := sum_le_sum fun T _ => neg_abs_le _
  have hSumOrder : (S.card : ℝ) * H + (∑ T ∈ S, pairValue T u w) ≤ ∑ T ∈ S, pairValue T ν ν := by
    calc
      _ = ∑ T ∈ S, (H + pairValue T u w) := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hRow
  have hMainLo : (N : ℝ) * H / 480 ≤ ∑ T ∈ S, pairValue T ν ν := by
    calc
      _ = ((N : ℝ) / 240) * H / 2 := by ring
      _ ≤ (S.card : ℝ) * H / 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (linear_band_size hN r) hH.le) (by norm_num)
      _ ≤ _ := by linarith only [hSumOrder, hEMinus]
  have hUpper := sum_convolution_le_right_mass N S hr (fun T hT =>
    ⟨(linear_band_geometry hN hT).1, (linear_band_geometry hN hT).2.2.1⟩)
    ν (fun n => (hPositive n).1)
    (fun n hn => by linarith only [(hOut n hn).2, (hPositive n).1, (hPositive n).2]) hChen hWeight hMass
  apply le_of_mul_le_mul_right _ (show 0 < 2 * G * (N : ℝ) by positivity)
  calc
    _ = (N : ℝ) * H / 480 := by
      dsimp only [b, H, D]
      field_simp [hG.ne', hD.ne']
      ring
    _ ≤ 2 * G * (N : ℝ) * ((rightChensResidue N r).card : ℝ) := hMainLo.trans hUpper
    _ = _ := by ring

theorem right_window_sixteen_five_hits_log_two_of_blocks (hBlocks : RoughLogBlockSaving) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c' * (N : ℝ) / scaleLog N ^ 2 ≤ ((RightWindowSixteenFiveHits N).card : ℝ) := by
  obtain ⟨b, hb, N₀, hCount⟩ := right_window_chen_residue_log_two_of_blocks hBlocks (r := 1) (Or.inl rfl)
  refine ⟨b / 2, half_pos hb, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_scale_ratio_ge 2 hb 10 (by norm_num)] with N hN hMargin
  have hBoundary : ((rightChensResidue N 1).card : ℝ) ≤ ((RightWindowSixteenFiveHits N).card : ℝ) + 5 := by
    exact_mod_cast right_chens_le_hits_add N
  rw [show (b / 2) * (N : ℝ) / scaleLog N ^ 2 = (b * (N : ℝ) / scaleLog N ^ 2) / 2 by ring]
  linarith only [hCount N hN, hBoundary, hMargin]

/-- In every sufficiently large original right-hand window, the true fixed-five
representations in the sixteen modulo thirty class occur at the two-logarithm scale. -/
theorem right_window_sixteen_five_hits_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((RightWindowSixteenFiveHits N).card : ℝ) :=
  right_window_sixteen_five_hits_log_two_of_blocks rough_logarithmic_block

theorem right_window_five_hits_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((RightWindowFiveHits N).card : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := right_window_sixteen_five_hits_log_two
  exact ⟨c, hc, N₀, fun N hN => (h N hN).trans (Nat.cast_le.mpr (card_le_card (filter_subset ..)))⟩

theorem right_window_hits_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c * (N : ℝ) / scaleLog N ^ 2 ≤ ((RightWindowHits N).card : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := right_window_five_hits_log_two
  exact ⟨c, hc, N₀, fun N hN => (h N hN).trans
    (Nat.cast_le.mpr (card_le_card (right_window_five_subset N)))⟩

/-- Targets in the actual right-hand window represented using the single right endpoint `q`. -/
noncomputable def RightWindowShiftHits (N s q : ℕ) : Finset ℕ :=
  (RightWindowHits N).filter (fun n => n % 30 = s ∧ q ≤ n ∧ LeftEndpoint (n - q))

private theorem right_chens_le_shift_hits_add (N r s q : ℕ)
    (hq : RightEndpoint q) (hqSix : q % 6 = 5)
    (hResidue : ∀ p : ℕ, p % 6 = 5 → p % 5 = r → (p + q) % 30 = s) :
    (rightChensResidue N r).card ≤ (RightWindowShiftHits N s q).card + q := by
  let P := rightChensResidue N r
  let A := P.filter (fun p => p + q ≤ 2 * N)
  let B := P.filter (fun p => ¬ p + q ≤ 2 * N)
  have hA : A.card ≤ (RightWindowShiftHits N s q).card := by
    apply card_le_card_of_injOn (fun p => p + q)
    · intro p hp
      obtain ⟨hpR, hpTop⟩ := mem_filter.mp hp
      obtain ⟨hpOld, hpFive⟩ := mem_filter.mp hpR
      obtain ⟨hpI, hpChen, hpSix⟩ := mem_filter.mp hpOld
      have hpLo := (mem_Icc.mp hpI).1
      have hSub : p + q - q = p := by omega
      change p + q ∈ RightWindowShiftHits N s q
      refine mem_filter.mpr ⟨?_, hResidue p hpSix hpFive, by omega, by rwa [hSub]⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hpTop⟩, by omega, ?_⟩
      exact ⟨p, mem_range.mpr (by omega), hpChen, by rwa [show p + q - p = q by omega]⟩
    · intro p _ p' _ h
      change p + q = p' + q at h
      omega
  have hB : B.card ≤ q := by
    have hSubset : B ⊆ Icc (2 * N + 1 - q) (2 * N) := by
      intro p hp
      obtain ⟨hpR, hpAbove⟩ := mem_filter.mp hp
      have hpTop := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hpR).1).1).2
      exact mem_Icc.mpr ⟨by omega, hpTop⟩
    exact (card_le_card hSubset).trans (by rw [Nat.card_Icc]; omega)
  have hAdd : A.card + B.card = P.card := card_filter_add_card_filter_not _
  change P.card ≤ (RightWindowShiftHits N s q).card + q
  omega

private theorem prime_has_at_most_two_factors {n : ℕ} (hn : n.Prime) : P2 n := by
  change n.primeFactorsList.length ≤ 2
  rw [Nat.primeFactorsList_prime hn]
  simp

private theorem twenty_five_has_at_most_two_factors : P2 25 := by
  have h : (25 : ℕ).primeFactorsList.length =
      ((5 : ℕ).primeFactorsList ++ (5 : ℕ).primeFactorsList).length :=
    (Nat.perm_primeFactorsList_mul (by decide : (5 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0)).length_eq
  rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at h
  exact h.le

private theorem fixed_right_endpoint {q : ℕ} (h : q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23) : RightEndpoint q := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨⟨by decide, prime_has_at_most_two_factors (n := 7) (by decide)⟩,
      by decide, prime_has_at_most_two_factors (n := 13) (by decide)⟩
  · exact ⟨⟨by decide, prime_has_at_most_two_factors (n := 13) (by decide)⟩,
      by decide, prime_has_at_most_two_factors (n := 19) (by decide)⟩
  · exact ⟨⟨by decide, prime_has_at_most_two_factors (n := 19) (by decide)⟩,
      by decide, twenty_five_has_at_most_two_factors⟩
  · exact ⟨⟨by decide, twenty_five_has_at_most_two_factors⟩,
      by decide, prime_has_at_most_two_factors (n := 31) (by decide)⟩

private theorem branch_assignment {s : ℕ} (hs : s < 30) (h6 : s % 6 = 4) :
    ∃ r q : ℕ, (r = 1 ∨ r = 2) ∧ q ∈ ({5, 11, 17, 23} : Finset ℕ) ∧ q ≤ 23 ∧
      RightEndpoint q ∧ q % 6 = 5 ∧ ∀ p : ℕ, p % 6 = 5 → p % 5 = r → (p + q) % 30 = s := by
  have hCases : s = 4 ∨ s = 10 ∨ s = 16 ∨ s = 22 ∨ s = 28 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 23, Or.inl rfl, by simp, by decide, fixed_right_endpoint (by decide), by decide, by omega⟩
  · exact ⟨2, 23, Or.inr rfl, by simp, by decide, fixed_right_endpoint (by decide), by decide, by omega⟩
  · exact ⟨1, 5, Or.inl rfl, by simp, by decide, fixed_right_endpoint (by decide), by decide, by omega⟩
  · exact ⟨1, 11, Or.inl rfl, by simp, by decide, fixed_right_endpoint (by decide), by decide, by omega⟩
  · exact ⟨1, 17, Or.inl rfl, by simp, by decide, fixed_right_endpoint (by decide), by decide, by omega⟩

/-- Each of the five admissible modulo-thirty classes has the same two-logarithm lower bound,
    with an explicitly chosen single true right endpoint in each class. -/
theorem right_window_all_mod_thirty_hits_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ s < 30, s % 6 = 4 →
      ∃ q ∈ ({5, 11, 17, 23} : Finset ℕ), RightEndpoint q ∧ ∀ N ≥ N₀,
        c * (N : ℝ) / scaleLog N ^ 2 ≤ ((RightWindowShiftHits N s q).card : ℝ) := by
  obtain ⟨b₁, hb₁, N₁, hCount₁⟩ :=
    right_window_chen_residue_log_two_of_blocks rough_logarithmic_block (r := 1) (Or.inl rfl)
  obtain ⟨b₂, hb₂, N₂, hCount₂⟩ :=
    right_window_chen_residue_log_two_of_blocks rough_logarithmic_block (r := 2) (Or.inr rfl)
  let b := min b₁ b₂
  have hb : 0 < b := lt_min hb₁ hb₂
  obtain ⟨N₃, hMargin⟩ := eventually_atTop.mp (eventually_scale_ratio_ge 2 hb 46 (by norm_num))
  refine ⟨b / 2, half_pos hb, max (max N₁ N₂) N₃, ?_⟩
  intro s hs h6
  obtain ⟨r, q, hr, hqMem, hqBound, hq, hqSix, hRes⟩ := branch_assignment hs h6
  refine ⟨q, hqMem, hq, ?_⟩
  intro N hN
  have hN₁ := ((le_max_left N₁ N₂).trans (le_max_left (max N₁ N₂) N₃)).trans hN
  have hN₂ := ((le_max_right N₁ N₂).trans (le_max_left (max N₁ N₂) N₃)).trans hN
  have hN₃ := (le_max_right (max N₁ N₂) N₃).trans hN
  have hLeft : b * (N : ℝ) / scaleLog N ^ 2 ≤ ((rightChensResidue N r).card : ℝ) := by
    rcases hr with rfl | rfl
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
        (sq_nonneg _)).trans (hCount₁ N hN₁)
    · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
        (sq_nonneg _)).trans (hCount₂ N hN₂)
  have hBoundary : ((rightChensResidue N r).card : ℝ) ≤
      ((RightWindowShiftHits N s q).card : ℝ) + 23 := by
    exact_mod_cast (right_chens_le_shift_hits_add N r s q hq hqSix hRes).trans (Nat.add_le_add_left hqBound _)
  rw [show (b / 2) * (N : ℝ) / scaleLog N ^ 2 = (b * (N : ℝ) / scaleLog N ^ 2) / 2 by ring]
  linarith only [hLeft, hBoundary, hMargin N hN₃]

theorem right_window_all_mod_thirty_counts_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s < 30, s % 6 = 4 →
      c * (N : ℝ) / scaleLog N ^ 2 ≤ (((RightWindowHits N).filter (fun n => n % 30 = s)).card : ℝ) := by
  obtain ⟨c, hc, N₀, h⟩ := right_window_all_mod_thirty_hits_log_two
  refine ⟨c, hc, N₀, fun N hN s hs h6 => ?_⟩
  obtain ⟨q, _, _, hQ⟩ := h s hs h6
  exact (hQ N hN).trans (Nat.cast_le.mpr (card_le_card (fun n hn => by
    obtain ⟨hIn, hR, _, _⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hIn, hR⟩)))

theorem inverse_moment_le_card_sub_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ChenCorrelationReduction.inverseMoment N ≤ ((ChenCorrelationReduction.matchedTargets N).card : ℝ) -
        c * (N : ℝ) / scaleLog N ^ 2 := by
  obtain ⟨c, hc, N₀, h⟩ := right_window_hits_log_two
  refine ⟨c / 2, half_pos hc, N₀, ?_⟩
  intro N hN
  have hInv := ChenInverseMomentBoundary.inverse_moment_le_card_sub_half N
  rw [ChenInverseMomentBoundary.positive_multiplicity_eq_right_hits] at hInv
  rw [show (c / 2) * (N : ℝ) / scaleLog N ^ 2 = (c * (N : ℝ) / scaleLog N ^ 2) / 2 by ring]
  linarith only [hInv, h N hN]

private theorem matched_targets_upper (N : ℕ) :
    ((ChenCorrelationReduction.matchedTargets N).card : ℝ) ≤ (N : ℝ) / 12 + 1 := by
  let base := N + N / 2 + 1
  let f : ℕ → ℕ := fun n => (n - base) / 6
  have hCard : (ChenCorrelationReduction.matchedTargets N).card ≤ (range (N / 12 + 1)).card := by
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
  have h : (ChenCorrelationReduction.matchedTargets N).card * 12 ≤ N + 12 := by omega
  have hR : ((ChenCorrelationReduction.matchedTargets N).card : ℝ) * 12 ≤ (N : ℝ) + 12 := by
    exact_mod_cast h
  linarith

theorem inverse_moment_le_linear_sub_log_two :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ChenCorrelationReduction.inverseMoment N ≤ (N : ℝ) / 12 - c * (N : ℝ) / scaleLog N ^ 2 := by
  obtain ⟨c, hc, N₀, hInv⟩ := inverse_moment_le_card_sub_log_two
  refine ⟨c / 2, half_pos hc, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_scale_ratio_ge 2 (half_pos hc) 1 zero_le_one]
    with N hN hMargin
  rw [show (c / 2) * (N : ℝ) / scaleLog N ^ 2 = (c * (N : ℝ) / scaleLog N ^ 2) / 2 by ring] at hMargin ⊢
  linarith only [hInv N hN, matched_targets_upper N, hMargin]

#print axioms right_window_sixteen_five_hits_log_two
#print axioms right_window_all_mod_thirty_hits_log_two
#print axioms right_window_all_mod_thirty_counts_log_two
#print axioms inverse_moment_le_linear_sub_log_two

end Chen39NextPositive

