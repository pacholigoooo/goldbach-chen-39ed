import Mathlib
import Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

/-!
# A one-sided sieve bound for zero shared Chen representations

The finite convolution Parseval calculation below is adapted from the
Apache-2.0 Goldbach project, ChenPrescribedProgressions, revision
de423746b17cfa099340988b7f9f45a04039cdf6.
-/

namespace ChenZeroTransfer

noncomputable section

open Finset Filter
open ChenSquareSample ChenSquareSample.ChenMinor
open scoped BigOperators Classical Topology

private theorem primeSum_eq_sum (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    primeSum S w x = ∑ a ∈ S, (w a : ℂ) * GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) :=
  rfl

private theorem primeSum_continuous (S : Finset ℕ) (w : ℕ → ℝ) : Continuous (primeSum S w) := by
  have heq : primeSum S w = fun x => ∑ a ∈ S, (w a : ℂ) * GoldbachTripleMomentCharacter.E (((-(a : ℤ) : ℤ) : ℝ) * x) :=
    funext (primeSum_eq_sum S w)
  rw [heq]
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

private theorem l2_conv_bound (N : ℕ) (u g : ℕ → ℝ) {M : ℝ}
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

abbrev Shared (n : ℕ) : Prop :=
  ∃ p ∈ range (n + 1), IsChen p ∧ IsChen (n - p) ∧ IsChen (n - p + 6)

def window (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4)

def failures (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ ¬ Shared n)

def endpoints (N : ℕ) : Finset ℕ :=
  (Ioc N (2 * N)).filter (fun q => IsChen q ∧ IsChen (q + 6))

def endpointWeight (N q : ℕ) : ℝ := if q ∈ endpoints N then 1 else 0

def leftModel (N : ℕ) (m v : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p ∈ Ioc N (2 * N) then m p - v p else 0

def surplus (N : ℕ) (m v : ℕ → ℝ) (n : ℕ) : ℝ :=
  pairValue n (leftModel N m v) (endpointWeight N)

/-- The same weights and ordinary two-summand calibration as in the published block theorem. -/
def SieveBlock (N : ℕ) (κ e : ℝ) (ν m u v : ℕ → ℝ) : Prop :=
  (∀ p, 0 ≤ ν p ∧ 0 ≤ m p) ∧ (∀ p, ν p ≠ 0 → 3 < p ∧ IsChen p) ∧
  (∀ p, m p + u p - v p ≤ ν p) ∧
  (∀ p, p ∉ Ioc N (2 * N) → u p = 0 ∧ ν p + m p = 0) ∧
  (∀ p ∈ Ioc N (2 * N), |u p| ≤ (N : ℝ) ^ e ∧ |ν p + m p| ≤ (N : ℝ) ^ e) ∧
  FourierBound (Ioc N (2 * N)) u ((N : ℝ) ^ (1 - κ)) ∧
  ∀ T : ℕ, 5 * (2 * N) ≤ 4 * T → 4 * T ≤ 7 * (2 * N) → T % 6 = 4 →
    (N : ℝ) ^ (1 - e) + pairValue T v (fun p => ν p + m p) ≤ pairValue T m m

theorem sieve_blocks_exist : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧
    ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, ∃ ν m u v, SieveBlock N κ e ν m u v :=
  ChenSquareSample.ChenMinor.block_saving

private theorem endpoint_energy (N : ℕ) :
    ∑ q ∈ Ioc N (2 * N), (endpointWeight N q) ^ 2 = ((endpoints N).card : ℝ) := by
  have hsub : endpoints N ⊆ Ioc N (2 * N) := filter_subset _ _
  have hRestrict := sum_subset (f := fun q => (endpointWeight N q) ^ 2) hsub (by
    intro q _ hq
    simp [endpointWeight, hq])
  rw [← hRestrict]
  calc
    _ = ∑ _q ∈ endpoints N, (1 : ℝ) :=
      sum_congr rfl (fun q hq => by simp [endpointWeight, hq])
    _ = _ := by simp

private theorem genuine_pair_eq_zero {N n : ℕ} {ν : ℕ → ℝ}
    (hν : ∀ p, ν p ≠ 0 → 3 < p ∧ IsChen p) (hn : ¬ Shared n) :
    pairValue n ν (endpointWeight N) = 0 := by
  apply sum_eq_zero
  intro p hp
  by_cases hq : n - p ∈ endpoints N
  · obtain ⟨_, hqChen, hqSix⟩ := mem_filter.mp hq
    have hz : ν p = 0 := by
      by_contra h
      exact hn ⟨p, hp, (hν p h).2, hqChen, hqSix⟩
    rw [hz, zero_mul]
  · simp [endpointWeight, hq]

private theorem surplus_le_negative_error {N n : ℕ} {κ e : ℝ} {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) (hn : ¬ Shared n) :
    surplus N m v n ≤ -pairValue n u (endpointWeight N) := by
  obtain ⟨hNonneg, hν, hMinor, hOut, _, _, _⟩ := hb
  have hLower (p : ℕ) : leftModel N m v p + u p ≤ ν p := by
    by_cases hp : p ∈ Ioc N (2 * N)
    · simp only [leftModel, hp, ite_true]
      linarith only [hMinor p]
    · simp only [leftModel, hp, ite_false, (hOut p hp).1, zero_add]
      exact (hNonneg p).1
  have hWeight (q : ℕ) : 0 ≤ endpointWeight N q := by
    unfold endpointWeight
    split <;> norm_num
  have hSum : surplus N m v n + pairValue n u (endpointWeight N) ≤
      pairValue n ν (endpointWeight N) := by
    simp only [surplus, pairValue, ← sum_add_distrib, ← add_mul]
    exact sum_le_sum (fun p _ => mul_le_mul_of_nonneg_right (hLower p) (hWeight _))
  rw [genuine_pair_eq_zero hν hn] at hSum
  linarith only [hSum]

/-- On any set of genuine failures, the positive part of the one-sided model has
    total squared mass at most the Fourier error times the exact number of right endpoints. -/
theorem square_surplus_on_failures {N : ℕ} {κ e : ℝ} {ν m u v : ℕ → ℝ}
    (hb : SieveBlock N κ e ν m u v) (A : Finset ℕ) (hRange : A ⊆ range (4 * N + 1))
    (hFail : ∀ n ∈ A, ¬ Shared n) :
    ∑ n ∈ A, (max 0 (surplus N m v n)) ^ 2 ≤
      ((N : ℝ) ^ (1 - κ)) ^ 2 * ((endpoints N).card : ℝ) := by
  have hPoint (n : ℕ) (hn : n ∈ A) :
      max 0 (surplus N m v n) ≤ |pairValue n u (endpointWeight N)| :=
    max_le (abs_nonneg _) ((surplus_le_negative_error hb (hFail n hn)).trans (neg_le_abs _))
  have hOut (q : ℕ) (hq : q ∉ Ioc N (2 * N)) : endpointWeight N q = 0 := by
    have h : q ∉ endpoints N := fun h => hq (mem_filter.mp h).1
    simp [endpointWeight, h]
  have hL2 := l2_conv_bound N u (endpointWeight N) (M := (N : ℝ) ^ (1 - κ))
    (fun p hp => (hb.2.2.2.1 p hp).1) hOut hb.2.2.2.2.2.1
  rw [endpoint_energy] at hL2
  calc
    _ ≤ ∑ n ∈ A, (pairValue n u (endpointWeight N)) ^ 2 := by
      apply sum_le_sum
      intro n hn
      simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left 0 _) (hPoint n hn) 2
    _ ≤ ∑ n ∈ range (4 * N + 1), (pairValue n u (endpointWeight N)) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hRange (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hL2

def scale (X : ℕ) : ℕ := 3 * X / 5

def level (N : ℕ) (κ : ℝ) : ℝ := (N : ℝ) ^ (1 - κ / 2)

def lowTargets (X : ℕ) (κ : ℝ) (m v : ℕ → ℝ) : Finset ℕ :=
  (window X).filter (fun n => surplus (scale X) m v n < level (scale X) κ)

def highFailures (X : ℕ) (κ : ℝ) (m v : ℕ → ℝ) : Finset ℕ :=
  (failures X).filter (fun n => level (scale X) κ ≤ surplus (scale X) m v n)

theorem scale_in_calibrated_band {X T : ℕ} (hX : 40 ≤ X) (hT : T ∈ window X) :
    5 * (2 * scale X) ≤ 4 * T ∧ 4 * T ≤ 7 * (2 * scale X) := by
  obtain ⟨hI, _⟩ := mem_filter.mp hT
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hI
  unfold scale
  omega

/-- Every true failure with a model value at least the indicated level
    consumes that much Fourier error. The statement uses the original window. -/
theorem high_failures_bound {X : ℕ} (hX : 20 ≤ X) {κ e : ℝ} (hκ : κ ≤ 1 / 4)
    {ν m u v : ℕ → ℝ} (hb : SieveBlock (scale X) κ e ν m u v) :
    ((highFailures X κ m v).card : ℝ) ≤ (X : ℝ) ^ (1 - κ) := by
  let N := scale X
  let A := highFailures X κ m v
  have hN₀ : 0 < N := by dsimp [N, scale]; omega
  have hN : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hNX : (N : ℝ) ≤ X := by
    exact_mod_cast (show N ≤ X by dsimp [N, scale]; omega)
  have hRange : A ⊆ range (4 * N + 1) := by
    intro n hn
    have hf := (mem_filter.mp hn).1
    have hi := (mem_Icc.mp (mem_filter.mp hf).1).2
    apply mem_range.mpr
    dsimp [N, scale]
    omega
  have hFail (n : ℕ) (hn : n ∈ A) : ¬ Shared n :=
    (mem_filter.mp (mem_filter.mp hn).1).2.2
  have hLevel : 0 < level N κ := Real.rpow_pos_of_pos hN _
  have hLo : (A.card : ℝ) * (level N κ) ^ 2 ≤ ∑ n ∈ A, (max 0 (surplus N m v n)) ^ 2 := by
    calc
      _ = ∑ _n ∈ A, (level N κ) ^ 2 := by simp
      _ ≤ _ := sum_le_sum fun n hn => pow_le_pow_left₀ hLevel.le
        ((mem_filter.mp hn).2.trans (le_max_right 0 (surplus N m v n))) 2
  have hCard : ((endpoints N).card : ℝ) ≤ N := by
    have h := card_le_card (filter_subset (fun q => IsChen q ∧ IsChen (q + 6)) (Ioc N (2 * N)))
    exact_mod_cast (show (endpoints N).card ≤ N by
      simpa only [endpoints, Nat.card_Ioc, show 2 * N - N = N by omega] using h)
  have hPower : ((N : ℝ) ^ (1 - κ)) ^ 2 * (N : ℝ) =
      (N : ℝ) ^ (1 - κ) * (level N κ) ^ 2 := by
    unfold level
    calc
      _ = (N : ℝ) ^ (((1 - κ) + (1 - κ)) + 1) := by
        rw [Real.rpow_add hN, Real.rpow_add hN, Real.rpow_one, sq]
      _ = (N : ℝ) ^ ((1 - κ) + ((1 - κ / 2) + (1 - κ / 2))) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hN, Real.rpow_add hN, sq]
  have hBound := hLo.trans ((square_surplus_on_failures hb A hRange hFail).trans
    (mul_le_mul_of_nonneg_left hCard (sq_nonneg _)))
  rw [hPower] at hBound
  exact (le_of_mul_le_mul_right hBound (pow_pos hLevel 2)).trans
    (Real.rpow_le_rpow hN.le hNX (by linarith only [hκ]))

theorem failures_le_low_add_power {X : ℕ} (hX : 20 ≤ X) {κ e : ℝ} (hκ : κ ≤ 1 / 4)
    {ν m u v : ℕ → ℝ} (hb : SieveBlock (scale X) κ e ν m u v) :
    ((failures X).card : ℝ) ≤ ((lowTargets X κ m v).card : ℝ) + (X : ℝ) ^ (1 - κ) := by
  have hsub : failures X ⊆ lowTargets X κ m v ∪ highFailures X κ m v := by
    intro n hn
    obtain ⟨hI, hmod, _⟩ := mem_filter.mp hn
    by_cases hl : surplus (scale X) m v n < level (scale X) κ
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hI, hmod⟩, hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, le_of_not_gt hl⟩)
  have hNat := (card_le_card hsub).trans (card_union_le _ _)
  have hReal : ((failures X).card : ℝ) ≤ (lowTargets X κ m v).card + (highFailures X κ m v).card := by
    exact_mod_cast hNat
  linarith only [hReal, high_failures_bound hX hκ hb]

/-- The outstanding lower-tail estimate for a calibrated model of the left summand.
    The right summands here are actual gap-six endpoints. -/
def ModelEstimate : Prop :=
  ∃ κ η C : ℝ, 0 < κ ∧ κ ≤ 1 / 4 ∧ 0 < η ∧ 0 < C ∧
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ ν m u v, SieveBlock (scale X) κ (κ / 8) ν m u v ∧
      ((lowTargets X κ m v).card : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

theorem frozen_of_model_estimate (hm : ModelEstimate) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((failures X).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨κ, η, C, hκ, hκ₁, hη, hC, X₀, hModel⟩ := hm
  let δ := min κ η
  have hδκ : δ ≤ κ := min_le_left _ _
  have hδη : δ ≤ η := min_le_right _ _
  refine ⟨δ, C + 1, lt_min hκ hη, by linarith only [hδκ,hκ₁], by positivity, max X₀ 20, ?_⟩
  intro X hX
  have h20 := (le_max_right X₀ 20).trans hX
  obtain ⟨ν, m, u, v, hb, hLow⟩ := hModel X ((le_max_left _ _).trans hX)
  have h1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hkPow := Real.rpow_le_rpow_of_exponent_le h1 (sub_le_sub_left hδκ (1 : ℝ))
  have hePow := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h1 (sub_le_sub_left hδη (1 : ℝ))) hC.le
  linarith only [failures_le_low_add_power h20 hκ₁ hb, hLow, hkPow, hePow]

end
end ChenZeroTransfer
