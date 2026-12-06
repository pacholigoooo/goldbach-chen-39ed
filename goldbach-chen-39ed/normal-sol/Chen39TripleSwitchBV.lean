import Chen39TripleSwitchCounts
import Chen39TripleSwitchSeven
import Chen39TripleBVCompression
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Finite stock and endpoint reduction for the reverse Chen sieve in 39ed. -/

namespace Chen39TripleSwitchBV

open Finset Filter
open scoped Classical Topology

abbrev StockPoint := (ℕ × ℕ) × ℕ

def value (x : StockPoint) : ℕ := x.1.1 * x.1.2 * x.2

def lowPrimes (Z Y : ℕ) : Finset ℕ := (Ico Z Y).filter Nat.Prime

def highPrimes (Y N : ℕ) : Finset ℕ := (Icc Y N).filter Nat.Prime

def pairCount (R S : Finset ℕ) (m : ℕ) : ℕ :=
  ((R ×ˢ S).filter fun p => p.1 * p.2 = m).card

theorem switch_pairCount_le_one (Z Y N m : ℕ) :
    pairCount (lowPrimes Z Y) (highPrimes Y N) m ≤ 1 := by
  apply Chen39TripleSwitch.one_low_one_high_coefficient
  intro p hp
  obtain ⟨hBox, hMul⟩ := mem_filter.mp hp
  obtain ⟨hr, hs⟩ := mem_product.mp hBox
  obtain ⟨hrRange, hrPrime⟩ := mem_filter.mp hr
  obtain ⟨hsRange, hsPrime⟩ := mem_filter.mp hs
  exact ⟨hrPrime, hsPrime, (mem_Ico.mp hrRange).2, (mem_Icc.mp hsRange).1, hMul⟩

/-- The finite box groups exactly by the low prime times one high prime. -/
theorem sum_stock_eq_pairCount {A : Type*} [AddCommMonoid A]
    (R S V : Finset ℕ) (f : ℕ → A) :
    (∑ x ∈ (R ×ˢ S) ×ˢ V, f (value x)) =
      ∑ m ∈ (R ×ˢ S).image (fun p => p.1 * p.2),
        ∑ v ∈ V, pairCount R S m • f (m * v) := by
  rw [sum_product]
  calc
    _ = ∑ m ∈ (R ×ˢ S).image (fun p => p.1 * p.2),
        ∑ p ∈ (R ×ˢ S).filter (fun p => p.1 * p.2 = m), ∑ v ∈ V, f (value (p, v)) := by
      exact (sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
        (fun p hp => mem_image_of_mem _ hp) (fun p => ∑ v ∈ V, f (value (p, v)))).symm
    _ = _ := by
      apply sum_congr rfl
      intro m _
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      calc
        _ = ∑ _p ∈ (R ×ˢ S).filter (fun p => p.1 * p.2 = m), f (m * v) := by
          apply sum_congr rfl
          intro p hp
          change f (p.1 * p.2 * v) = _
          rw [(mem_filter.mp hp).2]
        _ = _ := by simp [pairCount]

theorem pairCount_eq_zero_of_not_mem {R S : Finset ℕ} {m : ℕ}
    (hm : m ∉ (R ×ˢ S).image (fun p => p.1 * p.2)) : pairCount R S m = 0 := by
  rw [pairCount, card_eq_zero]
  apply filter_eq_empty_iff.mpr
  intro p hp h
  exact hm (mem_image.mpr ⟨p, hp, h⟩)

/-- Sharp product cutoff as a bilinear sum. Both factor cutoffs stay in the
coefficients, and the changing upper endpoint is the integer quotient U/m. -/
theorem stock_prefix_eq_hyperbola (R S V : Finset ℕ) (U T : ℕ)
    (hPair : ∀ r ∈ R, ∀ s ∈ S, T < r * s) (hHigh : ∀ v ∈ V, T < v)
    (K : ℕ → ℂ) :
    (∑ x ∈ (R ×ˢ S) ×ˢ V, if value x ≤ U then K (value x) else 0) =
      ∑ m ∈ Ioc T U, ∑ v ∈ Ioc T (U / m),
        (pairCount R S m : ℂ) * (if v ∈ V then 1 else 0) * K (m * v) := by
  rw [sum_stock_eq_pairCount R S V (fun t => if t ≤ U then K t else 0)]
  let M := (R ×ˢ S).image (fun p => p.1 * p.2)
  let G (m : ℕ) := ∑ v ∈ Ioc T (U / m),
    (pairCount R S m : ℂ) * (if v ∈ V then 1 else 0) * K (m * v)
  have hmT (m : ℕ) (hm : m ∈ M) : T < m := by
    obtain ⟨⟨r, s⟩, hrs, rfl⟩ := mem_image.mp hm
    exact hPair r (mem_product.mp hrs).1 s (mem_product.mp hrs).2
  have extCol (m : ℕ) (hm : m ∈ M) :
      (∑ v ∈ V, pairCount R S m • (if m * v ≤ U then K (m * v) else 0)) = G m := by
    have hPos : 0 < m := (Nat.zero_le T).trans_lt (hmT m hm)
    have hEq : V.filter (fun v => m * v ≤ U) = (Ioc T (U / m)).filter (· ∈ V) := by
      ext v
      simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hPos, mul_comm v m]
      exact ⟨fun h => ⟨⟨hHigh _ h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    simp only [G, nsmul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul, mul_one]
    rw [← sum_filter, ← sum_filter, hEq]
  calc
    _ = ∑ m ∈ M, G m := sum_congr rfl extCol
    _ = ∑ m ∈ M ∩ Ioc T U, G m := by
      symm
      apply sum_subset inter_subset_left
      intro m hm hNot
      have hmU : U < m := by
        by_contra! hu
        exact hNot (mem_inter.mpr ⟨hm, mem_Ioc.mpr ⟨hmT m hm, hu⟩⟩)
      simp [G, Nat.div_eq_of_lt hmU]
    _ = _ := by
      apply sum_subset inter_subset_right
      intro m hm hNot
      have hn : m ∉ M := fun h => hNot (mem_inter.mpr ⟨h, hm⟩)
      simp [G, pairCount_eq_zero_of_not_mem hn]

noncomputable def windowMass (R S V : Finset ℕ) (L U : ℕ) (A : ℕ → Prop) : ℝ :=
  ∑ x ∈ (R ×ˢ S) ×ˢ V, if L < value x ∧ value x ≤ U ∧ A (value x) then 1 else 0

noncomputable def centeredError (R S V : Finset ℕ) (L U h a : ℕ) : ℝ :=
  windowMass R S V L U (fun t => t ≡ a [MOD h]) -
    windowMass R S V L U (fun t => t.Coprime h) / (h.totient : ℝ)

theorem windowMass_eq_prefix_sub (R S V : Finset ℕ) {L U : ℕ} (hLU : L ≤ U)
    (A : ℕ → Prop) :
    windowMass R S V L U A = windowMass R S V 0 U A - windowMass R S V 0 L A := by
  unfold windowMass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases ha : A (value x)
  · rcases lt_or_ge (value x) 1 with h0 | h1
    · simp [show value x = 0 by omega]
    · rcases le_or_gt (value x) L with hlo | hlo
      · norm_num [ha, show 0 < value x by omega, hlo, hlo.trans hLU, not_lt.mpr hlo]
      · by_cases hhi : value x ≤ U
        · norm_num [ha, show 0 < value x by omega, hlo, hhi, not_le.mpr hlo]
        · simp [ha, hhi, not_le.mpr hlo]
  · simp [ha]

theorem centeredError_eq_prefix_sub (R S V : Finset ℕ) {L U : ℕ} (hLU : L ≤ U)
    (h a : ℕ) :
    centeredError R S V L U h a =
      centeredError R S V 0 U h a - centeredError R S V 0 L h a := by
  unfold centeredError
  rw [windowMass_eq_prefix_sub R S V hLU, windowMass_eq_prefix_sub R S V hLU, sub_div]
  ring

theorem abs_centeredError_le_prefix (R S V : Finset ℕ) {L U : ℕ} (hLU : L ≤ U)
    (h a : ℕ) :
    |centeredError R S V L U h a| ≤
      |centeredError R S V 0 L h a| + |centeredError R S V 0 U h a| := by
  rw [centeredError_eq_prefix_sub R S V hLU]
  simpa only [sub_zero, zero_sub, abs_neg, add_comm] using
    (abs_sub_le (centeredError R S V 0 U h a) 0 (centeredError R S V 0 L h a))

open Chen39TripleSwitch (lowerShift upperShift productClass sevenClass)

theorem switch_endpoints {X : ℕ} (hX : 480 ≤ X) :
    X ≤ 2 * lowerShift X ∧ lowerShift X ≤ upperShift X ∧ upperShift X ≤ X := by
  unfold lowerShift upperShift
  omega

/-- The one-low two-high stock, divided by its two orderings, with the actual
coprime stock in the main term. -/
noncomputable def switchError (X Z Y h a : ℕ) : ℝ :=
  centeredError (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X)
    (lowerShift X) (upperShift X) h a / 2

theorem switch_residue_window {X n t : ℕ} (hX : 480 ≤ X)
    (ha : t ≡ productClass n [MOD 1050]) :
    (t + 2) / 5 ∈ Chen39CofactorPrimeSieve.cofactorWindow X ↔
      lowerShift X < t ∧ t ≤ upperShift X := by
  apply Chen39TripleSwitch.window_after_switch hX
  have hm := ha.of_dvd (show 150 ∣ 1050 by decide)
  change t % 150 = productClass n % 150 at hm
  unfold productClass sevenClass at hm
  split at hm <;> exact hm

/-- Two endpoint envelopes suffice for all reduced CRT classes actually used
by the reverse sieve, with their respective multiplicities. -/
theorem switch_rows_le_endpoint_errors {X Z Y Q k : ℕ} (hX : 480 ≤ X)
    (H : Finset ℕ) (hH : H ⊆ Icc 1 Q) (rows : ℕ → Finset ℕ)
    (hrows : ∀ h ∈ H, ∀ a ∈ rows h, a.Coprime h)
    (hcard : ∀ h ∈ H, (rows h).card ≤ h.divisors.card ^ k)
    (E₀ E₁ : ℕ → ℝ)
    (h₀ : ∀ h ∈ Icc 1 Q, ∀ a, a.Coprime h →
      |centeredError (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X)
        0 (lowerShift X) h a| ≤ E₀ h)
    (h₁ : ∀ h ∈ Icc 1 Q, ∀ a, a.Coprime h →
      |centeredError (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X)
        0 (upperShift X) h a| ≤ E₁ h) :
    (∑ h ∈ H, ∑ a ∈ rows h, |switchError X Z Y h a|) ≤
      ((∑ h ∈ Icc 1 Q, (h.divisors.card : ℝ) ^ k * E₀ h) +
        ∑ h ∈ Icc 1 Q, (h.divisors.card : ℝ) ^ k * E₁ h) / 2 := by
  have hE₀ (h : ℕ) (hh : h ∈ Icc 1 Q) : 0 ≤ E₀ h :=
    (abs_nonneg _).trans (h₀ h hh 1 (by simp))
  have hE₁ (h : ℕ) (hh : h ∈ Icc 1 Q) : 0 ≤ E₁ h :=
    (abs_nonneg _).trans (h₁ h hh 1 (by simp))
  calc
    _ ≤ ∑ h ∈ H, (h.divisors.card : ℝ) ^ k * ((E₀ h + E₁ h) / 2) := by
      apply sum_le_sum
      intro h hh
      calc
        _ ≤ ∑ _a ∈ rows h, (E₀ h + E₁ h) / 2 := by
          apply sum_le_sum
          intro a ha
          rw [switchError, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          refine div_le_div_of_nonneg_right ((abs_centeredError_le_prefix _ _ _
            (switch_endpoints hX).2.1 h a).trans ?_) (by norm_num)
          exact add_le_add (h₀ h (hH hh) a (hrows h hh a ha))
            (h₁ h (hH hh) a (hrows h hh a ha))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard h hh)
            (div_nonneg (add_nonneg (hE₀ h (hH hh)) (hE₁ h (hH hh))) (by norm_num))
    _ ≤ ∑ h ∈ Icc 1 Q, (h.divisors.card : ℝ) ^ k * ((E₀ h + E₁ h) / 2) :=
      sum_le_sum_of_subset_of_nonneg hH fun h hh _ =>
        mul_nonneg (by positivity) (div_nonneg (add_nonneg (hE₀ h hh) (hE₁ h hh)) (by norm_num))
    _ = _ := by
      simp_rw [← mul_div_assoc, mul_add]
      rw [← sum_div, sum_add_distrib]

/-- Prefix form of the prime-product input. The factors run over separate
prime intervals; their cutoffs need not coincide with the product cutoff. -/
def OrderedPrimeProductBV (k : ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N ≥ N₀, ∀ Q l₁ u₁ l₂ u₂ l₃ u₃ : ℕ,
      (Q : ℝ) ≤ Real.sqrt N / Real.log (N : ℝ) ^ B →
      ∃ E : ℕ → ℝ,
        (∀ h ∈ Icc 1 Q, ∀ a : ℕ, a.Coprime h →
          |centeredError (highPrimes l₁ u₁) (highPrimes l₂ u₂) (highPrimes l₃ u₃)
            0 N h a| ≤ E h) ∧
        (∑ h ∈ Icc 1 Q, (h.divisors.card : ℝ) ^ k * E h) ≤
          C * N / Real.log (N : ℝ) ^ A

theorem lowPrimes_eq_closed (Z Y : ℕ) :
    lowPrimes Z Y = highPrimes Z (Y - 1) := by
  ext p
  simp only [lowPrimes, highPrimes, mem_filter, mem_Ico, mem_Icc]
  constructor
  · rintro ⟨⟨hZ, hY⟩, hP⟩
    exact ⟨⟨hZ, by omega⟩, hP⟩
  · rintro ⟨⟨hZ, hY⟩, hP⟩
    have hp := hP.pos
    exact ⟨⟨hZ, by omega⟩, hP⟩

private theorem endpoint_scale {X N : ℕ} (hX : 480 ≤ X) (hMin : lowerShift X ≤ N)
    (hMax : N ≤ X) :
    0 < Real.log (N : ℝ) ∧ Real.log (N : ℝ) ≤ Real.log (X : ℝ) ∧
      Real.log (X : ℝ) ≤ 2 * Real.log (N : ℝ) ∧ Real.sqrt X / 2 ≤ Real.sqrt N := by
  have hDouble := (switch_endpoints hX).1.trans (Nat.mul_le_mul_left 2 hMin)
  have hN : 2 ≤ N := by omega
  have hNpos : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hD : (X : ℝ) ≤ 2 * N := by exact_mod_cast hDouble
  refine ⟨Real.log_pos hNpos, Real.log_le_log (by positivity) (by exact_mod_cast hMax), ?_, ?_⟩
  · have hNonneg := mul_nonneg (sub_nonneg.mpr h2) (Nat.cast_nonneg (α := ℝ) N)
    calc
      _ ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hXpos (by nlinarith only [hD, hNonneg])
      _ = _ := by simp [Real.log_pow]
  · have h := Real.sqrt_le_sqrt (show (X : ℝ) ≤ 4 * N by linarith)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at h
    linarith

/-- The wheel factor 1050 and both sharp endpoints fit inside every
square-root cutoff with a fixed logarithmic loss. -/
theorem switch_cutoff_eventually (B : ℝ) (hB : 0 < B) :
    ∀ᶠ X : ℕ in atTop, ∀ N Q : ℕ,
      lowerShift X ≤ N → N ≤ X → (Q : ℝ) ≤ 1050 * (X : ℝ) ^ (499 / 1000 : ℝ) →
      (Q : ℝ) ≤ Real.sqrt N / Real.log (N : ℝ) ^ B := by
  have hSmall := (isLittleO_log_rpow_rpow_atTop B (show 0 < (1 / 1000 : ℝ) by norm_num)).bound
    (show 0 < (1 / 2100 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (480 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hSmall] with X hX hlog
  intro N Q hMin hMax hQ
  obtain ⟨hL, hLX, _, hhalf⟩ := endpoint_scale hX hMin hMax
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hPowX : 0 ≤ (X : ℝ) ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hXpos.le _
  have hPowLog : 0 ≤ Real.log (X : ℝ) ^ B := Real.rpow_nonneg (hL.le.trans hLX) _
  have hlog' : Real.log (X : ℝ) ^ B ≤
      (1 / 2100 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hPowX, abs_of_nonneg hPowLog] using hlog
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
  calc
    (Q : ℝ) * Real.log (N : ℝ) ^ B ≤
        (1050 * (X : ℝ) ^ (499 / 1000 : ℝ)) * Real.log (X : ℝ) ^ B :=
      mul_le_mul hQ (Real.rpow_le_rpow hL.le hLX hB.le) (by positivity) (by positivity)
    _ ≤ (1050 * (X : ℝ) ^ (499 / 1000 : ℝ)) *
        ((1 / 2100 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = Real.sqrt X / 2 := by
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 499 / 1000 + 1 / 1000 by norm_num,
        Real.rpow_add hXpos]
      ring
    _ ≤ Real.sqrt N := hhalf

private theorem endpointBudget_le {X N : ℕ} (hX : 480 ≤ X) (h1 : lowerShift X ≤ N)
    (h2 : N ≤ X) {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) :
    C * N / Real.log (N : ℝ) ^ A ≤ (C * (2 : ℝ) ^ A) * X / Real.log (X : ℝ) ^ A := by
  obtain ⟨hL, hLX, hLog, _⟩ := endpoint_scale hX h1 h2
  have hD : 0 < Real.log (X : ℝ) ^ A := Real.rpow_pos_of_pos (hL.trans_le hLX) _
  have hP : Real.log (X : ℝ) ^ A ≤ (2 : ℝ) ^ A * Real.log (N : ℝ) ^ A := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hL.le]
    exact Real.rpow_le_rpow (hL.le.trans hLX) hLog hA.le
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hL _) hD).mpr
  calc
    _ ≤ (C * N) * ((2 : ℝ) ^ A * Real.log (N : ℝ) ^ A) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ (C * X) * ((2 : ℝ) ^ A * Real.log (N : ℝ) ^ A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hC)
        (by positivity)
    _ = _ := by ring

/-- Formal instantiation of the ordered-prime prefix input at the actual
39ed factor windows, two product endpoints, modulus budget, and CRT classes. -/
theorem switch_envelopes_of_orderedPrimeProductBV {k : ℕ} (hBV : OrderedPrimeProductBV k)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ Z Y Q : ℕ, (Q : ℝ) ≤ 1050 * (X : ℝ) ^ (499 / 1000 : ℝ) →
      ∃ E : ℕ → ℝ,
        (∀ h ∈ Icc 1 Q, ∀ a, a.Coprime h → |switchError X Z Y h a| ≤ E h) ∧
        (∑ h ∈ Icc 1 Q, (h.divisors.card : ℝ) ^ k * E h) ≤ C * X / Real.log (X : ℝ) ^ A := by
  obtain ⟨B, C, hB, hC, N₀, hPrefix⟩ := hBV A hA
  refine ⟨C * (2 : ℝ) ^ A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (480 : ℕ), eventually_ge_atTop (2 * N₀),
    switch_cutoff_eventually B hB] with X hX hN₀ hCut
  intro Z Y Q hQ
  obtain ⟨hDouble, hOrder, hUp⟩ := switch_endpoints hX
  have hL₀ : N₀ ≤ lowerShift X := by omega
  obtain ⟨E₀, hE₀, hSum₀⟩ := hPrefix (lowerShift X) hL₀ Q Z (Y - 1) Y X Y X
    (hCut (lowerShift X) Q le_rfl (hOrder.trans hUp) hQ)
  obtain ⟨E₁, hE₁, hSum₁⟩ := hPrefix (upperShift X) (hL₀.trans hOrder) Q Z (Y - 1) Y X Y X
    (hCut (upperShift X) Q hOrder hUp hQ)
  refine ⟨fun h => (E₀ h + E₁ h) / 2, ?_, ?_⟩
  · intro h hh a ha
    rw [switchError, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), lowPrimes_eq_closed]
    refine div_le_div_of_nonneg_right ((abs_centeredError_le_prefix _ _ _ hOrder h a).trans ?_)
      (by norm_num)
    exact add_le_add (hE₀ h hh a ha) (hE₁ h hh a ha)
  · simp_rw [← mul_div_assoc, mul_add]
    rw [← sum_div, sum_add_distrib]
    linarith only [hSum₀.trans (endpointBudget_le hX le_rfl (hOrder.trans hUp) hA hC.le),
      hSum₁.trans (endpointBudget_le hX hOrder hUp hA hC.le)]

open Chen39TripleBVCompression (SieveRow blockModulus rowModulus rowResidues rowSupported)

/-- The signed error of the concrete two-block CRT expansion. The sole
analytic hypothesis is the prime-product estimate in the prefix variable. -/
theorem switch_actual_sieve_bv_of_orderedPrimeProductBV (hBV : OrderedPrimeProductBV 3)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ Z Y Q : ℕ, (Q : ℝ) ≤ 1050 * (X : ℝ) ^ (499 / 1000 : ℝ) →
      ∀ n w : ℕ, ∀ Rows : Finset SieveRow,
      (∀ R ∈ Rows, rowSupported w R) → Rows.image rowModulus ⊆ Icc 1 Q →
      ∀ weight : SieveRow → ℝ, (∀ R ∈ Rows, |weight R| ≤ 1) →
      |∑ R ∈ Rows, weight R * ∑ a ∈ rowResidues n R, switchError X Z Y (rowModulus R) a| ≤
        C * X / Real.log (X : ℝ) ^ A := by
  obtain ⟨C, hC, hE⟩ := switch_envelopes_of_orderedPrimeProductBV hBV hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [hE] with X hX
  intro Z Y Q hQ n w Rows hRows hRange weight hWeight
  obtain ⟨E, hErr, hSum⟩ := hX Z Y Q hQ
  have hNonneg (h : ℕ) (hh : h ∈ Icc 1 Q) : 0 ≤ E h :=
    (abs_nonneg _).trans (hErr h hh 1 (by simp))
  calc
    _ ≤ ∑ h ∈ Rows.image rowModulus, (h.divisors.card : ℝ) ^ 3 * E h :=
      Chen39TripleBVCompression.weighted_remainder_divisor_bound Rows hRows weight
        (switchError X Z Y) E hWeight (fun h hh => hNonneg h (hRange hh))
        (fun h hh a _ ha => hErr h (hRange hh) a ha)
    _ ≤ ∑ h ∈ Icc 1 Q, (h.divisors.card : ℝ) ^ 3 * E h :=
      sum_le_sum_of_subset_of_nonneg hRange fun h hh _ =>
        mul_nonneg (by positivity) (hNonneg h hh)
    _ ≤ _ := hSum

theorem switch_actual_bv_at_sieve_levels (hBV : OrderedPrimeProductBV 3)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ Z Y n w D₁ D₂ : ℕ, (D₁ : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      (D₂ : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) →
      ∀ Rows : Finset SieveRow, (∀ R ∈ Rows, rowSupported w R) →
      (∀ R ∈ Rows, blockModulus R.1 ≤ D₁ ∧ blockModulus R.2 ≤ D₂) →
      ∀ weight : SieveRow → ℝ, (∀ R ∈ Rows, |weight R| ≤ 1) →
      |∑ R ∈ Rows, weight R * ∑ a ∈ rowResidues n R, switchError X Z Y (rowModulus R) a| ≤
        C * X / Real.log (X : ℝ) ^ A := by
  obtain ⟨C, hC, h⟩ := switch_actual_sieve_bv_of_orderedPrimeProductBV hBV hA
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with X hX hPos
  intro Z Y n w D₁ D₂ hD₁ hD₂ Rows hRows hShape weight hWeight
  let Q := 1050 * D₁ * D₂
  have hQ : (Q : ℝ) ≤ 1050 * (X : ℝ) ^ (499 / 1000 : ℝ) := by
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hPos
    calc
      (Q : ℝ) = 1050 * ((D₁ : ℝ) * D₂) := by push_cast [Q]; ring
      _ ≤ 1050 * ((X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (249 / 500 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hD₁ hD₂ (by positivity) (by positivity)) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_add hXpos, show (1 / 1000 + 249 / 500 : ℝ) = 499 / 1000 by norm_num]
  refine hX Z Y Q hQ n w Rows hRows ?_ weight hWeight
  intro m hm
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hm
  have hDα : 0 < blockModulus R.1 := Finset.prod_pos (fun p hp => ((hRows R hR).1 p hp).1.pos)
  have hDβ : 0 < blockModulus R.2 := Finset.prod_pos (fun p hp => ((hRows R hR).2 p hp).1.pos)
  obtain ⟨hR₁, hR₂⟩ := hShape R hR
  exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (by decide) hDα) hDβ,
    Nat.mul_le_mul (Nat.mul_le_mul_left 1050 hR₁) hR₂⟩

/-- An unweighted absolute envelope can be consumed using only the square
moment of the actual CRT multiplicities, with no general divisor-weighted BV. -/
theorem switch_bv_of_unweighted_envelope {X Z Y n w : ℕ}
    (Rows : Finset SieveRow) (hRows : ∀ R ∈ Rows, rowSupported w R)
    (weight : SieveRow → ℝ) (hWeight : ∀ R ∈ Rows, |weight R| ≤ 1)
    (E : ℕ → ℝ) (hE : ∀ h ∈ Rows.image rowModulus, 0 ≤ E h)
    (hErr : ∀ h ∈ Rows.image rowModulus, ∀ a < h, a.Coprime h → |switchError X Z Y h a| ≤ E h) :
    let H := Rows.image rowModulus
    |∑ R ∈ Rows, weight R * ∑ a ∈ rowResidues n R, switchError X Z Y (rowModulus R) a| ≤
      Real.sqrt (∑ h ∈ H, E h) *
        Real.sqrt (∑ h ∈ H, ((5 : ℝ) ^ Chen39TripleBVCompression.smallFactorCount w h) ^ 2 * E h) := by
  let H := Rows.image rowModulus
  let r (h : ℕ) : ℝ := (5 : ℝ) ^ Chen39TripleBVCompression.smallFactorCount w h
  refine (Chen39TripleBVCompression.weighted_remainder_bound Rows hRows weight
    (switchError X Z Y) E hWeight hE hErr).trans ?_
  change (∑ h ∈ H, r h * E h) ≤ _
  have hRoot (h : ℕ) (hh : h ∈ H) : Real.sqrt (E h) ^ 2 = E h := Real.sq_sqrt (hE h hh)
  have h₁ : (∑ h ∈ H, Real.sqrt (E h) ^ 2) = ∑ h ∈ H, E h := sum_congr rfl hRoot
  have h₂ : (∑ h ∈ H, (r h * Real.sqrt (E h)) ^ 2) = ∑ h ∈ H, (r h) ^ 2 * E h := by
    apply sum_congr rfl
    intro h hh
    rw [mul_pow, hRoot h hh]
  have h₃ : (∑ h ∈ H, Real.sqrt (E h) * (r h * Real.sqrt (E h))) =
      ∑ h ∈ H, r h * E h := by
    apply sum_congr rfl
    intro h hh
    calc
      _ = r h * Real.sqrt (E h) ^ 2 := by ring
      _ = _ := congrArg (r h * ·) (hRoot h hh)
  have h := Real.sum_mul_le_sqrt_mul_sqrt H (fun h => Real.sqrt (E h))
    (fun h => r h * Real.sqrt (E h))
  rw [h₁, h₂, h₃] at h
  exact h

#print axioms sum_stock_eq_pairCount
#print axioms stock_prefix_eq_hyperbola
#print axioms centeredError_eq_prefix_sub
#print axioms switch_residue_window
#print axioms switch_rows_le_endpoint_errors
#print axioms switch_cutoff_eventually
#print axioms switch_envelopes_of_orderedPrimeProductBV
#print axioms switch_actual_sieve_bv_of_orderedPrimeProductBV
#print axioms switch_actual_bv_at_sieve_levels
#print axioms switch_bv_of_unweighted_envelope

end Chen39TripleSwitchBV
