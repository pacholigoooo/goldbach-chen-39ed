import Chen39TripleSwitchBV
import Chen39TripleBVPrimitive
import Chen39PrimeProductBVLibrary

/-! Application of the character estimates to the literal fixed-five stock. -/

namespace Chen39TripleBVApplication

open Finset Chen39TripleSwitchBV Chen39TripleBVPrimitive OAI.LargePrimeGaps
open scoped Classical

private theorem pairCount_zero_below {Z Y N m : ℕ} (hm : m < Y) :
    pairCount (lowPrimes Z Y) (highPrimes Y N) m = 0 := by
  apply pairCount_eq_zero_of_not_mem
  rintro h
  obtain ⟨⟨r, s⟩, hrs, hp⟩ := mem_image.mp h
  obtain ⟨hr, hs⟩ := mem_product.mp hrs
  have hr0 := (mem_filter.mp hr).2.pos
  have hsY := (mem_Icc.mp (mem_filter.mp hs).1).1
  change r * s = m at hp
  exact (not_le_of_gt hm) (hp ▸ hsY.trans (Nat.le_mul_of_pos_left s hr0))

private theorem pairCount_zero (Z Y N : ℕ) :
    pairCount (lowPrimes Z Y) (highPrimes Y N) 0 = 0 := by
  apply pairCount_eq_zero_of_not_mem
  rintro h
  obtain ⟨⟨r, s⟩, hrs, hp⟩ := mem_image.mp h
  obtain ⟨hr, hs⟩ := mem_product.mp hrs
  exact (Nat.mul_pos (mem_filter.mp hr).2.pos (mem_filter.mp hs).2.pos).ne' hp

noncomputable def pairedStock (Z Y N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => pairCount (lowPrimes Z Y) (highPrimes Y N) m, by simp [pairCount_zero]⟩

noncomputable def highPrimeStock (Y N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun v => if v ∈ highPrimes Y N then 1 else 0, by simp [highPrimes, Nat.not_prime_zero]⟩

theorem pairedStock_bound (Z Y N m : ℕ) : |pairedStock Z Y N m| ≤ 1 := by
  change |(pairCount (lowPrimes Z Y) (highPrimes Y N) m : ℝ)| ≤ 1
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast switch_pairCount_le_one Z Y N m

theorem highPrimeStock_bound (Y N v : ℕ) : |highPrimeStock Y N v| ≤ 1 := by
  change |if v ∈ highPrimes Y N then (1 : ℝ) else 0| ≤ 1
  split <;> norm_num

theorem switch_stock_prefix_character_sum {q : ℕ} (Z Y N U : ℕ)
    (χ : DirichletCharacter ℂ q) :
    (∑ x ∈ (lowPrimes Z Y ×ˢ highPrimes Y N) ×ˢ highPrimes Y N,
      if value x ≤ U then χ (value x : ZMod q) else 0) =
      arithmeticCharacterSum U (pairedStock Z Y N * highPrimeStock Y N) χ := by
  rw [stock_prefix_eq_hyperbola _ _ _ U 0
      (fun _ hr _ hs => Nat.mul_pos (mem_filter.mp hr).2.pos (mem_filter.mp hs).2.pos)
      (fun _ hv => (mem_filter.mp hv).2.pos) (fun t => χ (t : ZMod q)),
      arithmeticCharacterSum_convolution]
  have hI (j : ℕ) : Ioc 0 j = Icc 1 j := by
    ext p
    simp only [mem_Ioc, mem_Icc]
    omega
  simp_rw [hI]
  apply sum_congr rfl
  intro m _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  change (pairCount (lowPrimes Z Y) (highPrimes Y N) m : ℂ) *
      (if v ∈ highPrimes Y N then 1 else 0) * χ ((m * v : ℕ) : ZMod q) =
    (((pairCount (lowPrimes Z Y) (highPrimes Y N) m : ℝ) : ℂ) * χ (m : ZMod q)) *
      (((if v ∈ highPrimes Y N then 1 else 0 : ℝ) : ℂ) * χ (v : ZMod q))
  by_cases h : v ∈ highPrimes Y N <;> simp [h, Nat.cast_mul, map_mul, mul_comm, mul_left_comm]

/-- The all-moduli high-conductor budget specialized to the two coefficients
of the literal reverse stock. The product endpoint U can be either endpoint. -/
theorem switch_high_conductor_dyadic_bound (r n Z Y N U T k : ℕ)
    (hk : U + 1 ≤ 2 ^ k) (hTY : T < Y) :
    let P := 2 ^ r
    let Q := 2 ^ (r + n)
    (∑ q ∈ Icc 1 Q, highStockAbs P U (pairedStock Z Y N * highPrimeStock Y N) q /
      (q.totient : ℝ)) ≤
      (harmonic Q : ℝ) ^ 2 * ((n : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) *
        (4 * (U : ℝ) / (P : ℝ) + 16 * Real.sqrt (conductorHarmonicBound Q) *
          (U : ℝ) / Real.sqrt ((T + 1 : ℕ) : ℝ) +
          4 * (Q : ℝ) * conductorHarmonicBound Q * Real.sqrt U))) := by
  refine high_conductor_dyadic_bound r n U T k hk _ _ ?_ ?_
    (pairedStock_bound Z Y N) (highPrimeStock_bound Y N)
  · intro m hm
    change (pairCount (lowPrimes Z Y) (highPrimes Y N) m : ℝ) = 0
    exact_mod_cast pairCount_zero_below (hm.trans_lt hTY)
  · intro v hv
    change (if v ∈ highPrimes Y N then (1 : ℝ) else 0) = 0
    exact ite_eq_right (fun hin => hTY.not_ge ((mem_Icc.mp (mem_filter.mp hin).1).1.trans hv))

/-- The third factor retains its own cutoff when taking the difference of
the two sharp product prefixes. -/
theorem high_prime_window_profile {q Y N L U : ℕ} (hLU : L ≤ U) (hUN : U ≤ N)
    (f : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum U (f * highPrimeStock Y N) χ -
      arithmeticCharacterSum L (f * highPrimeStock Y N) χ =
    ∑ m ∈ Icc 1 U, ((f m : ℂ) * χ (m : ZMod q)) *
      ∑ v ∈ Ioc (max (Y - 1) (L / m)) (U / m), if v.Prime then χ (v : ZMod q) else 0 := by
  let g (v : ℕ) := (highPrimeStock Y N v : ℂ) * χ (v : ZMod q)
  let c (m : ℕ) := (f m : ℂ) * χ (m : ZMod q)
  rw [arithmeticCharacterSum_convolution, arithmeticCharacterSum_convolution]
  change (∑ m ∈ Icc 1 U, c m * ∑ v ∈ Icc 1 (U / m), g v) -
    (∑ m ∈ Icc 1 L, c m * ∑ v ∈ Icc 1 (L / m), g v) = _
  have hExtend : (∑ m ∈ Icc 1 L, c m * ∑ v ∈ Icc 1 (L / m), g v) =
      ∑ m ∈ Icc 1 U, c m * ∑ v ∈ Icc 1 (L / m), g v := by
    apply sum_subset (Icc_subset_Icc le_rfl hLU)
    intro m hm hNot
    have hmL : L < m := by
      have := (mem_Icc.mp hm).1
      by_contra! hp
      exact hNot (mem_Icc.mpr ⟨this, hp⟩)
    simp [Nat.div_eq_of_lt hmL]
  rw [hExtend, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  rw [← mul_sub]
  congr 1
  have hI (j : ℕ) : Icc 1 j = Ioc 0 j := by
    ext v
    simp only [mem_Icc, mem_Ioc]
    omega
  simp_rw [hI]
  rw [← sum_Ioc_consecutive g (Nat.zero_le (L / m)) (Nat.div_le_div_right hLU),
    add_sub_cancel_left]
  have hF : (Ioc (L / m) (U / m)).filter (fun v => Y ≤ v ∧ v.Prime) =
      (Ioc (max (Y - 1) (L / m)) (U / m)).filter Nat.Prime := by
    ext v
    simp only [mem_filter, mem_Ioc, max_lt_iff]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hy, hp⟩
      have hv := hp.pos
      exact ⟨⟨⟨by omega, hlo⟩, hhi⟩, hp⟩
    · rintro ⟨⟨⟨hy, hlo⟩, hhi⟩, hp⟩
      exact ⟨⟨hlo, hhi⟩, by omega, hp⟩
  calc
    _ = ∑ v ∈ (Ioc (L / m) (U / m)).filter (fun v => Y ≤ v ∧ v.Prime), χ (v : ZMod q) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro v hv
      have hvN := (mem_Ioc.mp hv).2.trans ((Nat.div_le_self _ _).trans hUN)
      simp only [g, highPrimeStock, ArithmeticFunction.coe_mk, highPrimes, mem_filter, mem_Icc, hvN,
        and_true]
      by_cases hs : Y ≤ v ∧ v.Prime <;> simp [hs]
    _ = _ := by rw [hF, sum_filter]

/-- The exact prime-window Siegel–Walfisz estimate applied to each live
factor profile. The first coefficient may already have a coprime mask. -/
theorem high_prime_product_low_conductor (A H : ℝ) (hA : 0 < A) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, 1 < X₀ ∧
      ∀ Y N L U q : ℕ, L ≤ U → U ≤ N → 1 < q →
      ∀ f : ArithmeticFunction ℝ, (∀ m, |f m| ≤ 1) →
      (∀ m ∈ Icc 1 U, let a := max (Y - 1) (L / m)
        a < U / m → X₀ ≤ (a : ℝ) ∧ (q : ℝ) ≤ Real.log (a : ℝ) ^ H) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ‖arithmeticCharacterSum U (f * highPrimeStock Y N) χ -
        arithmeticCharacterSum L (f * highPrimeStock Y N) χ‖ ≤
        ∑ m ∈ Icc 1 U, let a := max (Y - 1) (L / m)
          let b := U / m
          if a < b then
            (2 * (C * (b : ℝ) * Real.log (a : ℝ) ^ (-A)) +
              2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ)) / Real.log (a + 1 : ℕ)
          else 0 := by
  obtain ⟨C, hC, X₀, hX₀, hSW⟩ := Chen39PrimeProductBVLibrary.prime_window_siegelWalfisz A H hA hH
  refine ⟨C, hC, X₀, hX₀, ?_⟩
  intro Y N L U q hLU hUN hq f hf hRows χ hPrim
  rw [high_prime_window_profile hLU hUN f χ]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  let a := max (Y - 1) (L / m)
  let b := U / m
  let S := ∑ v ∈ Ioc a b, if v.Prime then χ (v : ZMod q) else 0
  have hCoeff : ‖(f m : ℂ) * χ (m : ZMod q)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)).trans (hf m)
  change ‖((f m : ℂ) * χ (m : ZMod q)) * S‖ ≤ _
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hCoeff).trans
  change ‖S‖ ≤ if a < b then
    (2 * (C * (b : ℝ) * Real.log (a : ℝ) ^ (-A)) +
      2 * Real.sqrt (b : ℝ) * Real.log (b : ℝ)) / Real.log (a + 1 : ℕ) else 0
  by_cases hLive : a < b
  · have hh := hRows m hm hLive
    rw [ite_eq_left hLive]
    exact hSW a b q hh.1 hLive.le hq hh.2 χ hPrim
  · rw [ite_eq_right hLive]
    simp [S, Ioc_eq_empty hLive]

noncomputable def windowCharacterSum {q : ℕ} (R S V : Finset ℕ) (L U : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ x ∈ (R ×ˢ S) ×ˢ V, if L < value x ∧ value x ≤ U then χ (value x : ZMod q) else 0

theorem switch_window_character_eq_prefix_sub {q : ℕ} (Z Y N L U : ℕ) (hLU : L ≤ U)
    (χ : DirichletCharacter ℂ q) :
    windowCharacterSum (lowPrimes Z Y) (highPrimes Y N) (highPrimes Y N) L U χ =
      arithmeticCharacterSum U (pairedStock Z Y N * highPrimeStock Y N) χ -
        arithmeticCharacterSum L (pairedStock Z Y N * highPrimeStock Y N) χ := by
  rw [← switch_stock_prefix_character_sum Z Y N U, ← switch_stock_prefix_character_sum Z Y N L,
    ← sum_sub_distrib]
  unfold windowCharacterSum
  apply sum_congr rfl
  intro x _
  by_cases hl : value x ≤ L
  · simp [hl, hl.trans hLU, not_lt.mpr hl]
  · by_cases hu : value x ≤ U <;> simp [hl, hu, Nat.lt_of_not_ge hl]

private theorem highPrimeStock_coprimeCut (Y N k : ℕ)
    (h : ∀ v ∈ highPrimes Y N, v.Coprime k) :
    coprimeCut k (highPrimeStock Y N) = highPrimeStock Y N := by
  ext v
  change (if v.Coprime k then (if v ∈ highPrimes Y N then (1 : ℝ) else 0) else 0) =
    if v ∈ highPrimes Y N then (1 : ℝ) else 0
  by_cases hv : v ∈ highPrimes Y N
  · rw [ite_eq_left (h v hv)]
  · simp only [ite_eq_right hv, ite_self]

/-- In a sieve modulus whose prime factors are below the high-factor cutoff,
the imprimitive correction acts only on the first convolution coefficient. -/
theorem switch_character_eq_primitive_profile {q : ℕ} [NeZero q] (Z Y N L U : ℕ)
    (hLU : L ≤ U) (χ : DirichletCharacter ℂ q)
    (h : ∀ v ∈ highPrimes Y N, v.Coprime q) :
    let f := coprimeCut (q / χ.conductor) (pairedStock Z Y N)
    windowCharacterSum (lowPrimes Z Y) (highPrimes Y N) (highPrimes Y N) L U χ =
      arithmeticCharacterSum U (f * highPrimeStock Y N) χ.primitiveCharacter -
        arithmeticCharacterSum L (f * highPrimeStock Y N) χ.primitiveCharacter := by
  have hk : q / χ.conductor ∣ q := ⟨χ.conductor, (Nat.div_mul_cancel χ.conductor_dvd_level).symm⟩
  have hc := highPrimeStock_coprimeCut Y N (q / χ.conductor)
    (fun v hv => (h v hv).of_dvd_right hk)
  rw [switch_window_character_eq_prefix_sub Z Y N L U hLU,
    convolution_characterSum_primitive U, convolution_characterSum_primitive L, hc]

/-- Character expansion centered at the actual coprime stock of the window.
The principal term is removed exactly, in particular for the modulus 1050. -/
theorem centeredError_character_bound {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (R S V : Finset ℕ) (L U : ℕ) :
    |centeredError R S V L U q a| ≤
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖windowCharacterSum R S V L U χ‖) / (q.totient : ℝ) := by
  let box := (R ×ˢ S) ×ˢ V
  let w (x : StockPoint) (χ : DirichletCharacter ℂ q) : ℂ :=
    if L < value x ∧ value x ≤ U then χ (value x : ZMod q) else 0
  let term (χ : DirichletCharacter ℂ q) :=
    χ ((a : ZMod q)⁻¹) * windowCharacterSum R S V L U χ
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have huinv : IsUnit ((a : ZMod q)⁻¹) := by
    obtain ⟨u, hu⟩ := hu
    rw [← hu, ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hAll : (∑ χ : DirichletCharacter ℂ q, term χ) =
      (q.totient : ℂ) * (windowMass R S V L U (fun t => t ≡ a [MOD q]) : ℂ) := by
    change (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * ∑ x ∈ box, w x χ) = _
    simp_rw [mul_sum]
    rw [sum_comm]
    unfold windowMass
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    have hEq : ((a : ZMod q) = (value x : ZMod q)) ↔ value x ≡ a [MOD q] := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact eq_comm
    by_cases hWin : L < value x ∧ value x ≤ U
    · simp [w, hWin, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, hEq]
      by_cases hMod : value x ≡ a [MOD q]
      · rw [ite_eq_left hMod, ite_eq_left hMod]
        norm_num
      · rw [ite_eq_right hMod, ite_eq_right hMod]
        norm_num
    · simp [w, hWin, show ¬ (L < value x ∧ value x ≤ U ∧ value x ≡ a [MOD q]) by tauto]
  have hOne : term 1 = (windowMass R S V L U (fun t => t.Coprime q) : ℂ) := by
    change (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) * (∑ x ∈ box, w x 1) = _
    rw [MulChar.one_apply huinv, one_mul]
    unfold windowMass
    push_cast
    apply sum_congr rfl
    intro x _
    by_cases hWin : L < value x ∧ value x ≤ U
    · by_cases hCop : (value x).Coprime q
      · simp [w, hWin, MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hCop)]
        rw [ite_eq_left hCop]
        norm_num
      · have hn := fun h => hCop ((ZMod.isUnit_iff_coprime (value x) q).mp h)
        simp [w, hWin, hCop, MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hn]
    · simp [w, hWin, show ¬ (L < value x ∧ value x ≤ U ∧ (value x).Coprime q) by tauto]
  have hExpansion : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, term χ) =
      (q.totient : ℂ) * (centeredError R S V L U q a : ℂ) := by
    have hSplit := sum_erase_add (univ : Finset (DirichletCharacter ℂ q)) term
      (mem_univ (1 : DirichletCharacter ℂ q))
    rw [eq_sub_of_add_eq hSplit, hAll, hOne, centeredError]
    push_cast
    field_simp [show (q.totient : ℂ) ≠ 0 by exact_mod_cast hφ.ne']
  apply (le_div_iff₀ hφ).mpr
  calc
    _ = ‖(q.totient : ℂ) * (centeredError R S V L U q a : ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    _ = ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, term χ‖ :=
      congrArg norm hExpansion.symm
    _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖term χ‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro χ _
      rw [show term χ = χ ((a : ZMod q)⁻¹) * _ from rfl, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

noncomputable def lowCharacters (P q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  ((univ : Finset (DirichletCharacter ℂ q)).erase 1).filter (fun χ => χ.conductor ≤ P)

noncomputable def lowWindowAbs (P Z Y X L U q : ℕ) : ℝ :=
  ∑ χ ∈ lowCharacters P q,
    ‖windowCharacterSum (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X) L U χ‖

/-- The literal CRT-class discrepancy is paid by the full two conductor
bands. The high sum is evaluated separately at both product endpoints. -/
theorem switch_error_le_conductor_bands {X Z Y q a : ℕ} [NeZero q]
    (hX : 480 ≤ X) (ha : a.Coprime q) (P : ℕ) :
    let L := Chen39TripleSwitch.lowerShift X
    let U := Chen39TripleSwitch.upperShift X
    let f := pairedStock Z Y X * highPrimeStock Y X
    |switchError X Z Y q a| ≤
      (highStockAbs P U f q + highStockAbs P L f q + lowWindowAbs P Z Y X L U q) /
        (2 * (q.totient : ℝ)) := by
  let L := Chen39TripleSwitch.lowerShift X
  let U := Chen39TripleSwitch.upperShift X
  let f := pairedStock Z Y X * highPrimeStock Y X
  let S := (univ : Finset (DirichletCharacter ℂ q)).erase 1
  let W := windowCharacterSum (q := q) (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X) L U
  have hLU : L ≤ U := (switch_endpoints hX).2.1
  have hSplit : (∑ χ ∈ S, ‖W χ‖) =
      (∑ χ ∈ S.filter (fun ψ => P < ψ.conductor), ‖W χ‖) +
        lowWindowAbs P Z Y X L U q := by
    have hLow : S.filter (fun ψ => ¬ P < ψ.conductor) = lowCharacters P q := by
      ext χ
      simp [S, lowCharacters]
    have h := (sum_filter_add_sum_filter_not S (fun ψ : DirichletCharacter ℂ q => P < ψ.conductor)
      (fun χ => ‖W χ‖)).symm
    rw [hLow] at h
    exact h
  have hHi : (∑ χ ∈ S.filter (fun ψ => P < ψ.conductor), ‖W χ‖) ≤
      highStockAbs P U f q + highStockAbs P L f q := by
    calc
      _ ≤ ∑ χ ∈ S.filter (fun ψ => P < ψ.conductor),
          (‖arithmeticCharacterSum U f χ‖ + ‖arithmeticCharacterSum L f χ‖) := by
        apply sum_le_sum
        intro χ _
        change ‖windowCharacterSum _ _ _ L U χ‖ ≤ _
        rw [switch_window_character_eq_prefix_sub Z Y X L U hLU]
        exact norm_sub_le _ _
      _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => P < ψ.conductor),
          (‖arithmeticCharacterSum U f χ‖ + ‖arithmeticCharacterSum L f χ‖) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset _ _))
          (fun _ _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by rw [sum_add_distrib]; rfl
  have hE := centeredError_character_bound ha (lowPrimes Z Y) (highPrimes Y X)
    (highPrimes Y X) L U
  change |centeredError (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X) L U q a| ≤
    (∑ χ ∈ S, ‖W χ‖) / (q.totient : ℝ) at hE
  change |switchError X Z Y q a| ≤ _
  rw [switchError, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hSplit] at hE
  refine (div_le_div_of_nonneg_right (hE.trans (div_le_div_of_nonneg_right
    (add_le_add hHi le_rfl) (by positivity))) (by norm_num)).trans_eq ?_
  rw [div_div, mul_comm (q.totient : ℝ)]

private theorem low_character_card_le (q P : ℕ) [NeZero q] :
    (lowCharacters P q).card ≤ ∑ d ∈ q.divisors.filter (· ≤ P), d.totient := by
  let S := lowCharacters P q
  let D := (q.divisors.filter (· ≤ P)).sigma
    fun d => (univ : Finset (DirichletCharacter ℂ d))
  let i (χ : DirichletCharacter ℂ q) : Sigma (DirichletCharacter ℂ) :=
    ⟨χ.conductor, χ.primitiveCharacter⟩
  let lift (a : Sigma (DirichletCharacter ℂ)) : DirichletCharacter ℂ q :=
    if ha : a.1 ∣ q then DirichletCharacter.changeLevel ha a.2 else 1
  have hLift (χ : DirichletCharacter ℂ q) : lift (i χ) = χ := by
    dsimp [lift, i]
    rw [dite_eq_left χ.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
  have hinj : Function.Injective i := fun χ ψ he => by simpa only [hLift] using congrArg lift he
  have hSub : S.image i ⊆ D := by
    intro a ha
    obtain ⟨χ, hχ, rfl⟩ := mem_image.mp ha
    have hsmall : χ ≠ 1 ∧ χ.conductor ≤ P := by
      simpa only [S, lowCharacters, mem_filter, mem_erase, mem_univ, and_true] using hχ
    exact mem_sigma.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩, hsmall.2⟩,
      mem_univ _⟩
  calc
    S.card = (S.image i).card := (card_image_of_injective S hinj).symm
    _ ≤ D.card := card_le_card hSub
    _ = _ := by
      simp only [D, card_sigma, card_univ]
      apply sum_congr rfl
      intro d hd
      have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 (Nat.pos_of_ne_zero (NeZero.ne q))).ne'⟩
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d

/-- A uniform low-character estimate costs only P times the harmonic
totient factor after induction to the actual sieve moduli. -/
theorem low_window_all_moduli_le {P Z Y X L U Q : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (mods : Finset ℕ) (hMods : mods ⊆ Icc 1 Q)
    (hχ : ∀ q ∈ mods, ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → χ.conductor ≤ P →
      ‖windowCharacterSum (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X) L U χ‖ ≤ M) :
    (∑ q ∈ mods, lowWindowAbs P Z Y X L U q / (q.totient : ℝ)) ≤
      M * (P : ℝ) * (harmonic Q : ℝ) ^ 2 := by
  let F (d : ℕ) : ℝ := if d ≤ P then (d.totient : ℝ) else 0
  have hF (d : ℕ) : 0 ≤ F d := by
    dsimp [F]
    split <;> positivity
  have hWeight : (∑ d ∈ Icc 1 Q, F d / (d.totient : ℝ)) ≤ (P : ℝ) := by
    simp only [F, ite_div, zero_div]
    rw [← sum_filter]
    calc
      _ ≤ ∑ d ∈ Icc 1 P, (d.totient : ℝ) / (d.totient : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (fun d hd =>
          mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩)
          (fun _ _ _ => by positivity)
      _ = _ := by
        calc
          _ = ∑ _d ∈ Icc 1 P, (1 : ℝ) := by
            apply sum_congr rfl
            intro d hd
            have hPos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1
            exact div_self hPos.ne'
          _ = _ := by simp
  calc
    _ ≤ ∑ q ∈ mods, M * (∑ d ∈ q.divisors, F d) / (q.totient : ℝ) := by
      apply sum_le_sum
      intro q hq
      let : NeZero q := ⟨by have := (mem_Icc.mp (hMods hq)).1; omega⟩
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold lowWindowAbs
      calc
        _ ≤ ∑ _χ ∈ lowCharacters P q, M := by
          apply sum_le_sum
          intro χ hχMem
          simp only [lowCharacters, mem_filter, mem_erase, mem_univ, and_true] at hχMem
          exact hχ q hq χ hχMem.1 hχMem.2
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, mul_comm M]
          simp only [F, ← sum_filter, ← Nat.cast_sum]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast low_character_card_le q P) hM
    _ ≤ ∑ q ∈ Icc 1 Q, M * (∑ d ∈ q.divisors, F d) / (q.totient : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hMods
        (fun q _ _ => div_nonneg (mul_nonneg hM (sum_nonneg fun d _ => hF d)) (by positivity))
    _ = M * (∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, F d) / (q.totient : ℝ)) := by
      simp_rw [mul_div_assoc]
      rw [← mul_sum]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((reciprocal_totient_divisor_sum_le F hF Q).trans
        (mul_le_mul_of_nonneg_right hWeight (by positivity))) hM

#print axioms switch_stock_prefix_character_sum
#print axioms switch_high_conductor_dyadic_bound
#print axioms high_prime_window_profile
#print axioms high_prime_product_low_conductor
#print axioms switch_window_character_eq_prefix_sub
#print axioms switch_character_eq_primitive_profile
#print axioms centeredError_character_bound
#print axioms switch_error_le_conductor_bands
#print axioms low_window_all_moduli_le

end Chen39TripleBVApplication
