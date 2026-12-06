import Chen39TripleBVClosed
import Chen39TripleBVStockChange
import Chen39TripleBVUpper

/-! Upper sieve on the literal one-low two-high stock in the window of 39ed. -/

namespace Chen39TripleBVReverseSieve

open Finset Filter
open Chen39TripleSwitch (lowerShift upperShift)
open Chen39TripleSwitchBV (StockPoint highPrimes lowPrimes value)
open Chen39TripleBVAssembly (actual_moduli_in_range high_primes_coprime_actual_moduli switchStockWeight)
open Chen39TripleBVCompression (SieveRow blockModulus rowCondition rowModulus rowResidues rowSupported)
open Chen39TripleBVSecondMoment (pointMultiplicity pointMultiplicity_le_two)
open Chen39TripleBVStockChange
open scoped Classical Topology

/-- The reverse row expansion may use the full stock as its center. -/
theorem actual_reverse_sieve_full_remainder_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let S := ⌈(X : ℝ) ^ (1 / 6 : ℝ)⌉₊
      ∀ n w D₁ D₂ : ℕ, w < S →
      (D₁ : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      (D₂ : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) →
      ∀ Rows : Finset SieveRow, (∀ R ∈ Rows, rowSupported w R) →
      (∀ R ∈ Rows, blockModulus R.1 ≤ D₁ ∧ blockModulus R.2 ≤ D₂) →
      (∀ R ∈ Rows, ∀ p ∈ R.2, p < S) →
      ∀ weight : SieveRow → ℝ, (∀ R ∈ Rows, |weight R| ≤ 1) →
      |∑ R ∈ Rows, weight R * rowFullStockRemainder X Z Y n R| ≤
        ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) := by
  have hClosed := Chen39TripleBVClosed.actual_reverse_sieve_remainder_small (ε / 2) (half_pos hε)
  have hCenter := signed_full_center_change_small (1 / 11 : ℝ) (ε / 2) (by norm_num) (half_pos hε)
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hYgrow := (tendsto_rpow_atTop (show 0 < (1 / 3 : ℝ) by norm_num)).comp hNat
  have hQgrow := (tendsto_rpow_atTop (show 0 < (501 / 1000 : ℝ) by norm_num)).comp hNat
  filter_upwards [hClosed, hCenter, hYgrow.eventually_ge_atTop (8 : ℝ),
    hQgrow.eventually_ge_atTop (1050 : ℝ), eventually_ge_atTop (1 : ℕ)] with
    X hClosedX hCenterX hYgrowX hQgrowX hX
  let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
  let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
  let S := ⌈(X : ℝ) ^ (1 / 6 : ℝ)⌉₊
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := zero_lt_one.trans_le hX₁
  have hY₇ : 7 < Y := by
    have h := (show (8 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) from hYgrowX).trans (Nat.le_ceil _)
    have : 8 ≤ Y := by exact_mod_cast h
    omega
  have hSY : S ≤ Y := Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num))
  have hQ : (1050 : ℝ) * (X : ℝ) ^ (499 / 1000 : ℝ) ≤ X := by
    calc
      _ ≤ (X : ℝ) ^ (501 / 1000 : ℝ) * (X : ℝ) ^ (499 / 1000 : ℝ) :=
        mul_le_mul_of_nonneg_right hQgrowX (Real.rpow_nonneg hXpos.le _)
      _ = _ := by
        rw [← Real.rpow_add hXpos, show (501 / 1000 + 499 / 1000 : ℝ) = 1 by norm_num, Real.rpow_one]
  dsimp only
  intro n w D₁ D₂ hw hD₁ hD₂ Rows hRows hSize hCut weight hWeight
  have hMods := actual_moduli_in_range Rows hRows hSize hD₁ hD₂ hQ (by omega)
  have hMod (R : SieveRow) (hR : R ∈ Rows) : rowModulus R ≤ X :=
    (mem_Icc.mp (hMods (mem_image_of_mem rowModulus hR))).2
  have hHigh := high_primes_coprime_actual_moduli (X := X) Rows hRows
    (fun R hR p hp => (hCut R hR p hp).trans_le hSY) (hw.trans_le hSY) hY₇
  have hCorr := hCenterX Z Y n w (Nat.le_ceil _) Rows hRows hMod hHigh weight hWeight
  have hBase := hClosedX n w D₁ D₂ hw hD₁ hD₂ Rows hRows hSize hCut weight hWeight
  calc
    _ ≤ _ := signed_full_row_remainder_le X Z Y n Rows weight
    _ ≤ _ := add_le_add hBase hCorr
    _ = _ := by ring

/-- The upper majorant consumes the actual row estimate at the physical sieve
levels, with the full one-low two-high inventory in the principal term. -/
theorem actual_reverse_stock_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      let Z := ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊
      let Y := ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊
      let S := ⌈(X : ℝ) ^ (1 / 6 : ℝ)⌉₊
      ∀ n w D₁ D₂ : ℕ, w < S →
      (D₁ : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) →
      (D₂ : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ) →
      ∀ Rows : Finset SieveRow, (∀ R ∈ Rows, rowSupported w R) →
      (∀ R ∈ Rows, blockModulus R.1 ≤ D₁ ∧ blockModulus R.2 ≤ D₂) →
      (∀ R ∈ Rows, ∀ p ∈ R.2, p < S) →
      ∀ weight : SieveRow → ℝ, (∀ R ∈ Rows, |weight R| ≤ 1) →
      ∀ (keep : ℕ → Prop) [DecidablePred keep],
      (∀ t ∈ Ioc (lowerShift X) (upperShift X),
        (if keep t then (1 : ℝ) else 0) ≤
          ∑ R ∈ Rows, if rowCondition n R t then weight R else 0) →
      (∑ t ∈ Ioc (lowerShift X) (upperShift X) with keep t, switchStockWeight X Z Y t) ≤
        (∑ R ∈ Rows, weight R * ((rowResidues n R).card *
          (fullStock X Z Y / (rowModulus R).totient))) +
        ε * (X : ℝ) / Real.log (X : ℝ) ^ (6 : ℝ) := by
  filter_upwards [actual_reverse_sieve_full_remainder_small ε hε] with X hX
  dsimp only
  intro n w D₁ D₂ hw hD₁ hD₂ Rows hRows hSize hCut weight hWeight keep _ hMajorant
  have hErr := hX n w D₁ D₂ hw hD₁ hD₂ Rows hRows hSize hCut weight hWeight
  exact Chen39TripleBVUpper.stock_upper_of_signed_remainder (n := n) Rows weight
    (fun R => (rowResidues n R).card *
      (fullStock X ⌈(X : ℝ) ^ (1 / 11 : ℝ)⌉₊ ⌈(X : ℝ) ^ (1 / 3 : ℝ)⌉₊ /
        (rowModulus R).totient)) keep hMajorant hErr

/-- Both orders of the distinct high primes occur at the original product value. -/
theorem switchStockWeight_eq_one_of_distinct_high {X Z Y t r s v : ℕ}
    (hr : r ∈ lowPrimes Z Y) (hs : s ∈ highPrimes Y X) (hv : v ∈ highPrimes Y X)
    (hne : s ≠ v) (ht : r * s * v = t) : switchStockWeight X Z Y t = 1 := by
  let a : StockPoint := ((r, s), v)
  let b : StockPoint := ((r, v), s)
  let triples := ((lowPrimes Z Y ×ˢ highPrimes Y X) ×ˢ highPrimes Y X).filter (fun x => value x = t)
  have ha : a ∈ triples := mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hr, hs⟩, hv⟩, ht⟩
  have hb : b ∈ triples := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨hr, hv⟩, hs⟩, ?_⟩
    change r * v * s = t
    rwa [mul_right_comm]
  have hsub : ({a, b} : Finset StockPoint) ⊆ triples := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  have hne' : a ≠ b := fun h => hne ((congrArg Prod.snd h).symm)
  have htwo := card_le_card hsub
  rw [card_pair hne'] at htwo
  have hExact : pointMultiplicity Z Y X t = 2 :=
    le_antisymm (pointMultiplicity_le_two Z Y X t) htwo
  rw [switchStockWeight_eq_multiplicity, hExact]
  norm_num

/-- The distinct-factor debit from the forward sieve injects into the stock
with its original product and therefore with all product masks intact. -/
theorem distinct_reverse_debit_le_stock {X Z Y : ℕ} (debit : Finset ℕ)
    (keep : ℕ → Prop) [DecidablePred keep]
    (hSub : debit ⊆ (Ioc (lowerShift X) (upperShift X)).filter keep)
    (hTriple : ∀ t ∈ debit, ∃ r ∈ lowPrimes Z Y, ∃ s ∈ highPrimes Y X,
      ∃ v ∈ highPrimes Y X, s ≠ v ∧ r * s * v = t) :
    (debit.card : ℝ) ≤
      ∑ t ∈ Ioc (lowerShift X) (upperShift X) with keep t, switchStockWeight X Z Y t := by
  calc
    _ = ∑ t ∈ debit, switchStockWeight X Z Y t := by
      symm
      calc
        _ = ∑ _t ∈ debit, (1 : ℝ) := sum_congr rfl (fun t ht => by
          obtain ⟨r, hr, s, hs, v, hv, hne, hprod⟩ := hTriple t ht
          exact switchStockWeight_eq_one_of_distinct_high hr hs hv hne hprod)
        _ = _ := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun t _ _ => by
      rw [switchStockWeight_eq_multiplicity]
      positivity)

#print axioms actual_reverse_sieve_full_remainder_small
#print axioms actual_reverse_stock_upper
#print axioms distinct_reverse_debit_le_stock

end Chen39TripleBVReverseSieve
