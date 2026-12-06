import Chen39SwitchedPrimeTriangle
import Chen39TripleBVReverseSieve

namespace Chen39SwitchedPrimePhysical

open Filter Finset Chen39SwitchedPrimeInterval Chen39SwitchedPrimeTriangle
open Chen39TripleSwitch (lowerShift upperShift)
open Chen39TripleSwitchBV (StockPoint value lowPrimes highPrimes windowMass)
open Chen39TripleBVAssembly (switch_stock_filter_eq_mass)
open Chen39TripleBVStockChange (fullStock)
open scoped Classical Topology
noncomputable section

private def tuples (X Z Y : ℕ) : Finset StockPoint :=
  ((lowPrimes Z Y ×ˢ highPrimes Y X) ×ˢ highPrimes Y X).filter
    (fun t => lowerShift X < value t ∧ value t ≤ upperShift X)

/-- The factor two is already present in the actual reverse-sieve inventory,
including for a repeated high prime. -/
theorem actual_inventory (X Z Y : ℕ) :
    fullStock X Z Y = ((tuples X Z Y).card:ℝ)/2 := by
  have h := switch_stock_filter_eq_mass X Z Y (fun _ => True)
  have hf : (Ioc (lowerShift X) (upperShift X)).filter (fun _ => True) =
      Ioc (lowerShift X) (upperShift X) := by ext t; simp
  rw [hf] at h
  change fullStock X Z Y = _ at h
  rw [h]
  unfold windowMass tuples
  congr 1
  simp only [and_true,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

private def asLabel (u : StockPoint) : Chen39SwitchedPrimeCover.Triple := ⟨u.1,u.2⟩

theorem actual_inventory_le_triangle {X : ℕ} (hx : 1 ≤ X) (a : ℝ) :
    fullStock X ⌈(X:ℝ)^a⌉₊ ⌈(X:ℝ)^(1/3:ℝ)⌉₊ ≤ ((window X a).card:ℝ)/2 := by
  rw [actual_inventory]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn asLabel
  · rintro ⟨⟨p,r⟩,s⟩ hz
    obtain ⟨hh,hlo,hhi⟩ := mem_filter.mp hz
    obtain ⟨hpp,hss⟩ := mem_product.mp hh
    obtain ⟨hpr,hrr⟩ := mem_product.mp hpp
    obtain ⟨hpi,hp⟩ := mem_filter.mp hpr
    obtain ⟨hri,hr⟩ := mem_filter.mp hrr
    obtain ⟨hsi,hs⟩ := mem_filter.mp hss
    obtain ⟨hpL,hpY⟩ := mem_Ico.mp hpi
    obtain ⟨hrY,hrX⟩ := mem_Icc.mp hri
    obtain ⟨hsY,hsX⟩ := mem_Icc.mp hsi
    have hpB : (p:ℝ)<(X:ℝ)^(1/3:ℝ) := Nat.lt_ceil.mp hpY
    have hx' : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx
    have hpX : p ≤ X := by
      apply (Nat.cast_le (α:=ℝ)).mp
      calc (p:ℝ) ≤ (X:ℝ)^(1/3:ℝ) := hpB.le
        _ ≤ (X:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)
        _ = (X:ℝ) := Real.rpow_one _
    apply mem_filter.mpr
    refine ⟨mem_sigma.mpr ⟨mem_product.mpr ⟨Nat.mem_primesLE.mpr ⟨hpX,hp⟩,
      Nat.mem_primesLE.mpr ⟨hrX,hr⟩⟩,Nat.mem_primesLE.mpr ⟨hsX,hs⟩⟩,hlo,hhi,
      ?_,hpB.le,?_,?_⟩
    · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hpL)
    · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hrY)
    · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hsY)
  · intro t _ u _ h
    exact Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Chen39SwitchedPrimeCover.Triple => z.2) h)

theorem actual_inventory_upper {A B : ℕ} {a ε : ℝ} (hA : 0 < A) (hB : 3 ≤ B)
    (hcut : (A:ℝ)<(3*B:ℕ)*a) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, fullStock X ⌈(X:ℝ)^a⌉₊ ⌈(X:ℝ)^(1/3:ℝ)⌉₊ ≤
      ((∑ ij ∈ cells A B,(bin (3*B) ij).coefficient)/2+ε)*(X:ℝ)/Real.log X := by
  filter_upwards [window_upper hA hB hcut (show 0<2*ε by linarith),eventually_ge_atTop (1:ℕ)] with X h hx
  calc _ ≤ _ := actual_inventory_le_triangle hx a
    _ ≤ _ := div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)
    _ = _ := by ring

def primeQInventory (X Z Y : ℕ) : ℝ :=
  ∑ t ∈ Ioc (5*X/6+6) (7*X/8+6),Chen39TripleBVAssembly.switchStockWeight X Z Y t

theorem prime_q_inventory_le (X Z Y : ℕ) :
    primeQInventory X Z Y ≤ fullStock X Z Y+12 := by
  let L := lowerShift X
  let U := upperShift X
  let V := Chen39TripleBVAssembly.switchStockWeight X Z Y
  have hV (t : ℕ) : 0 ≤ V t ∧ V t ≤ 1 := by
    dsimp [V]
    rw [Chen39TripleBVStockChange.switchStockWeight_eq_multiplicity]
    constructor
    · positivity
    · apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      rw [one_mul]
      exact_mod_cast Chen39TripleBVSecondMoment.pointMultiplicity_le_two Z Y X t
  have hsub : Ioc (5*X/6+6) (7*X/8+6) ⊆ Ioc L U ∪ Ioc U (U+12) := by
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Ioc.mp ht
    by_cases h : t ≤ U
    · apply mem_union_left _ (mem_Ioc.mpr ⟨?_,h⟩)
      dsimp [L,lowerShift]
      omega
    · apply mem_union_right _ (mem_Ioc.mpr ⟨lt_of_not_ge h,?_⟩)
      dsimp [U,upperShift]
      omega
  have hd : Disjoint (Ioc L U) (Ioc U (U+12)) := by
    apply disjoint_left.mpr
    intro t ht ht'
    exact (mem_Ioc.mp ht').1.not_ge (mem_Ioc.mp ht).2
  calc primeQInventory X Z Y ≤ ∑ t ∈ Ioc L U ∪ Ioc U (U+12),V t :=
        sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => (hV t).1)
    _ = fullStock X Z Y+∑ t ∈ Ioc U (U+12),V t := by rw [sum_union hd]; rfl
    _ ≤ fullStock X Z Y+∑ _t ∈ Ioc U (U+12),(1:ℝ) :=
      add_le_add le_rfl (sum_le_sum (fun t _ => (hV t).2))
    _ = _ := by simp

#print axioms actual_inventory_upper
#print axioms prime_q_inventory_le

end
end Chen39SwitchedPrimePhysical
