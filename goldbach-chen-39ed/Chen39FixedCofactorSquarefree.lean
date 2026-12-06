import Chen39CofactorRoughSupply
import Chen39OneSidedSquarefree

/-! Squarefree six-form witnesses for the unconditional prime-cofactor count. -/

namespace Chen39FixedCofactorSquarefree

open Filter Finset ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open ChenSquareSample.RoughModel QuantRowsToJoint39FourMoment
open Chen39CofactorChenCore Chen39CofactorRoughTransfer Chen39CofactorRoughSupply
open Chen39OneSidedSquarefree ChenNearRightProductSquarefree ChenSquareTailLarge
open scoped Classical Topology
noncomputable section

open private ChenNearRightProductSquarefree.shift_coprime ChenNearRightProductSquarefree.squarefree_of_join
  from ChenNearRightProductSquarefree
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

def rightBad (B R : ℕ) :=
  (largeSquareTail B 1 R).image (· + 1) ∪ largeSquareTail B 2 R ∪ largeSquareTail B 6 R

theorem right_bad_card {X : ℕ} {κ : ℝ} (hX : 120 ≤ X) (hCut : 2 ≤ (X:ℝ)^κ) :
    ((rightBad (2*X) (powerFloor X κ)).card : ℝ) ≤ 18*(X:ℝ)^(1-κ) := by
  let R := powerFloor X κ
  have hXpos : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hHalf : (X:ℝ)^κ / 2 ≤ (R:ℝ) := by
    have hF := Nat.lt_floor_add_one ((X:ℝ)^κ)
    change (X:ℝ)^κ < (R:ℝ)+1 at hF
    linarith only [hCut,hF]
  have hR : 0 < R := Nat.cast_pos.mp ((half_pos (Real.rpow_pos_of_pos hXpos κ)).trans_le hHalf)
  have bound (s : ℕ) (h₀ : 0<s) (h₁ : s≤6) :
      ((largeSquareTail (2*X) s R).card:ℝ) ≤ 6*(X:ℝ)^(1-κ) := calc
    _ ≤ ((2*X+s:ℕ):ℝ)/(R:ℝ) := large_square_tail_card_le h₀ hR
    _ ≤ (3*(X:ℝ))/((X:ℝ)^κ/2) := div_le_div₀ (by positivity) (by exact_mod_cast (show 2*X+s≤3*X by omega))
      (half_pos (Real.rpow_pos_of_pos hXpos κ)) hHalf
    _ = _ := by rw [div_div_eq_mul_div, show (3*(X:ℝ))*2=6*(X:ℝ) by ring, mul_div_assoc,
                      Real.rpow_sub hXpos,Real.rpow_one]
  let A := (largeSquareTail (2*X) 1 R).image (· + 1)
  let B := largeSquareTail (2*X) 2 R
  let C := largeSquareTail (2*X) 6 R
  have hA : (A.card:ℝ) ≤ ((largeSquareTail (2*X) 1 R).card:ℝ) := by exact_mod_cast card_image_le
  have hAB : ((A∪B).card:ℝ) ≤ A.card+B.card := by exact_mod_cast (card_union_le (s:=A) (t:=B))
  have hABC : (((A∪B)∪C).card:ℝ) ≤ (A∪B).card+C.card := by exact_mod_cast (card_union_le (s:=A∪B) (t:=C))
  change (((A∪B)∪C).card:ℝ) ≤ _
  linarith only [hA,hAB,hABC,bound 1 (by decide) (by decide),bound 2 (by decide) (by decide),
    bound 6 (by decide) (by decide)]

theorem right_squarefree {q B R Z u : ℕ} (hpos : 0<q) (hB : q≤B)
    (h8 : 8≤R) (hR : R≤Z) (h₀ : Clean Z q) (h₂ : Clean Z (q+2)) (h₆ : Clean Z (q+6))
    (huZ : Z<u) (hu : u.Prime) (hEq : q+8=5*u) (hbad : q∉rightBad B R) :
    Squarefree (rightProduct q) := by
  have small {m r : ℕ} (h : Clean Z m) (hp : r.Prime) (hr : r≤R) := h r (Nat.mem_primesLE.mpr ⟨hr.trans hR,hp⟩)
  have sf {m : ℕ} (hc : Clean Z m)
      (h : ∀ r : ℕ, R<r → r^2∣m → q∈rightBad B R) : Squarefree m := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hp hd
    by_cases hr : r≤R
    · exact small hc hp hr ((dvd_mul_right r r).trans hd)
    · exact hbad (h r (by omega) (by simpa only [pow_two] using hd))
  have s₀ : Squarefree q := sf h₀ (by
    intro r hr hd
    apply mem_union_left
    apply mem_union_left
    refine mem_image.mpr ⟨q-1,mem_filter.mpr ⟨mem_range.mpr (by omega),r,hr,?_⟩,by omega⟩
    rwa [show q-1+1=q by omega])
  have s₂ : Squarefree (q+2) := sf h₂ (fun r hr hd =>
    mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),r,hr,hd⟩)))
  have s₆ : Squarefree (q+6) := sf h₆ (fun r hr hd =>
    mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),r,hr,hd⟩))
  have five : Nat.Prime 5 := by decide
  have s₈ : Squarefree (q+8) := hEq ▸ ChenNearRightProductSquarefree.squarefree_of_join five.prime.squarefree
    hu.prime.squarefree ((Nat.coprime_primes five hu).mpr (by omega))
  have cp {i j : ℕ} (hi : i<j) (hj : j≤8) (hc : Clean Z (q+i)) : (q+i).Coprime (q+j) :=
    ChenNearRightProductSquarefree.shift_coprime (M:=8) hi (by omega) (fun _ hp hr => small hc hp (hr.trans h8))
  have c₀ (j : ℕ) (h : 0<j) (h' : j≤8) : q.Coprime (q+j) := by
    simpa only [Nat.add_zero] using cp h h' (by simpa only [Nat.add_zero] using h₀)
  have c₂ (j : ℕ) (h : 2<j) (h' : j≤8) := cp h h' h₂
  exact ChenNearRightProductSquarefree.squarefree_of_join
    (ChenNearRightProductSquarefree.squarefree_of_join s₀ s₂ (c₀ 2 (by decide) (by decide)))
    (ChenNearRightProductSquarefree.squarefree_of_join s₆ s₈ (cp (by decide : 6<8) (by decide) h₆))
    (((c₀ 6 (by decide) (by decide)).mul_right (c₀ 8 (by decide) (by decide))).symm.mul_right
       ((c₂ 6 (by decide) (by decide)).mul_right (c₂ 8 (by decide) (by decide))).symm).symm

private theorem absorb {κ C c : ℝ} (hκ : 0<κ) (hC : 0<C) (hc : 0<c) :
    ∀ᶠ X : ℕ in atTop, C*(X:ℝ)^(1-κ) ≤ c*(X:ℝ)/Real.log (X:ℝ)^6 := by
  filter_upwards [ChenPrescribedProgressions.log_power_le 6 hκ (div_pos hc hC),
    eventually_ge_atTop (2:ℕ)] with X hL hX
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  apply (le_div_iff₀ (pow_pos (Real.log_pos (Nat.one_lt_cast.mpr (by omega))) 6)).mpr
  calc
    _ ≤ (C*(X:ℝ)^(1-κ))*((c/C)*(X:ℝ)^κ) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = (C*(c/C)) * ((X:ℝ)^(1-κ)*(X:ℝ)^κ) := by ring
    _ = c*(X:ℝ) := by rw [← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]; field_simp

def squarefreePart (T : ℕ) (A : Finset ℕ) := A.filter (fun q => Squarefree (fullProduct T q))

theorem eventually_squarefree_subfamily {Q : ℕ} {c : ℝ} (hκ : 0<rankAlpha Q) (hc : 0<c) :
    ∀ᶠ X : ℕ in atTop, ∀ {T Z w : ℕ} (S : Finset ℕ),
      0<T → T≤2*X → powerFloor X (rankAlpha Q) ≤ w → w≤Z →
      S ⊆ chenRow (fixedPrimeRight X Z) X T w →
      c*(X:ℝ)/Real.log (X:ℝ)^6 ≤ (S.card:ℝ) →
      c/2*(X:ℝ)/Real.log (X:ℝ)^6 ≤ ((squarefreePart T S).card:ℝ) ∧
        (S.card:ℝ)/2 ≤ ((squarefreePart T S).card:ℝ) := by
  let κ := rankAlpha Q
  have hQ : 1≤Q := by
    by_contra! hz
    have hz' : Q=0 := by omega
    norm_num [hz', rankAlpha] at hκ
  have hκ' : κ≤1 := (div_le_one (by positivity : 0<(Q:ℝ)^3)).mpr (one_le_pow₀ (Nat.one_le_cast.mpr hQ))
  have hCut := ((tendsto_rpow_atTop hκ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 8
  have hA := absorb (κ:=κ) (C:=64/κ+30) (c:=c/2) hκ (by dsimp only [κ]; positivity) (by positivity)
  filter_upwards [hCut,hA,eventually_ge_atTop (480:ℕ)] with X hCut hA hX T Z w S ht htX hw hwZ hS hLower
  have h₂ : (2:ℝ)≤(X:ℝ)^κ := by change (8:ℝ)≤(X:ℝ)^κ at hCut; linarith
  let R := powerFloor X κ
  have h8 : 8≤R := Nat.le_floor hCut
  let U := rightBad (2*X) R ∪ productBad X T κ
  have sub : S \ U ⊆ squarefreePart T S := by
    intro q hq
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hq
    obtain ⟨hqT,hI,_,hChen,hp,hp₂,hq₀,hq₂,hq₆,u,_,huZ,hPrime,_,hEq⟩ := mem_prime_cofactor_chen_row hX (hS hs)
    have hqpos : 0<q := (Nat.zero_le _).trans_lt (mem_Ioc.mp hI).1
    have hBad := not_or.mp (fun hh => hu (mem_union.mpr hh))
    exact mem_filter.mpr ⟨hs,squarefree_off_bad ht hqT h₂ hChen.1 (clean_mono hw hp) (clean_mono hw hp₂)
      (right_squarefree hqpos (hqT.trans htX) h8 (hw.trans hwZ) hq₀ hq₂ hq₆ huZ hPrime hEq hBad.1) hBad.2⟩
  have hRU : (U.card:ℝ) ≤ (64/κ+30)*(X:ℝ)^(1-κ) := by
    have hu : (U.card:ℝ) ≤ (rightBad (2*X) R).card+(productBad X T κ).card := by
      exact_mod_cast (card_union_le (rightBad (2*X) R) (productBad X T κ))
    linarith only [hu,right_bad_card (by omega : 120≤X) h₂,
      product_bad_card_le (by omega : 120≤X) ht htX hκ hκ' h₂]
  have hSum : S.card ≤ (squarefreePart T S).card+U.card :=
    (card_le_card_sdiff_add_card (s:=S) (t:=U)).trans (Nat.add_le_add_right (card_le_card sub) _)
  have hSum' := (Nat.cast_le (α:=ℝ)).mpr hSum
  rw [Nat.cast_add] at hSum'
  have hDouble : c*(X:ℝ)/Real.log (X:ℝ)^6 = 2*(c/2*(X:ℝ)/Real.log (X:ℝ)^6) := by ring
  rw [hDouble] at hLower
  constructor <;> linarith only [hSum',hLower,hRU.trans hA]

def squarefreeRow (X T w : ℕ) :=
  squarefreePart T (chenRow (fixedPrimeRight X (powerFloor X roughExponent)) X T w)

theorem unconditional_squarefree_cofactor_chens :
    ∃ (Q : ℕ) (c ρ : ℝ), 0 < rankAlpha Q ∧ 0 < c ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ X : ℕ in atTop,
        let w := smallCut (3*(3*X/5)) Q
        let Z := powerFloor X roughExponent
        powerFloor X (rankAlpha Q) ≤ w ∧ w ≤ Z ∧
        ∃ E : Finset ℕ, (E.card:ℝ) ≤ (X:ℝ)^(1-ρ) ∧
          ∀ T ∈ hardTargets X, T ∉ E →
            c*(X:ℝ)/Real.log (X:ℝ)^6 ≤ ((squarefreeRow X T w).card:ℝ) := by
  obtain ⟨Q,c,ρ,hκ,hc,hρ,hρ',hLarge⟩ := true_left_chen_and_prime_cofactor
  refine ⟨Q,c/2,ρ,hκ,by positivity,hρ,hρ',?_⟩
  filter_upwards [hLarge,eventually_squarefree_subfamily hκ hc] with X hLarge hSF w Z
  obtain ⟨hw,hwZ,E,hE,hRows⟩ := hLarge
  refine ⟨hw,hwZ,E,hE,?_⟩
  intro T hT hTE
  have hTarget := mem_Icc.mp (mem_filter.mp (mem_filter.mp hT).1).1
  exact (hSF _ (by omega : 0<T) hTarget.2 hw hwZ (fun _ hx => hx) (hRows T hT hTE)).1

#print axioms right_bad_card
#print axioms eventually_squarefree_subfamily
#print axioms unconditional_squarefree_cofactor_chens

end
end Chen39FixedCofactorSquarefree
