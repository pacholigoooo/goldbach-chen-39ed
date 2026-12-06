import ChenNearRightStandalone

namespace Chen39PolynomialMatchedRows

open Finset Filter ChenPowerRows ChenQuantitativeBox39 ChenLogQuantitativeBox39
open scoped Classical
open private ChenPowerRows.scale ChenPowerRows.rows ChenPowerRows.scale_tendsto
  ChenPowerRows.polynomial_rows_fit ChenNearRightAbundance.row_union_bound
  from ChenNearRightStandalone

noncomputable section

abbrev block (X : ℕ) : ℕ := 3*X/5

def rowMass (N d : ℕ) (C : ℝ) : ℝ :=
  C*(N : ℝ)/((d : ℝ)*ChenRightWindowLogTwo.scaleLog N^4)

def Rich (X m d a b : ℕ) (C : ℝ) : Prop :=
  rowMass (block X) d C ≤ ((witnesses (block X) m d a b).card : ℝ)

private theorem shifted_geometry {X n : ℕ} (hX : 200 ≤ X) (hn : n ∈ window X)
    (k : ℕ) (hk : k=0 ∨ k=6) :
    n+k ∈ range (4*block X+1) ∧ 5*(2*block X) ≤ 4*(n+k) ∧
      4*(n+k) ≤ 7*(2*block X) ∧ (n+k)%6=4 := by
  obtain ⟨hi, hm⟩ := mem_filter.mp hn
  obtain ⟨lo, up⟩ := mem_Icc.mp hi
  rcases hk with rfl | rfl <;> unfold block <;>
    exact ⟨mem_range.mpr (by omega), by omega, by omega, by omega⟩

private def shiftedBad (X : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (window X).filter fun n => n ∈ U ∨ n+6 ∈ U

private theorem shiftedBad_card (X : ℕ) (U : Finset ℕ) :
    (shiftedBad X U).card ≤ 2*U.card := by
  let P := (window X).filter fun n => n+6 ∈ U
  have sub : shiftedBad X U ⊆ U ∪ P := by
    intro n hn
    obtain ⟨hw, h | h⟩ := mem_filter.mp hn
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,h⟩)
  have hc : P.card ≤ U.card := by
    apply card_le_card_of_injOn (fun n : ℕ => n+6)
    · intro n hn
      exact (mem_filter.mp hn).2
    · intro n _ t _ he
      change n+6=t+6 at he
      omega
  have := (card_le_card sub).trans (card_union_le U P)
  omega

set_option maxHeartbeats 800000 in
/-- A single exceptional set works on both targets, for every polynomially
bounded modulus and every admissible row of that modulus. -/
theorem simultaneous_rich_rows :
    ∃ θ δ C : ℝ, 0 < θ ∧ 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∃ E : Finset ℕ, (E.card : ℝ) ≤ 32*(X : ℝ)^(1-δ) ∧
        ∀ n ∈ window X, n ∉ E → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (X : ℝ)^θ →
          ∀ k : ℕ, (k=0 ∨ k=6) → ∀ a b : ℕ, admissible d (n+k) a b →
            Rich X (n+k) d a b C := by
  obtain ⟨κ, C, hκ, hκ₁, hC, boxes⟩ := box_few_log_witnesses
  let θ := min (κ/8) (1/64)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθκ : θ ≤ κ/8 := min_le_left _ _
  have hθfit : θ ≤ 1/64 := min_le_right _ _
  refine ⟨θ, κ-θ, C, hθ, by linarith, by linarith, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (200 : ℕ), ChenPowerRows.scale_tendsto.eventually boxes]
    with X hX hboxes
  let N := block X
  let D := Ioc 0 ⌊(X : ℝ)^θ⌋₊
  let S (d : ℕ) := (ChenPowerRows.rows d).biUnion
    (fun ab => logFewTargets N d ab.1 ab.2 C)
  let U := D.biUnion S
  have realX : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have floorLe := Nat.floor_le (Real.rpow_nonneg realX.le θ)
  have modBound (d : ℕ) (hd : d ∈ D) : 1 ≤ d ∧ (d : ℝ) ≤ (X : ℝ)^θ := by
    obtain ⟨hd0, hd1⟩ := mem_Ioc.mp hd
    exact ⟨hd0, (Nat.cast_le.mpr hd1).trans floorLe⟩
  have single (d : ℕ) (hd : d ∈ D) : ((S d).card : ℝ) ≤ 16*(X : ℝ)^(1-κ) := by
    obtain ⟨hd0, hdX⟩ := modBound d hd
    have fits := ChenPowerRows.polynomial_rows_fit (by omega : 120 ≤ X) hθfit hdX
    exact ChenNearRightAbundance.row_union_bound (by omega) hκ₁ hθκ hdX
      (fun a b => logFewTargets N d a b C)
      (fun a b ha hb hc => hboxes d a b hd0 fits ha hb hc)
  have hU : (U.card : ℝ) ≤ 16*(X : ℝ)^(1-(κ-θ)) := calc
    _ ≤ ∑ d ∈ D, ((S d).card : ℝ) := by exact_mod_cast card_biUnion_le (s := D) (t := S)
    _ ≤ ∑ _d ∈ D, 16*(X : ℝ)^(1-κ) := sum_le_sum single
    _ = (⌊(X : ℝ)^θ⌋₊ : ℝ)*(16*(X : ℝ)^(1-κ)) := by simp [D]
    _ ≤ (X : ℝ)^θ*(16*(X : ℝ)^(1-κ)) :=
      mul_le_mul_of_nonneg_right floorLe (by positivity)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_add realX]; congr 2; ring
  refine ⟨shiftedBad X U, ?_, ?_⟩
  · have h : ((shiftedBad X U).card : ℝ) ≤ 2*(U.card : ℝ) := by
      exact_mod_cast shiftedBad_card X U
    linarith only [h,hU]
  intro n hn hE d hd hdX k hk a b hab
  obtain ⟨ha,hb,hcop,hsum⟩ := hab
  have hdD : d ∈ D := mem_Ioc.mpr ⟨hd,Nat.le_floor hdX⟩
  have hrow : (a,b) ∈ ChenPowerRows.rows d :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩,hcop⟩
  obtain ⟨hr,hlo,hhi,hmod⟩ := shifted_geometry hX hn k hk
  by_contra hsmall
  have hf : n+k ∈ logFewTargets N d a b C :=
    mem_filter.mpr ⟨hr,hlo,hhi,hmod,hsum,lt_of_not_ge hsmall⟩
  have ht : n+k ∈ U := mem_biUnion.mpr ⟨d,hdD,mem_biUnion.mpr ⟨(a,b),hrow,hf⟩⟩
  apply hE
  rcases hk with rfl | rfl
  · exact mem_filter.mpr ⟨hn,Or.inl (by simpa using ht)⟩
  · exact mem_filter.mpr ⟨hn,Or.inr ht⟩

open ChenResidueTransfer
open private ChenResidueTransfer.representative ChenResidueTransfer.compatible_of_projections
  ChenAllResidueRows.coprime_of_congruent from ChenNearRightStandalone

private theorem reduce_target (d n : ℕ) : LocalRows d n ↔ LocalRows d (n%d) := by
  have h : (n%d+6)%d=(n+6)%d := (Nat.mod_modEq n d).add_right 6
  simp only [LocalRows, Nat.mod_mod, h]

private theorem five_rows (n : ℕ) : LocalRows 5 n ↔ n%5 ≠ 1 ∧ n%5 ≠ 4 := by
  have table : ∀ r : Fin 5, LocalRows 5 r.val ↔ r.val ≠ 1 ∧ r.val ≠ 4 := by
    unfold LocalRows Compatible
    decide +kernel
  exact (reduce_target 5 n).trans (table ⟨n%5,Nat.mod_lt _ (by decide)⟩)

private theorem rows_of_divisor {d n m : ℕ} (hm : 0 < m) (hmd : m ∣ d)
    (rows : LocalRows d n) : LocalRows m n := by
  obtain ⟨a,b,c,hab,hac,hs,ht⟩ := rows
  let f (x : Fin d) : Fin m := ⟨x.val%m,Nat.mod_lt _ hm⟩
  have proj (x : Fin d) : (f x).val ≡ x.val [MOD m] := Nat.mod_modEq _ _
  have compat (x y : Fin d) (hxy : Compatible x y) : Compatible (f x) (f y) :=
    ChenAllResidueRows.coprime_of_congruent
      ((((proj x).mul ((proj x).add_right 2)).mul (proj y)).mul ((proj y).add_right 2))
      (Nat.Coprime.of_dvd_right hmd hxy)
  refine ⟨f a,f b,f c,compat a b hab,compat a c hac,?_,?_⟩
  · exact (Nat.ModEq.of_dvd hmd hs).trans ((proj a).add (proj b)).symm
  · exact (Nat.ModEq.of_dvd hmd ht).trans ((proj a).add (proj c)).symm

private theorem combine_local_rows {d n : ℕ} (hd : 0 < d)
    (loc : ∀ p ∈ d.primeFactors, LocalRows p n) : LocalRows d n := by
  let : NeZero d := ⟨hd.ne'⟩
  have hloc : ∀ p ∈ d.primeFactors, ∃ a b c : ℕ,
      (a*(a+2)*b*(b+2)).Coprime p ∧ (a*(a+2)*c*(c+2)).Coprime p ∧
        n ≡ a+b [MOD p] ∧ n+6 ≡ a+c [MOD p] := by
    intro p hp
    obtain ⟨a,b,c,hab,hac,hs,ht⟩ := loc p hp
    exact ⟨a,b,c,hab,hac,hs,ht⟩
  choose a b c hab hac hsum hsum' using hloc
  let f (p : ℕ) := if hp : p ∈ d.primeFactors then a p hp else 0
  let K := Nat.chineseRemainderOfFinset f id d.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  let A : Fin d := ⟨K.val%d,Nat.mod_lt _ hd⟩
  have hA (p : ℕ) (hp : p ∈ d.primeFactors) : A.val ≡ a p hp [MOD p] := by
    have hk := K.property p hp
    change K.val ≡ f p [MOD p] at hk
    exact ((Nat.mod_modEq K.val d).of_dvd (Nat.dvd_of_mem_primeFactors hp)).trans
      (by simpa only [f,dite_eq_left hp] using hk)
  have fill (t : ℕ) : ∃ B : Fin d, t ≡ A.val+B.val [MOD d] := by
    let z : ZMod d := (t : ZMod d) - (A.val : ZMod d)
    refine ⟨ChenResidueTransfer.representative z, (ZMod.natCast_eq_natCast_iff' _ _ d).mp ?_⟩
    change (t : ZMod d) = ((A.val+z.val : ℕ) : ZMod d)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    dsimp [z]
    ring
  obtain ⟨B,hAB⟩ := fill n
  obtain ⟨C,hAC⟩ := fill (n+6)
  refine ⟨A,B,C,?_,?_,hAB,hAC⟩
  · apply ChenResidueTransfer.compatible_of_projections hd
    intro p hp
    have h := ((hAB.of_dvd (Nat.dvd_of_mem_primeFactors hp)).symm.trans (hsum p hp))
    exact ⟨a p hp,b p hp,hA p hp,(hA p hp).add_left_cancel h,hab p hp⟩
  · apply ChenResidueTransfer.compatible_of_projections hd
    intro p hp
    have h := ((hAC.of_dvd (Nat.dvd_of_mem_primeFactors hp)).symm.trans (hsum' p hp))
    exact ⟨a p hp,c p hp,hA p hp,(hA p hp).add_left_cancel h,hac p hp⟩

/-- On the original target class, only the prime five can obstruct two
ordinary admissible Chen rows with a common left residue. -/
theorem local_rows_iff {d n : ℕ} (hd : 0 < d) (hn : n%6=4) :
    LocalRows d n ↔ (5 ∣ d → n%5 ≠ 1 ∧ n%5 ≠ 4) := by
  constructor
  · intro rows h5
    exact (five_rows n).mp (rows_of_divisor (by decide) h5 rows)
  · intro h
    apply combine_local_rows hd
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    by_cases upper : 7 ≤ p
    · exact local_prime p n prime upper
    have small : p=2 ∨ p=3 ∨ p=5 := by
      interval_cases p <;> first | omega | norm_num at prime
    rcases small with rfl | rfl | rfl
    · refine ⟨1,1,1,by unfold Compatible; decide,by unfold Compatible; decide,?_,?_⟩ <;>
        change _ = (1+1)%2 <;> omega
    · refine ⟨2,2,2,by unfold Compatible; decide,by unfold Compatible; decide,?_,?_⟩ <;>
        change _ = (2+2)%3 <;> omega
    · exact (five_rows n).mpr (h (Nat.dvd_of_mem_primeFactors hp))

/-- CRT selects compatible rows with the same left residue. Both rows retain
their separate logarithmic counts, simultaneously for every locally admissible modulus. -/
theorem polynomial_matched_multiplicity :
    ∃ θ δ C : ℝ, 0 < θ ∧ 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∃ E : Finset ℕ, (E.card : ℝ) ≤ 32*(X : ℝ)^(1-δ) ∧
        ∀ n ∈ window X, n ∉ E → ∀ d : ℕ, 1 ≤ d → (5 ∣ d → n%5 ≠ 1 ∧ n%5 ≠ 4) →
          (d : ℝ) ≤ (X : ℝ)^θ → ∃ a b c : Fin d,
            Rich X n d a.val b.val C ∧ Rich X (n+6) d a.val c.val C := by
  obtain ⟨θ,δ,C,hθ,hδ,hδ₁,hC,rows⟩ := simultaneous_rich_rows
  refine ⟨θ,δ,C,hθ,hδ,hδ₁,hC,?_⟩
  filter_upwards [rows] with X hrows
  obtain ⟨E,hE,hr⟩ := hrows
  refine ⟨E,hE,fun n hn hgood d hd hcop hdx => ?_⟩
  obtain ⟨a,b,c,hab,hac,hs,ht⟩ := (local_rows_iff hd (mem_filter.mp hn).2).mpr hcop
  refine ⟨a,b,c,?_,?_⟩
  · simpa using hr n hn hgood d hd hdx 0 (Or.inl rfl) a b
      (show admissible d (n+0) a b from ⟨a.isLt,b.isLt,hab,by simpa using hs⟩)
  · exact hr n hn hgood d hd hdx 6 (Or.inr rfl) a c ⟨a.isLt,c.isLt,hac,ht⟩

#print axioms simultaneous_rich_rows
#print axioms local_rows_iff
#print axioms polynomial_matched_multiplicity

end
end Chen39PolynomialMatchedRows
