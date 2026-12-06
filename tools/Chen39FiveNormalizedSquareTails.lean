import Chen39FiveNormalizedStripFive

/-! A uniform square and common-prime tail for the eight normalized integer forms. -/
namespace Chen39FiveNormalizedSquareTails

open Finset ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open Chen39FiveNormalized Chen39FiveNormalizedMoment Chen39FiveNormalizedDebit
open scoped Classical BigOperators

open private ChenNearRightProductSquarefree.largePrimeDivisors
  ChenNearRightProductSquarefree.large_prime_card_le from ChenNearRightProductSquarefree

def slope : Fin 8 → ℕ := ![1,1,5,1,1,5,5,5]
def offset : Fin 8 → ℕ := ![2,4,0,2,4,0,6,8]
def mirrored : Fin 8 → Bool := ![false,false,false,true,true,true,true,true]

private theorem slope_bounds (i : Fin 8) : 1 ≤ slope i ∧ slope i ≤ 5 := by fin_cases i <;> decide
private theorem offset_bound (i : Fin 8) : offset i ≤ 8 := by fin_cases i <;> decide

private theorem affine_form {s v : ℕ} (hv : 0 < v) (hu : 0 < s-v) (i : Fin 8) :
    forms s i v+2 = slope i*endpoint s (mirrored i) v+offset i := by
  fin_cases i <;> simp [forms,slope,offset,mirrored,endpoint,restored] <;> omega

private theorem form_inj {s : ℕ} {A : Finset ℕ}
    (hA : ∀ v ∈ A, 0 < v ∧ 0 < s-v) (i : Fin 8) : Set.InjOn (forms s i) (A : Set ℕ) := by
  intro v hv u hu he
  obtain ⟨hv₀,hv₁⟩ := hA v hv
  obtain ⟨hu₀,hu₁⟩ := hA u hu
  fin_cases i <;> simp [forms,restored] at he <;> omega

private def c₁ (i j : Fin 8) : ℕ := slope i*offset j+2*slope j
private def c₂ (i j : Fin 8) : ℕ := slope j*offset i+2*slope i

private theorem constants_distinct : ∀ i j : Fin 8, i ≠ j → mirrored i = mirrored j → c₁ i j ≠ c₂ i j := by decide
private theorem c₁_bound (i j : Fin 8) : c₁ i j ≤ 50 := by
  have h := Nat.mul_le_mul (slope_bounds i).2 (offset_bound j)
  have hj := (slope_bounds j).2
  unfold c₁
  omega
private theorem c₂_bound (i j : Fin 8) : c₂ i j ≤ 50 := c₁_bound j i

private theorem same_side_no_common {s v r : ℕ} {i j : Fin 8}
    (hv : 0 < v) (hu : 0 < s-v) (hr : 50 < r) (hne : i ≠ j) (hSame : mirrored i = mirrored j)
    (hi : r ∣ forms s i v) (hj : r ∣ forms s j v) : False := by
  have h₁ := congrArg (fun n => slope j*n) (affine_form hv hu i)
  have h₂ := congrArg (fun n => slope i*n) (affine_form hv hu j)
  simp only [Nat.mul_add,← Nat.mul_assoc] at h₁ h₂
  rw [hSame,Nat.mul_comm (slope j) (slope i)] at h₁
  have he : slope j*forms s i v+c₁ i j = slope i*forms s j v+c₂ i j := by
    unfold c₁ c₂
    rw [Nat.mul_comm 2 (slope j),Nat.mul_comm 2 (slope i)]
    omega
  have m₁ : slope j*forms s i v+c₁ i j ≡ c₁ i j [MOD r] := by
    simpa only [zero_add] using ((hi.mul_left (slope j)).modEq_zero_nat.add_right (c₁ i j))
  have m₂ : slope i*forms s j v+c₂ i j ≡ c₂ i j [MOD r] := by
    simpa only [zero_add] using ((hj.mul_left (slope i)).modEq_zero_nat.add_right (c₂ i j))
  rw [he] at m₁
  have hm := m₁.symm.trans m₂
  change c₁ i j % r = c₂ i j % r at hm
  rw [Nat.mod_eq_of_lt ((c₁_bound i j).trans_lt hr),Nat.mod_eq_of_lt ((c₂_bound i j).trans_lt hr)] at hm
  exact constants_distinct i j hne hSame hm

def crossDet (s : ℕ) (i j : Fin 8) : ℕ :=
  slope i*slope j*s + slope j*offset i + slope i*offset j - 2*(slope i+slope j)

private theorem det_bounds {X s : ℕ} (hs : 120 ≤ s) (hSX : s ≤ X) (i j : Fin 8) :
    0 < crossDet s i j ∧ crossDet s i j ≤ X^2 := by
  have hXi : 120 ≤ X := hs.trans hSX
  have hA : 1 ≤ slope i*slope j := Nat.mul_le_mul (slope_bounds i).1 (slope_bounds j).1
  have hB : slope i*slope j ≤ 25 := Nat.mul_le_mul (slope_bounds i).2 (slope_bounds j).2
  have hC : slope j*offset i ≤ 40 := Nat.mul_le_mul (slope_bounds j).2 (offset_bound i)
  have hD : slope i*offset j ≤ 40 := Nat.mul_le_mul (slope_bounds i).2 (offset_bound j)
  have hMainL := Nat.mul_le_mul_right s hA
  have hMainU := Nat.mul_le_mul hB hSX
  refine ⟨?_,?_⟩
  · unfold crossDet
    have hi := (slope_bounds i).2
    have hj := (slope_bounds j).2
    omega
  · calc
      _ ≤ 26*X := by unfold crossDet; omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right X (by omega)

private theorem opposite_side_common {s v r : ℕ} {i j : Fin 8}
    (hv : 0 < v) (hu : 0 < s-v) (hOpp : mirrored i ≠ mirrored j)
    (hi : r ∣ forms s i v) (hj : r ∣ forms s j v) : r ∣ crossDet s i j := by
  have he : endpoint s (mirrored i) v + endpoint s (mirrored j) v = s := by
    cases hI : mirrored i <;> cases hJ : mirrored j <;> simp [hI,hJ,endpoint] at hOpp ⊢ <;> omega
  have h₁ := congrArg (fun n => slope j*n) (affine_form hv hu i)
  have h₂ := congrArg (fun n => slope i*n) (affine_form hv hu j)
  simp only [Nat.mul_add,← Nat.mul_assoc] at h₁ h₂
  have hS : (slope j*slope i)*endpoint s (mirrored i) v + (slope i*slope j)*endpoint s (mirrored j) v =
      slope i*slope j*s := calc
    _ = (slope i*slope j)*(endpoint s (mirrored i) v+endpoint s (mirrored j) v) := by ring
    _ = _ := congrArg (fun n => (slope i*slope j)*n) he
  have hDet : crossDet s i j = slope j*forms s i v+slope i*forms s j v := by
    unfold crossDet
    rw [Nat.mul_add 2,Nat.mul_comm 2 (slope i),Nat.mul_comm 2 (slope j)]
    omega
  rw [hDet]
  exact Nat.dvd_add (hi.mul_left _) (hj.mul_left _)

noncomputable def eightProduct (s v : ℕ) : ℕ := ∏ i : Fin 8, forms s i v

private noncomputable def squareBad (A : Finset ℕ) (s R : ℕ) (i : Fin 8) : Finset ℕ :=
  A.filter fun v => ∃ r : ℕ, R < r ∧ r^2 ∣ forms s i v

private noncomputable def pairBad (A : Finset ℕ) (X s : ℕ) (η : ℝ) (i j : Fin 8) : Finset ℕ :=
  if mirrored i = mirrored j then ∅ else
    (ChenNearRightProductSquarefree.largePrimeDivisors X (crossDet s i j) η).biUnion
      (fun r => A.filter (fun v => r ∣ forms s i v))

private noncomputable def bad (A : Finset ℕ) (X s : ℕ) (η : ℝ) : Finset ℕ :=
  ((univ : Finset (Fin 8)).biUnion (squareBad A s (powerFloor X η))) ∪
    ((univ : Finset (Fin 8)).biUnion (fun i => (univ : Finset (Fin 8)).biUnion (pairBad A X s η i)))

private theorem square_bad_card {A : Finset ℕ} {X s R : ℕ} (hR : 0 < R)
    (hA : ∀ v ∈ A, 0 < v ∧ 0 < s-v)
    (hF : ∀ i v, v ∈ A → 0 < forms s i v ∧ forms s i v ≤ 4*X) (i : Fin 8) :
    ((squareBad A s R i).card : ℝ) ≤ ((4*X+1 : ℕ) : ℝ)/(R : ℝ) := by
  have h := ChenSquareTailLarge.large_square_tail_card_le (B := 4*X) (s := 1) (by decide) hR
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun v => forms s i v-1)
  · intro v hv
    obtain ⟨hvA,r,hr,hd⟩ := mem_filter.mp hv
    have hPos := (hF i v hvA).1
    have hU := (hF i v hvA).2
    exact mem_filter.mpr ⟨mem_range.mpr (by change forms s i v-1 < 4*X+1; omega),r,hr,
      by rwa [show forms s i v-1+1 = forms s i v by omega]⟩
  · intro v hv u hu he
    obtain ⟨hvA,_⟩ := mem_filter.mp hv
    obtain ⟨huA,_⟩ := mem_filter.mp hu
    have h₁ := (hF i v hvA).1
    have h₂ := (hF i u huA).1
    change forms s i v-1 = forms s i u-1 at he
    exact form_inj hA i hvA huA (by omega)

private theorem multiples_card {A : Finset ℕ} {X s r : ℕ} (hr : 0 < r)
    (hA : ∀ v ∈ A, 0 < v ∧ 0 < s-v)
    (hF : ∀ i v, v ∈ A → 0 < forms s i v ∧ forms s i v ≤ 4*X) (i : Fin 8) :
    (A.filter (fun v => r ∣ forms s i v)).card ≤ (4*X)/r := by
  rw [← show (Icc 1 ((4*X)/r)).card = (4*X)/r by simp [Nat.card_Icc]]
  apply card_le_card_of_injOn (fun q => forms s i q/r)
  · intro q hq
    obtain ⟨hAq,hDiv⟩ := mem_filter.mp hq
    have hq₀ := (hF i q hAq).1
    have hqX := (hF i q hAq).2
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hq₀ hDiv) hr,Nat.div_le_div_right hqX⟩
  · intro q hq u hu he
    obtain ⟨hAq,hDivQ⟩ := mem_filter.mp hq
    obtain ⟨hAu,hDivU⟩ := mem_filter.mp hu
    exact form_inj hA i hAq hAu
      ((Nat.div_mul_cancel hDivQ).symm.trans ((congrArg (fun n => n*r) he).trans (Nat.div_mul_cancel hDivU)))

private theorem pair_bad_card {A : Finset ℕ} {X s : ℕ} {η : ℝ}
    (hs : 120 ≤ s) (hSX : s ≤ X) (hη : 0 < η)
    (hA : ∀ v ∈ A, 0 < v ∧ 0 < s-v)
    (hF : ∀ i v, v ∈ A → 0 < forms s i v ∧ forms s i v ≤ 4*X) (i j : Fin 8) :
    ((pairBad A X s η i j).card : ℝ) ≤ (8/η)*(X : ℝ)^(1-η) := by
  unfold pairBad
  split_ifs with h
  · rw [card_empty,Nat.cast_zero]
    positivity
  let P := ChenNearRightProductSquarefree.largePrimeDivisors X (crossDet s i j) η
  have hP : (P.card : ℝ) ≤ 2/η :=
    ChenNearRightProductSquarefree.large_prime_card_le (by omega) (det_bounds hs hSX i j).1
      (det_bounds hs hSX i j).2 hη
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hEach (r : ℕ) (hr : r ∈ P) : ((A.filter (fun v => r ∣ forms s i v)).card : ℝ) ≤ 4*(X : ℝ)^(1-η) := by
    have hrL : (X : ℝ)^η < r := (mem_filter.mp hr).2
    have hr₀ : 0 < r := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hx η).trans hrL)
    apply (Nat.cast_le.mpr (multiples_card hr₀ hA hF i)).trans
    apply Nat.cast_div_le.trans
    calc
      _ ≤ ((4*X : ℕ) : ℝ)/(X : ℝ)^η :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hx η) hrL.le
      _ = _ := by push_cast; rw [mul_div_assoc,Real.rpow_sub hx,Real.rpow_one]
  calc
    _ ≤ ∑ r ∈ P, ((A.filter (fun v => r ∣ forms s i v)).card : ℝ) :=
      by exact_mod_cast (card_biUnion_le (s := P) (t := fun r => A.filter (fun v => r ∣ forms s i v)))
    _ ≤ ∑ _r ∈ P, 4*(X : ℝ)^(1-η) := sum_le_sum hEach
    _ = (P.card : ℝ)*(4*(X : ℝ)^(1-η)) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hP (by positivity)).trans_eq (by ring)

/-- The common-prime tail uses the actual target determinant for each pair.
Repeated values at the reflection diagonal are included in this tail. -/
theorem failure_card_le {A : Finset ℕ} {X s : ℕ} {η : ℝ}
    (hs : 120 ≤ s) (hSX : s ≤ X) (hη : 0 < η) (hLarge : (50 : ℝ) ≤ (X : ℝ)^η)
    (hA : ∀ v ∈ A, 0 < v ∧ 0 < s-v)
    (hF : ∀ i v, v ∈ A → 0 < forms s i v ∧ forms s i v ≤ 4*X ∧
      Clean (powerFloor X η) (forms s i v)) :
    (((A.filter (fun v => ¬ Squarefree (eightProduct s v))).card) : ℝ) ≤
      (80+512/η)*(X : ℝ)^(1-η) := by
  let R := powerFloor X η
  let J : Finset (Fin 8) := univ
  let B := J.biUnion (squareBad A s R)
  let C := J.biUnion (fun i => J.biUnion (pairBad A X s η i))
  let T := bad A X s η
  have hT : T = B ∪ C := rfl
  have hR₅ : 50 ≤ R := Nat.le_floor hLarge
  have hR : 0 < R := by omega
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hF' (i : Fin 8) (v : ℕ) (hv : v ∈ A) : 0 < forms s i v ∧ forms s i v ≤ 4*X :=
    ⟨(hF i v hv).1,(hF i v hv).2.1⟩
  have hSub : A.filter (fun v => ¬ Squarefree (eightProduct s v)) ⊆ T := by
    intro v hBad
    obtain ⟨hv,hno⟩ := mem_filter.mp hBad
    by_contra hn
    rcases hA v hv with ⟨hv₀,hu₀⟩
    have hP (i : Fin 8) {r : ℕ} (hr : r.Prime) (hd : r ∣ forms s i v) : R < r := by
      by_contra! h
      exact (hF i v hv).2.2 r (Nat.mem_primesLE.mpr ⟨h,hr⟩) hd
    apply hno
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i _ j _ hij
      apply Nat.coprime_iff_isRelPrime.mp
      by_contra hc
      obtain ⟨r,hr,hi,hj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hrR := hP i hr hi
      by_cases hSame : mirrored i = mirrored j
      · exact same_side_no_common hv₀ hu₀ (hR₅.trans_lt hrR) hij hSame hi hj
      · have hd := opposite_side_common hv₀ hu₀ hSame hi hj
        have hD := hr.mem_primeFactors hd (det_bounds hs hSX i j).1.ne'
        have hrL : (X : ℝ)^η < r :=
          (Nat.lt_floor_add_one ((X : ℝ)^η)).trans_le (by exact_mod_cast (show R+1 ≤ r by omega))
        have hMem : v ∈ pairBad A X s η i j := by
          rw [pairBad,ite_eq_right hSame]
          exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨hD,hrL⟩,mem_filter.mpr ⟨hv,hi⟩⟩
        apply hn
        rw [hT]
        exact mem_union_right B (mem_biUnion.mpr ⟨i,mem_univ i,mem_biUnion.mpr ⟨j,mem_univ j,hMem⟩⟩)
    · intro i _
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro r hr hd
      have hrR := hP i hr ((dvd_mul_right r r).trans hd)
      have hMem : v ∈ squareBad A s R i := mem_filter.mpr ⟨hv,r,hrR,by simpa only [pow_two] using hd⟩
      apply hn
      rw [hT]
      exact mem_union_left C (mem_biUnion.mpr ⟨i,mem_univ i,hMem⟩)
  have hHalf : (X : ℝ)^η/2 ≤ (R : ℝ) := by
    have hh := Nat.lt_floor_add_one ((X : ℝ)^η)
    change (X : ℝ)^η < (R : ℝ)+1 at hh
    linarith only [hh,hLarge]
  have hLocal (i : Fin 8) : ((squareBad A s R i).card : ℝ) ≤ 10*(X : ℝ)^(1-η) := by
    apply (square_bad_card hR hA hF' i).trans
    have hX : ((4*X+1 : ℕ) : ℝ) ≤ 5*(X : ℝ) := by exact_mod_cast (show 4*X+1 ≤ 5*X by omega)
    calc
      _ ≤ ((4*X+1 : ℕ) : ℝ)/((X : ℝ)^η/2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hHalf
      _ ≤ (5*(X : ℝ))/((X : ℝ)^η/2) := div_le_div_of_nonneg_right hX (by positivity)
      _ = _ := by rw [div_div_eq_mul_div,show 5*(X : ℝ)*2 = 10*(X : ℝ) by ring,
          mul_div_assoc,Real.rpow_sub hx,Real.rpow_one]
  have hB : (B.card : ℝ) ≤ 80*(X : ℝ)^(1-η) := calc
    _ ≤ ∑ i ∈ J, ((squareBad A s R i).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := J) (t := squareBad A s R))
    _ ≤ ∑ _i ∈ J, 10*(X : ℝ)^(1-η) := sum_le_sum fun i _ => hLocal i
    _ = _ := by simp only [J,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  have hCRow (i : Fin 8) : (((J.biUnion (pairBad A X s η i)).card) : ℝ) ≤ 8*((8/η)*(X : ℝ)^(1-η)) := calc
    _ ≤ ∑ j ∈ J, ((pairBad A X s η i j).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := J) (t := pairBad A X s η i))
    _ ≤ ∑ _j ∈ J, (8/η)*(X : ℝ)^(1-η) := sum_le_sum fun j _ => pair_bad_card hs hSX hη hA hF' i j
    _ = _ := by simp [J]
  have hC : (C.card : ℝ) ≤ (512/η)*(X : ℝ)^(1-η) := calc
    _ ≤ ∑ i ∈ J, (((J.biUnion (pairBad A X s η i)).card) : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := J) (t := fun i => J.biUnion (pairBad A X s η i)))
    _ ≤ ∑ _i ∈ J, 8*((8/η)*(X : ℝ)^(1-η)) := sum_le_sum fun i _ => hCRow i
    _ = _ := by simp only [J,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  have hCount : (T.card : ℝ) ≤ (B.card : ℝ)+(C.card : ℝ) := by
    rw [hT]
    exact_mod_cast (card_union_le (s := B) (t := C))
  exact (Nat.cast_le.mpr (card_le_card hSub)).trans
    (hCount.trans ((add_le_add hB hC).trans_eq (by ring)))

theorem excludes_diagonal {s v : ℕ} (hPrime : v.Prime) (hEq : s-v = v) : ¬ Squarefree (eightProduct s v) := by
  intro hSF
  have h := prod_dvd_prod_of_subset ({0,3} : Finset (Fin 8)) univ (fun i => forms s i v) (subset_univ _)
  exact Nat.squarefree_iff_prime_squarefree.mp hSF v hPrime (by simpa [forms,eightProduct,hEq] using h)

#print axioms failure_card_le
#print axioms excludes_diagonal

end Chen39FiveNormalizedSquareTails
