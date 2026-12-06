import Chen39FiveNormalizedSquareTails

/-! Squarefree normalized products with the same original-window exceptions. -/
namespace Chen39FiveNormalizedSquarefree

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open Chen39FiveNormalized Chen39FiveNormalizedMask Chen39FiveNormalizedMoment
open Chen39FiveNormalizedOriginal Chen39FiveNormalizedStripFive Chen39FiveNormalizedSquareTails
open scoped Classical BigOperators Topology

open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

noncomputable def squarefreeRight (X T : ℕ) (γ : ℝ) : Finset ℕ :=
  (originalRight X T γ).filter (fun q => Squarefree (eightProduct (normalizedTarget T) (leftCofactor T q)))

theorem stripped_dvd_eight {X T q : ℕ} {γ : ℝ} (hq : q ∈ originalRight X T γ) :
    strippedProduct T q ∣ eightProduct (normalizedTarget T) (leftCofactor T q) := by
  let s := normalizedTarget T
  let v := leftCofactor T q
  let u := rightCofactor q
  obtain ⟨_,_,hP,hA,hL,hR,_,_⟩ := member_coordinates hq
  have hu : s-v = u := by change v+u=s at hA; omega
  have hp : restored v = T-q := hL.symm
  have hq' : restored u = q := hR.symm
  have hSix : 5*u+4 = q+6 := by
    have := hP.1.two_le
    unfold restored at hq'
    change 2 ≤ u at this
    omega
  have hEight : 5*u+6 = q+8 := by omega
  let I : Finset (Fin 8) := {0,2,3,5,6,7}
  have h := prod_dvd_prod_of_subset I univ (fun i => forms s i v) (subset_univ _)
  have he : (∏ i ∈ I, forms s i v) = strippedProduct T q := by
    simp [I,forms,hu,hp,hq',hSix,hEight,strippedProduct,v,u]
    ring
  rw [he] at h
  exact h

theorem member_squarefree {X T q : ℕ} {γ : ℝ} (hCut : 5 ≤ powerFloor X γ)
    (hq : q ∈ squarefreeRight X T γ) :
    Squarefree (strippedProduct T q) ∧ leftCofactor T q ≠ rightCofactor q ∧
      Squarefree (T-q) ∧ Squarefree (T-q+2) ∧ Squarefree q ∧ Squarefree (q+2) ∧
      Squarefree (q+6) ∧ Squarefree (q+8) := by
  obtain ⟨hMem,hSF⟩ := mem_filter.mp hq
  have hStrip : Squarefree (strippedProduct T q) := Squarefree.squarefree_of_dvd (stripped_dvd_eight hMem) hSF
  refine ⟨hStrip,?_,individual_squarefree hCut hMem hStrip⟩
  intro he
  obtain ⟨_,hC,_,hSum,_,_,_,_⟩ := member_coordinates hMem
  have hu : normalizedTarget T - leftCofactor T q = leftCofactor T q := by omega
  exact excludes_diagonal hC.1 hu hSF

theorem original_failure_card_le {X T : ℕ} {γ η : ℝ}
    (hX : 480 ≤ X) (hLo : X+X/2 < T) (hHi : T ≤ 2*X)
    (hη : 0 < η) (hηγ : η ≤ γ) (hLarge : (50 : ℝ) ≤ (X : ℝ)^η) :
    (((originalRight X T γ).filter (fun q => ¬ Squarefree (eightProduct (normalizedTarget T) (leftCofactor T q)))).card : ℝ) ≤
      (80+512/η)*(X : ℝ)^(1-η) := by
  let s := normalizedTarget T
  let W := originalRight X T γ
  let A := W.image (leftCofactor T)
  let B := W.filter (fun q => ¬ Squarefree (eightProduct s (leftCofactor T q)))
  have hs : 120 ≤ s := by dsimp only [s,normalizedTarget]; omega
  have hSX : s ≤ X := by dsimp only [s,normalizedTarget]; omega
  have hCut : powerFloor X η ≤ powerFloor X γ := Nat.floor_le_floor
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) hηγ)
  have hinj : Set.InjOn (leftCofactor T) (W : Set ℕ) := by
    intro q hq r hr he
    obtain ⟨hq',_,_,_,hQ,_,_,_⟩ := member_coordinates hq
    obtain ⟨hr',_,_,_,hR,_,_,_⟩ := member_coordinates hr
    change T-q = restored (leftCofactor T q) at hQ
    change T-r = restored (leftCofactor T r) at hR
    rw [he] at hQ
    omega
  have hSub : B.image (leftCofactor T) ⊆ A.filter (fun v => ¬ Squarefree (eightProduct s v)) := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨hq,hsq⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_image.mpr ⟨q,hq,rfl⟩,hsq⟩
  have hPos (v : ℕ) (hv : v ∈ A) : 0 < v ∧ 0 < s-v := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨_,hL,hR,hSum,_,_,_,_⟩ := member_coordinates hq
    have hV := hL.1.pos
    have hU := hR.1.pos
    change leftCofactor T q+rightCofactor q=s at hSum
    omega
  have hF (i : Fin 8) (v : ℕ) (hv : v ∈ A) : 0 < forms s i v ∧ forms s i v ≤ 4*X ∧
      Clean (powerFloor X η) (forms s i v) := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    let v := leftCofactor T q
    let u := rightCofactor q
    obtain ⟨hq',hV,hU,hSum,hL,hR,hCL,hCR⟩ := member_coordinates hq
    change v+u=s at hSum
    have he : s-v=u := by omega
    have hv₂ : 2 ≤ v := hV.1.two_le
    have hu₂ : 2 ≤ u := hU.1.two_le
    change T-q = restored v at hL
    change q = restored u at hR
    have hVBound : 5*v ≤ 2*X+2 := by unfold restored at hL; omega
    have hUBound : 5*u ≤ 2*X+2 := by unfold restored at hR; omega
    change 0 < forms s i v ∧ forms s i v ≤ 4*X ∧ Clean (powerFloor X η) (forms s i v)
    have hBounds : 0 < forms s i v ∧ forms s i v ≤ 4*X := by
      fin_cases i <;> simp [forms,he,restored] <;> omega
    refine ⟨hBounds.1,hBounds.2,?_⟩
    intro p hp
    have hp' : p ∈ (powerFloor X γ).primesLE := Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hp).1.trans hCut,Nat.prime_of_mem_primesLE hp⟩
    obtain ⟨h₀,h₁,h₂,_⟩ := hCL p hp'
    obtain ⟨h₃,h₄,h₅,hrest⟩ := hCR p hp'
    obtain ⟨h₆,h₇⟩ := hrest rfl
    fin_cases i <;> simpa [forms,he]
  have hCard := card_le_card hSub
  rw [card_image_of_injOn (fun _ hq _ hr h => hinj (mem_filter.mp hq).1 (mem_filter.mp hr).1 h)] at hCard
  exact (Nat.cast_le.mpr hCard).trans (failure_card_le hs hSX hη hLarge hPos hF)

private theorem eventual_failure_half {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ X : ℕ in atTop, 5 ≤ powerFloor X γ ∧ ∀ T : ℕ, X+X/2 < T → T ≤ 2*X →
      (((originalRight X T γ).filter (fun q => ¬ Squarefree (eightProduct (normalizedTarget T) (leftCofactor T q)))).card : ℝ) ≤
        (c/2)*(X : ℝ)/(1+Real.log (X : ℝ))^8 := by
  let η := min γ 1/2
  let C := 80+512/η
  have hη : 0 < η := half_pos (lt_min hγ zero_lt_one)
  have hηγ : η ≤ γ := (half_le_self (lt_min hγ zero_lt_one).le).trans (min_le_left _ _)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hLog := ChenPrescribedProgressions.log_power_le 8 hη (show 0 < c/(512*C) by positivity)
  have hGrow := ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 50
  have hLog₁ := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hLog,hGrow,hLog₁,eventually_ge_atTop (480 : ℕ)] with X hLog hGrow hLog₁ hX
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hLarge : (50 : ℝ) ≤ (X : ℝ)^η := hGrow
  have hL : 1 ≤ Real.log (X : ℝ) := hLog₁
  have hLpos : 0 < 1+Real.log (X : ℝ) := by linarith only [hL]
  refine ⟨Nat.le_floor ((by norm_num : (5 : ℝ) ≤ 50).trans
    (hLarge.trans (Real.rpow_le_rpow_of_exponent_le hX₁ hηγ))),?_⟩
  intro T hLo hHi
  have hDen : (1+Real.log (X : ℝ))^8 ≤ ((c/2)/C)*(X : ℝ)^η := calc
    _ ≤ (2*Real.log (X : ℝ))^8 := pow_le_pow_left₀ hLpos.le (by linarith only [hL]) 8
    _ ≤ 2^8*(c/(512*C)*(X : ℝ)^η) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hLog (by norm_num)
    _ = _ := by field_simp [hC.ne']; norm_num
  apply (original_failure_card_le hX hLo hHi hη hηγ hLarge).trans
  apply (le_div_iff₀ (pow_pos hLpos 8)).mpr
  calc
    C*(X : ℝ)^(1-η)*(1+Real.log (X : ℝ))^8 ≤ C*(X : ℝ)^(1-η)*(((c/2)/C)*(X : ℝ)^η) :=
      mul_le_mul_of_nonneg_left hDen (by positivity)
    _ = (c/2)*((X : ℝ)^(1-η)*(X : ℝ)^η) := by field_simp [hC.ne']
    _ = _ := by rw [← Real.rpow_add hXpos,sub_add_cancel,Real.rpow_one]

/-- At least half the original same-pair witnesses remain when the eight
normalized forms are required to have squarefree product. -/
theorem original_squarefree_count :
    ∃ (c γ ρ : ℝ), 0 < c ∧ 0 < γ ∧ 0 < ρ ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
        ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30 = 16 → T ∉ E →
          let S := squarefreeRight X T γ
          ((originalRight X T γ).card : ℝ)/2 ≤ (S.card : ℝ) ∧
          (c/2)*(X : ℝ)/(1+Real.log (X : ℝ))^8 ≤ (S.card : ℝ) ∧
          ∀ q ∈ S, Squarefree (strippedProduct T q) ∧ leftCofactor T q ≠ rightCofactor q ∧
            Squarefree (T-q) ∧ Squarefree (T-q+2) ∧ Squarefree q ∧ Squarefree (q+2) ∧
              Squarefree (q+6) ∧ Squarefree (q+8) := by
  obtain ⟨c,γ,ρ,hc,hγ,hρ,hCount⟩ := original_double_chen_count
  refine ⟨c,γ,ρ,hc,hγ,hρ,?_⟩
  filter_upwards [hCount,eventual_failure_half hc hγ] with X hCount hLoss
  obtain ⟨E,hE,hCount⟩ := hCount
  refine ⟨E,hE,?_⟩
  intro T hLo hHi hMod hGood S
  let A := originalRight X T γ
  let B := A.filter (fun q => ¬ Squarefree (eightProduct (normalizedTarget T) (leftCofactor T q)))
  let H := c*(X : ℝ)/(1+Real.log (X : ℝ))^8
  have hSize : H ≤ (A.card : ℝ) := hCount T hLo hHi hMod hGood
  have hHalf : (c/2)*(X : ℝ)/(1+Real.log (X : ℝ))^8 = H/2 := by dsimp only [H]; ring
  have hBad : (B.card : ℝ) ≤ H/2 := (hLoss.2 T hLo hHi).trans_eq hHalf
  have hPart : (S.card : ℝ)+(B.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := A)
      (fun q => Squarefree (eightProduct (normalizedTarget T) (leftCofactor T q)))
  refine ⟨by linarith only [hSize,hBad,hPart],?_,?_⟩
  · rw [hHalf]
    linarith only [hSize,hBad,hPart]
  · intro q hq
    exact member_squarefree hLoss.1 hq

#print axioms member_squarefree
#print axioms original_failure_card_le
#print axioms original_squarefree_count

end Chen39FiveNormalizedSquarefree
