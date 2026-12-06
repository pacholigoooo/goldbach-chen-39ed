import Chen39FiveDilatedOriginal
import Chen39FiveDilatedSquareTails

/-! The squarefree full six-term product in the original `4 mod 30` window. -/
namespace Chen39FiveDilatedSquarefree

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.BrunCut
open Chen39FiveDilatedGeometry Chen39FiveDilatedMasks Chen39FiveDilatedOriginal Chen39FiveDilatedSquareTails
open Chen39FiveNormalized (restored)
open scoped Classical BigOperators Topology

open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

def leftCofactor (T q : ℕ) : ℕ := (T-q+2)/5

def rawProduct (T q : ℕ) : ℕ := (T-q)*(T-q+2)*q*(q+2)*(q+6)*(q+8)

noncomputable def squarefreeRight (X T : ℕ) (γ : ℝ) : Finset ℕ :=
  (originalRight X T γ).filter fun q => Squarefree (sevenProduct (targetIndex T) (leftCofactor T q))

theorem member_coordinates {X T q : ℕ} {γ : ℝ} (hq : q ∈ originalRight X T γ) :
    let v := leftCofactor T q
    let s := targetIndex T
    q ≤ T ∧ 0 < v ∧ 0 < s-v ∧ restored v=T-q ∧ rightValue (s-v)=q ∧
      clean false (powerFloor X γ) v ∧ clean true (powerFloor X γ) q := by
  obtain ⟨_,hQ,_,_,hQmod,hV,hCv,_,hCL,hCR⟩ := mem_filter.mp hq
  intro v s
  change T-q+2=5*v at hV
  have hv₀ : 0 < v := hCv.1.pos
  have h₁ : q%5=1 := by omega
  have h₂ : 0 < (q-1)/5 := by omega
  have he : s=v+(q-1)/5 := by dsimp only [s,targetIndex]; omega
  refine ⟨hQ,hv₀,by omega,?_,?_,hCL,hCR⟩
  · unfold restored
    omega
  · unfold rightValue
    omega

private theorem clean_forms {X T q Y : ℕ} {γ : ℝ}
    (hq : q ∈ originalRight X T γ) (hCut : Y ≤ powerFloor X γ) :
    ∀ i, Clean Y (forms (targetIndex T) i (leftCofactor T q)) := by
  obtain ⟨_,_,_,_,hQ,hL,hR⟩ := member_coordinates hq
  intro i p hp
  have hp' : p ∈ (powerFloor X γ).primesLE := Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hp).1.trans hCut,(Nat.mem_primesLE.mp hp).2⟩
  obtain ⟨h₀,h₁,h₂⟩ := hL p hp'
  obtain ⟨h₃,h₄,h₅,h₆⟩ := hR p hp'
  fin_cases i <;> simpa [forms,hQ]

/-- The original six terms have squarefree product, including the single
forced factor of five in `p+2=5v`. -/
theorem member_squarefree {X T q : ℕ} {γ : ℝ} (hCut : 5 ≤ powerFloor X γ)
    (hq : q ∈ squarefreeRight X T γ) : Squarefree (rawProduct T q) := by
  obtain ⟨hMem,hSF⟩ := mem_filter.mp hq
  obtain ⟨_,_,_,hP,hQ,_,_⟩ := member_coordinates hMem
  let v := leftCofactor T q
  let s := targetIndex T
  have hFive : Nat.Prime 5 := by decide
  have hc : (5 : ℕ).Coprime (sevenProduct s v) := by
    unfold sevenProduct
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    exact hFive.coprime_iff_not_dvd.mpr (clean_forms hMem hCut i 5 (Nat.mem_primesLE.mpr ⟨le_rfl,hFive⟩))
  have hSF' := (Nat.squarefree_mul hc).mpr ⟨hFive.squarefree,hSF⟩
  have hvFive : T-q+2=5*v := (mem_filter.mp hMem).2.2.2.2.2.1
  have hDiv : rawProduct T q ∣ 5*sevenProduct s v := by
    refine ⟨v+2,?_⟩
    change restored v=T-q at hP
    change rightValue (s-v)=q at hQ
    simp [sevenProduct,Fin.prod_univ_succ,forms,hP,hQ,rawProduct,hvFive]
    ring
  exact hSF'.squarefree_of_dvd hDiv

theorem original_failure_card_le {X T : ℕ} {γ η : ℝ}
    (hX : 480 ≤ X) (hLo : X+X/2 < T) (hHi : T ≤ 2*X)
    (hη : 0 < η) (hηγ : η ≤ γ) (hLarge : (65 : ℝ) ≤ (X : ℝ)^η) :
    (((originalRight X T γ).filter (fun q => ¬ Squarefree (sevenProduct (targetIndex T) (leftCofactor T q)))).card : ℝ) ≤
      (70+392/η)*(X : ℝ)^(1-η) := by
  let s := targetIndex T
  let W := originalRight X T γ
  let A := W.image (leftCofactor T)
  let B := W.filter (fun q => ¬ Squarefree (sevenProduct s (leftCofactor T q)))
  have hs : 120 ≤ s := by dsimp only [s,targetIndex]; omega
  have hSX : s ≤ X := by dsimp only [s,targetIndex]; omega
  have hCut : powerFloor X η ≤ powerFloor X γ := Nat.floor_le_floor
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) hηγ)
  have hinj : Set.InjOn (leftCofactor T) (W : Set ℕ) := by
    intro q hq r hr he
    obtain ⟨hq',_,_,hQ,_,_,_⟩ := member_coordinates hq
    obtain ⟨hr',_,_,hR,_,_,_⟩ := member_coordinates hr
    change restored (leftCofactor T q)=T-q at hQ
    change restored (leftCofactor T r)=T-r at hR
    rw [he] at hQ
    omega
  have hSub : B.image (leftCofactor T) ⊆ A.filter (fun v => ¬ Squarefree (sevenProduct s v)) := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨hq,hsq⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_image.mpr ⟨q,hq,rfl⟩,hsq⟩
  have hPos (v : ℕ) (hv : v ∈ A) : 0 < v ∧ 0 < s-v := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    exact ⟨(member_coordinates hq).2.1,(member_coordinates hq).2.2.1⟩
  have hF (i : Fin 7) (v : ℕ) (hv : v ∈ A) : 0 < forms s i v ∧ forms s i v ≤ 4*X ∧
      Clean (powerFloor X η) (forms s i v) := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨hQ,hv,hu,hP,hQ',_,_⟩ := member_coordinates hq
    change rightValue (s-leftCofactor T q)=q at hQ'
    have hpB := (mem_Ioc.mp (mem_filter.mp hq).2.2.1)
    have hqB := (mem_Ioc.mp (mem_filter.mp hq).1)
    have hVBound : 5*leftCofactor T q ≤ 2*X+2 := by
      unfold restored at hP
      omega
    have hBounds : 0 < forms s i (leftCofactor T q) ∧ forms s i (leftCofactor T q) ≤ 4*X := by
      fin_cases i <;> simp [forms,hP,hQ'] <;> omega
    exact ⟨hBounds.1,hBounds.2,clean_forms hq hCut i⟩
  have hCard := card_le_card hSub
  rw [card_image_of_injOn (fun _ hq _ hr h => hinj (mem_filter.mp hq).1 (mem_filter.mp hr).1 h)] at hCard
  exact (Nat.cast_le.mpr hCard).trans (failure_card_le hs hSX hη hLarge hPos hF)

private theorem eventual_failure_half {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ X : ℕ in atTop, 5 ≤ powerFloor X γ ∧ ∀ T : ℕ, X+X/2 < T → T ≤ 2*X →
      (((originalRight X T γ).filter (fun q => ¬ Squarefree (sevenProduct (targetIndex T) (leftCofactor T q)))).card : ℝ) ≤
        (c/2)*(X : ℝ)/(1+Real.log (X : ℝ))^7 := by
  let η := min γ 1/2
  let C := 70+392/η
  have hη : 0 < η := half_pos (lt_min hγ zero_lt_one)
  have hηγ : η ≤ γ := (half_le_self (lt_min hγ zero_lt_one).le).trans (min_le_left _ _)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hLog := ChenPrescribedProgressions.log_power_le 7 hη (show 0 < c/(256*C) by positivity)
  have hGrow := ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 65
  have hLog₁ := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [hLog,hGrow,hLog₁,eventually_ge_atTop (480 : ℕ)] with X hLog hGrow hLog₁ hX
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX₁ : 1 ≤ (X : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hLarge : (65 : ℝ) ≤ (X : ℝ)^η := hGrow
  have hL : 1 ≤ Real.log (X : ℝ) := hLog₁
  have hLpos : 0 < 1+Real.log (X : ℝ) := by linarith only [hL]
  refine ⟨Nat.le_floor ((by norm_num : (5 : ℝ) ≤ 65).trans
    (hLarge.trans (Real.rpow_le_rpow_of_exponent_le hX₁ hηγ))),?_⟩
  intro T hLo hHi
  have hDen : (1+Real.log (X : ℝ))^7 ≤ ((c/2)/C)*(X : ℝ)^η := calc
    _ ≤ (2*Real.log (X : ℝ))^7 := pow_le_pow_left₀ hLpos.le (by linarith only [hL]) 7
    _ ≤ 2^7*(c/(256*C)*(X : ℝ)^η) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hLog (by norm_num)
    _ = _ := by field_simp [hC.ne']; norm_num
  apply (original_failure_card_le hX hLo hHi hη hηγ hLarge).trans
  apply (le_div_iff₀ (pow_pos hLpos 7)).mpr
  calc
    C*(X : ℝ)^(1-η)*(1+Real.log (X : ℝ))^7 ≤ C*(X : ℝ)^(1-η)*(((c/2)/C)*(X : ℝ)^η) :=
      mul_le_mul_of_nonneg_left hDen (by positivity)
    _ = (c/2)*((X : ℝ)^(1-η)*(X : ℝ)^η) := by field_simp [hC.ne']
    _ = _ := by rw [← Real.rpow_add hXpos,sub_add_cancel,Real.rpow_one]

/-- At least half the same-pair original-window witnesses remain after
requiring the whole raw six-term product to be squarefree. -/
theorem original_squarefree_count :
    ∃ (c γ ρ : ℝ), 0 < c ∧ 0 < γ ∧ 0 < ρ ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
        ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30=4 → T ∉ E →
          let S := squarefreeRight X T γ
          ((originalRight X T γ).card : ℝ)/2 ≤ (S.card : ℝ) ∧
          (c/2)*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤ (S.card : ℝ) ∧
          ∀ q ∈ S, Squarefree (rawProduct T q) := by
  obtain ⟨c,γ,ρ,hc,hγ,hρ,hCount⟩ := original_double_chen_count
  refine ⟨c,γ,ρ,hc,hγ,hρ,?_⟩
  filter_upwards [hCount,eventual_failure_half hc hγ] with X hCount hLoss
  obtain ⟨E,hE,hCount⟩ := hCount
  refine ⟨E,hE,?_⟩
  intro T hLo hHi hMod hGood S
  let A := originalRight X T γ
  let B := A.filter (fun q => ¬ Squarefree (sevenProduct (targetIndex T) (leftCofactor T q)))
  let H := c*(X : ℝ)/(1+Real.log (X : ℝ))^7
  have hSize : H ≤ (A.card : ℝ) := hCount T hLo hHi hMod hGood
  have hHalf : (c/2)*(X : ℝ)/(1+Real.log (X : ℝ))^7=H/2 := by dsimp only [H]; ring
  have hBad : (B.card : ℝ) ≤ H/2 := (hLoss.2 T hLo hHi).trans_eq hHalf
  have hPart : (S.card : ℝ)+(B.card : ℝ)=(A.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := A)
      (fun q => Squarefree (sevenProduct (targetIndex T) (leftCofactor T q)))
  refine ⟨by linarith only [hSize,hBad,hPart],?_,?_⟩
  · rw [hHalf]
    linarith only [hSize,hBad,hPart]
  · intro q hq
    exact member_squarefree hLoss.1 hq

#print axioms member_squarefree
#print axioms original_failure_card_le
#print axioms original_squarefree_count

end Chen39FiveDilatedSquarefree
