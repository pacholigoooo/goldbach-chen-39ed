import Chen39FiveDilatedFinal
import Chen39FiveNormalizedOriginal

/-! Passage from the two affine Chen coordinates to the original right window. -/
namespace Chen39FiveDilatedOriginal

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open Chen39FiveDilatedGeometry Chen39FiveDilatedMasks Chen39FiveDilatedBox
open Chen39FiveNormalized (restored restored_mem_block)
open Chen39FiveDilatedScale (long)
open scoped Classical BigOperators Topology

open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions
open private Chen39FiveNormalizedOriginal.branch_mod_six from Chen39FiveNormalizedOriginal

noncomputable def originalRight (X T : ℕ) (γ : ℝ) : Finset ℕ :=
  let N₀ := 3*X/5
  let Y := powerFloor X γ
  (Ioc N₀ (2*N₀)).filter fun q =>
    let p := T-q
    let v := (p+2)/5
    q ≤ T ∧ p ∈ Ioc N₀ (2*N₀) ∧ p%30=23 ∧ q%30=11 ∧
      p+2=5*v ∧ IsChen v ∧ IsChen q ∧ clean false Y v ∧ clean true Y q

/-- A single member has the original equation and two actual prime factors in
the left adjacent shift. Its right endpoint and left affine cofactor are Chen. -/
theorem member_data {X T q : ℕ} {γ : ℝ} (hq : q ∈ originalRight X T γ) :
    let p := T-q
    let v := (p+2)/5
    p+q=T ∧ q+5*v=T+2 ∧ p%30=23 ∧ q%30=11 ∧
      IsChen v ∧ IsChen q ∧ (p+2).primeFactorsList.length=2 := by
  obtain ⟨_,hQ,_,hPmod,hQmod,hV,hCv,hCq,_,_⟩ := mem_filter.mp hq
  refine ⟨by omega,by omega,hPmod,hQmod,hCv,hCq,?_⟩
  rw [hV]
  have hv := hCv.1
  have hperm := (Nat.perm_primeFactorsList_mul (a := 5) (by decide) hv.ne_zero).length_eq
  simpa only [Nat.primeFactorsList_prime (by decide : Nat.Prime 5),Nat.primeFactorsList_prime hv,
    List.cons_append,List.nil_append,List.length_cons,List.length_nil] using hperm

theorem restored_count_with {X T Y : ℕ} {γ : ℝ} (hT : T%30=4)
    (hY : powerFloor X γ ≤ Y) (hY₃ : 3 ≤ Y) (P : ℕ → ℕ → Prop) :
    let N₀ := 3*X/5
    let N := N₀/5
    let S := targetIndex T
    (((witnesses N S Y).filter (fun v => P v (rightValue (S-v)))).card : ℝ)-2 ≤
      (((originalRight X T γ).filter (fun q => P ((T-q+2)/5) q)).card : ℝ) := by
  intro N₀ N S
  let A := (witnesses N S Y).filter (fun v => P v (rightValue (S-v)))
  let Z := (originalRight X T γ).filter (fun q => P ((T-q+2)/5) q)
  let isBoundary (v : ℕ) := v=N+1 ∨ S-v=2*N
  let F := A.filter (fun v => ¬ isBoundary v)
  have hVS (v : ℕ) (hv : v ∈ A) : v ≤ S := by
    have hu := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hv).1).2.1).1
    omega
  have hBad : (A.filter isBoundary).card ≤ 2 := quotient_boundary_card_le_two A S N hVS
  have hPart : (A.filter isBoundary).card+F.card=A.card := card_filter_add_card_filter_not isBoundary
  let f (v : ℕ) := rightValue (S-v)
  have hSub : F.image f ⊆ Z := by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    obtain ⟨hvA,hBad'⟩ := mem_filter.mp hv
    obtain ⟨hvW,hPMem⟩ := mem_filter.mp hvA
    obtain ⟨hvI,huI,hvC,hqC,hvCl,hqCl⟩ := mem_filter.mp hvW
    have hv₀ := (Nat.zero_le N).trans_lt (mem_Ioc.mp hvI).1
    have hp := restored_mem_block (N₀ := N₀) hvI (fun h => hBad' (Or.inl h))
    have hq := right_value_mem_original (M₀ := N₀) huI (fun h => hBad' (Or.inr h))
    obtain ⟨hAdd,hrV⟩ := restored_sum hT (u := S-v) (v := v) hv₀ (by have := hVS v hvA; omega)
    have hEqP : T-f v = restored v := by dsimp only [f]; omega
    have hvDiv : (restored v+2)/5=v := by omega
    have h6v := Chen39FiveNormalizedOriginal.branch_mod_six (r := false) (n := v) hY₃ (by
      intro p hp
      obtain ⟨h₀,h₁,h₂⟩ := hvCl p hp
      exact ⟨h₀,h₁,h₂,fun h => by contradiction⟩)
    have h6S : S%6=1 := by dsimp only [S,targetIndex]; omega
    have h6u : (S-v)%6=2 := by have := hVS v hvA; omega
    have hBase : f v ∈ originalRight X T γ := by
      refine mem_filter.mpr ⟨hq,?_⟩
      dsimp only
      rw [hEqP,hvDiv]
      refine ⟨by dsimp only [f]; omega,hp,?_,?_,hrV,hvC,hqC,clean_mono hY hvCl,clean_mono hY hqCl⟩
      · unfold restored
        omega
      · dsimp only [f,rightValue]
        omega
    exact mem_filter.mpr ⟨hBase,by rwa [hEqP,hvDiv]⟩
  have hinj : Set.InjOn f (F : Set ℕ) := by
    intro v hv u hu h
    have hvS := hVS v (mem_filter.mp hv).1
    have huS := hVS u (mem_filter.mp hu).1
    dsimp only [f,rightValue] at h
    omega
  have hCard := card_le_card hSub
  rw [card_image_of_injOn hinj] at hCard
  have hReal : (A.card : ℝ) ≤ (Z.card : ℝ)+2 := by
    exact_mod_cast (show A.card ≤ Z.card+2 by omega)
  linarith only [hReal]

theorem restored_count {X T Y : ℕ} {γ : ℝ} (hT : T%30=4)
    (hY : powerFloor X γ ≤ Y) (hY₃ : 3 ≤ Y) :
    let N₀ := 3*X/5
    let N := N₀/5
    let S := targetIndex T
    ((witnesses N S Y).card : ℝ)-2 ≤ ((originalRight X T γ).card : ℝ) := by
  simpa only [Finset.filter_true] using
    (restored_count_with hT hY hY₃ (fun _ _ => True))

private theorem scale_tendsto : Tendsto (fun X : ℕ => (3*X/5)/5) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  filter_upwards [eventually_ge_atTop (max 480 (10*x))] with X hX
  omega

theorem original_count_of_normalized {c γ ρ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hρ₁ : ρ ≤ 1)
    (P : ℕ → ℕ → ℕ → Prop)
    (hCount : ∀ᶠ N : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(N : ℝ)^(1-ρ) ∧
      ∀ S : ℕ, 5*N ≤ 2*S → 2*S ≤ 7*N → S%6=1 → S ∉ E →
        let Y := powerFloor (3*N) γ
        c*(N : ℝ)/Real.log ((3*long N : ℕ) : ℝ)^7 ≤
          (((witnesses N S Y).filter (fun v => P S v (rightValue (S-v)))).card : ℝ)) :
    ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
      ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30=4 → T ∉ E →
        (c/2560)*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤
          (((originalRight X T (γ/2)).filter (fun q => P (targetIndex T) ((T-q+2)/5) q)).card : ℝ) := by
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hPower := ((tendsto_rpow_atTop (show 0 < γ/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3
  have hAbsorb := ChenPrescribedProgressions.log_power_le 7 (show (0 : ℝ) < 1 by norm_num)
    (show 0 < c/(5120*128) by positivity)
  filter_upwards [scale_tendsto.eventually hCount,hLog,hPower,hAbsorb,eventually_ge_atTop (480 : ℕ)] with
    X hCount hLog hPower hAbsorb hX
  change 1 ≤ Real.log (X : ℝ) at hLog
  let N := (3*X/5)/5
  let B := 3*N
  let B' := 3*long N
  let Y := powerFloor B γ
  let W := 1+Real.log (X : ℝ)
  have hNX : X ≤ 10*N := by dsimp only [N]; omega
  have hBX : B' ≤ 2*X := by dsimp only [B',long,N]; omega
  have hB₀ : 1 < B' := by dsimp only [B',long]; omega
  have hL : 0 < Real.log (B' : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hB₀)
  have hW : 0 < W := by dsimp only [W]; linarith only [hLog]
  have hN' : (X : ℝ)/10 ≤ N := (div_le_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr (by
    exact_mod_cast (show X ≤ N*10 by omega))
  have hlogB : Real.log (B' : ℝ) ≤ 2*W := by
    have hBX' : (B' : ℝ) ≤ 2*(X : ℝ) := by exact_mod_cast hBX
    have h := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < B')) hBX'
    rw [Real.log_mul (by norm_num) (by positivity : (X : ℝ)≠0)] at h
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    dsimp only [W]
    linarith only [h,h2,hLog]
  have hSmall : Real.sqrt (X : ℝ) ≤ (B : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    have hB₂ : (3 : ℝ)*((X : ℝ)/10) ≤ B := by
      simpa only [B,Nat.cast_mul,Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hN' (by norm_num : (0 : ℝ) ≤ 3)
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul hB₂ hB₂ (by positivity) (by positivity),
      show (480 : ℝ) ≤ X by exact_mod_cast hX,sq_nonneg ((X : ℝ)-480)]
  have hY : powerFloor X (γ/2) ≤ Y := by
    unfold Y powerFloor
    apply Nat.floor_le_floor
    rw [show γ/2 = (1/2)*γ by ring, Real.rpow_mul (Nat.cast_nonneg X),← Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hSmall hγ.le
  have hThree : 3 ≤ powerFloor X (γ/2) := Nat.le_floor hPower
  have hAbs : W^7 ≤ c*(X : ℝ)/5120 := calc
    _ ≤ (2*Real.log (X : ℝ))^7 := pow_le_pow_left₀ hW.le (by dsimp only [W]; linarith only [hLog]) 7
    _ = 128*Real.log (X : ℝ)^7 := by rw [mul_pow]; norm_num
    _ ≤ 128*(c/(5120*128)*(X : ℝ)^1) := mul_le_mul_of_nonneg_left hAbsorb (by norm_num)
    _ = _ := by rw [Real.rpow_one]; ring
  have hTwo : (2 : ℝ) ≤ (c/2560)*(X : ℝ)/W^7 := (le_div_iff₀ (pow_pos hW 7)).mpr (by linarith only [hAbs])
  obtain ⟨E,hE,hCount⟩ := hCount
  let recover (S : ℕ) := 5*S-1
  refine ⟨E.image recover,?_,?_⟩
  · calc
      _ ≤ (E.card : ℝ) := Nat.cast_le.mpr card_image_le
      _ ≤ 210^2*(N : ℝ)^(1-ρ) := hE
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr (by dsimp only [N]; omega)) (sub_nonneg.mpr hρ₁))
        (by positivity)
  intro T hLo hHi hT hGood
  let S := targetIndex T
  obtain ⟨hSL,hSU,hS,hAff⟩ := quotient_box hX hLo hHi hT
  have hSGood : S ∉ E := by
    intro h
    apply hGood
    have he : recover S=T := by dsimp only [S,recover]; omega
    exact mem_image.mpr ⟨S,h,he⟩
  have hA : c*(N : ℝ)/Real.log (B' : ℝ)^7 ≤
      (((witnesses N S Y).filter (fun v => P S v (rightValue (S-v)))).card : ℝ) := hCount S hSL hSU hS hSGood
  have hScale : (c/1280)*(X : ℝ)/W^7 ≤ c*(N : ℝ)/Real.log (B' : ℝ)^7 := by
    calc
      _ = (c*((X : ℝ)/10))/(2*W)^7 := by rw [mul_pow]; ring_nf
      _ ≤ _ := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hN' hc.le)
        (pow_pos hL 7) (pow_le_pow_left₀ hL.le hlogB 7)
  have hRestore := restored_count_with (γ := γ/2) hT hY (hThree.trans hY) (P S)
  change (((witnesses N S Y).filter (fun v => P S v (rightValue (S-v)))).card : ℝ)-2 ≤ _ at hRestore
  let target := (c/2560)*(X : ℝ)/W^7
  have hScale' : 2*target ≤ c*(N : ℝ)/Real.log (B' : ℝ)^7 :=
    (show 2*target = (c/1280)*(X : ℝ)/W^7 by dsimp only [target]; ring).le.trans hScale
  change 2 ≤ target at hTwo
  change target ≤ _
  linarith only [hA,hScale',hTwo,hRestore]

/-- At every sufficiently large scale, outside one power-saving set of
targets in the class 4 mod 30, the original window contains at least
`c X/(1+log X)^7` distinct right endpoints with Chen `q` and `(p+2)/5`.
All seven forms in the two actual masks are rough to `X^γ`. -/
theorem original_double_chen_count :
    ∃ (c γ ρ : ℝ), 0 < c ∧ 0 < γ ∧ 0 < ρ ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
        ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30=4 → T ∉ E →
          c*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤ ((originalRight X T γ).card : ℝ) := by
  obtain ⟨c,γ,ρ,_,hc,hγ,hρ,hρ₁,hCount⟩ := Chen39FiveDilatedFinal.double_count
  refine ⟨c/2560,γ/2,ρ,by positivity,by positivity,hρ,?_⟩
  have hout := original_count_of_normalized hc hγ hρ₁ (fun _ _ _ => True) (by
    filter_upwards [hCount] with N hCount
    obtain ⟨E,hE,hCount⟩ := hCount
    exact ⟨E,hE,fun S hLo hHi hMod hG => by simpa only [Finset.filter_true] using (hCount S hLo hHi hMod hG).2⟩)
  simpa only [Finset.filter_true] using hout

#print axioms original_double_chen_count
#print axioms member_data

end Chen39FiveDilatedOriginal
