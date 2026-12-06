import Chen39FiveNormalizedFinal

/-! Restoring the physical original-window pair and its two prime cofactors. -/
namespace Chen39FiveNormalizedOriginal

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open ChenSquareSample.WindowModel ChenSquareSample.ChenMinor
open Chen39FiveNormalized Chen39FiveNormalizedMask Chen39FiveNormalizedBox
open scoped Classical BigOperators Topology

open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

noncomputable def originalRight (X T : ℕ) (γ : ℝ) : Finset ℕ :=
  let N₀ := 3*X/5
  let Y := powerFloor X γ
  (Ioc N₀ (2*N₀)).filter fun q =>
    let p := T-q
    let u := (q+2)/5
    let v := (p+2)/5
    q ≤ T ∧ p ∈ Ioc N₀ (2*N₀) ∧ p%30 = 23 ∧ q%30 = 23 ∧
      p+2 = 5*v ∧ q+2 = 5*u ∧ IsChen v ∧ IsChen u ∧
      branchClean false Y v ∧ branchClean true Y u

private theorem branch_mono {right : Bool} {n y z : ℕ} (h : y ≤ z) (hc : branchClean right z n) :
    branchClean right y n := by
  intro p hp
  obtain ⟨hL,hP⟩ := Nat.mem_primesLE.mp hp
  exact hc p (Nat.mem_primesLE.mpr ⟨hL.trans h,hP⟩)

private theorem branch_mod_six {r : Bool} {Y n : ℕ} (hY : 3 ≤ Y) (h : branchClean r Y n) : n%6 = 5 := by
  have h₂ := (h 2 (Nat.mem_primesLE.mpr ⟨by omega,by decide⟩)).1
  have h₃ := (h 3 (Nat.mem_primesLE.mpr ⟨hY,by decide⟩)).1
  have h₃₂ := (h 3 (Nat.mem_primesLE.mpr ⟨hY,by decide⟩)).2.1
  simp only [Nat.dvd_iff_mod_eq_zero] at h₂ h₃ h₃₂
  rw [← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 6)] at h₂
  have h3eq := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 6)
  rw [← h3eq] at h₃
  have he : (n+2)%3 = ((n%6)+2)%3 := by
    rw [Nat.add_mod n 2 3,Nat.add_mod (n%6) 2 3,h3eq]
  rw [he] at h₃₂
  have hr := Nat.mod_lt n (by decide : 0 < 6)
  generalize n%6 = k at h₂ h₃ h₃₂ hr ⊢
  interval_cases k <;> omega

/-- Each member gives genuine prime cofactors and exactly two prime factors,
with multiplicity, in each of the original adjacent shifts. -/
theorem member_semiprimes {X T q : ℕ} {γ : ℝ} (hq : q ∈ originalRight X T γ) :
    let p := T-q
    p+q = T ∧ p%30 = 23 ∧ q%30 = 23 ∧
      (p+2).primeFactorsList.length = 2 ∧ (q+2).primeFactorsList.length = 2 := by
  obtain ⟨_,hQ,hp,hPmod,hQmod,hV,hU,hCv,hCu,_,_⟩ := mem_filter.mp hq
  have hpFive (l : ℕ) (hl : l.Prime) : (5*l).primeFactorsList.length = 2 := by
    have hperm := (Nat.perm_primeFactorsList_mul (a := 5) (by decide) hl.ne_zero).length_eq
    simpa only [Nat.primeFactorsList_prime (by decide : Nat.Prime 5),Nat.primeFactorsList_prime hl,
      List.cons_append,List.nil_append,List.length_cons,List.length_nil] using hperm
  refine ⟨by omega,hPmod,hQmod,?_,?_⟩
  · rw [hV]
    exact hpFive _ hCv.1
  · rw [hU]
    exact hpFive _ hCu.1

private theorem restored_count {X T Y : ℕ} {γ : ℝ} (hT : T%30 = 16)
    (hY : powerFloor X γ ≤ Y) (hY₃ : 3 ≤ Y) :
    let N₀ := 3*X/5
    let N := N₀/5
    let s := normalizedTarget T
    ((witnesses N s Y).card : ℝ)-2 ≤ ((originalRight X T γ).card : ℝ) := by
  intro N₀ N s
  let A := witnesses N s Y
  let isBoundary (v : ℕ) := v = N+1 ∨ s-v = N+1
  let S := A.filter (fun v => ¬ isBoundary v)
  have hVS (v : ℕ) (hv : v ∈ A) : v ≤ s := by
    have hu := (mem_Ioc.mp (mem_filter.mp hv).2.1).1
    omega
  have hBad : (A.filter isBoundary).card ≤ 2 := boundary_card_le_two A s N hVS
  have hPart : (A.filter isBoundary).card+S.card=A.card := card_filter_add_card_filter_not isBoundary
  let f (v : ℕ) := restored (s-v)
  have hSub : S.image f ⊆ originalRight X T γ := by
    intro q hq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    obtain ⟨hvA,hBad'⟩ := mem_filter.mp hv
    obtain ⟨hvI,huI,hvC,huC,hvCl,huCl⟩ := mem_filter.mp hvA
    have hv₀ := (Nat.zero_le N).trans_lt (mem_Ioc.mp hvI).1
    have hu₀ := (Nat.zero_le N).trans_lt (mem_Ioc.mp huI).1
    have hp := restored_mem_block (N₀ := N₀) hvI (fun h => hBad' (Or.inl h))
    have hq := restored_mem_block (N₀ := N₀) huI (fun h => hBad' (Or.inr h))
    have hAdd := restored_add_target hT (u := s-v) (v := v) hu₀ hv₀ (by have := hVS v hvA; omega)
    have hEqP : T-f v = restored v := by dsimp only [f]; omega
    have hrV : restored v+2 = 5*v := by unfold restored; omega
    have hrU : f v+2 = 5*(s-v) := by unfold f restored; omega
    have hvDiv : (restored v+2)/5=v := by omega
    have huDiv : (f v+2)/5=s-v := by omega
    have h6v := branch_mod_six hY₃ hvCl
    have h6u := branch_mod_six hY₃ huCl
    refine mem_filter.mpr ⟨hq,?_⟩
    dsimp only
    rw [hEqP,hvDiv,huDiv]
    refine ⟨by dsimp only [f]; omega,hp,?_,?_,hrV,hrU,hvC,huC,branch_mono hY hvCl,branch_mono hY huCl⟩
    · unfold restored
      omega
    · dsimp only [f,restored]
      omega
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro v hv u hu h
    have hvA := (mem_filter.mp hv).1
    have huA := (mem_filter.mp hu).1
    have hV := (mem_Ioc.mp (mem_filter.mp hvA).2.1).1
    have hU := (mem_Ioc.mp (mem_filter.mp huA).2.1).1
    dsimp only [f,restored] at h
    omega
  have hCard := card_le_card hSub
  rw [card_image_of_injOn hinj] at hCard
  have hReal : (A.card : ℝ) ≤ ((originalRight X T γ).card : ℝ)+2 := by
    exact_mod_cast (show A.card ≤ (originalRight X T γ).card+2 by omega)
  linarith only [hReal]

private theorem scale_tendsto : Tendsto (fun X : ℕ => (3*X/5)/5) atTop atTop := by
  apply tendsto_atTop.mpr
  intro x
  filter_upwards [eventually_ge_atTop (max 480 (10*x))] with X hX
  omega

/-- For every sufficiently large original scale, outside one power-saving
set of targets in the class 16 mod 30, the original window contains at least
`c X/(1+log X)^8` different right endpoints with two genuine Chen cofactors.
The four restored forms are required to be rough to `X^γ`. -/
theorem original_double_chen_count :
    ∃ (c γ ρ : ℝ), 0 < c ∧ 0 < γ ∧ 0 < ρ ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ,
        (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
        ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30 = 16 → T ∉ E →
          c*(X : ℝ)/(1+Real.log (X : ℝ))^8 ≤ ((originalRight X T γ).card : ℝ) := by
  obtain ⟨c,γ,ρ,hc,hγ,hρ,hρ₁,hCount⟩ := Chen39FiveNormalizedFinal.double_chen_count
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hPower := ((tendsto_rpow_atTop (show 0 < γ/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 3
  have hAbsorb := ChenPrescribedProgressions.log_power_le 8 (show (0 : ℝ) < 1 by norm_num)
    (show 0 < c/(40*256) by positivity)
  refine ⟨c/20,γ/2,ρ,by positivity,by positivity,hρ,?_⟩
  filter_upwards [scale_tendsto.eventually hCount,hLog,hPower,hAbsorb,eventually_ge_atTop (480 : ℕ)] with
    X hCount hLog hPower hAbsorb hX
  change 1 ≤ Real.log (X : ℝ) at hLog
  let N := (3*X/5)/5
  let B := 3*N
  let Y := powerFloor B γ
  let W := 1+Real.log (X : ℝ)
  have hNX : X ≤ 10*N := by dsimp only [N]; omega
  have hBX : B ≤ X := by dsimp only [B,N]; omega
  have hB₀ : 1 < B := by dsimp only [B]; omega
  have hL : 0 < Real.log (B : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hB₀)
  have hW : 0 < W := by dsimp only [W]; linarith only [hLog]
  have hN' : (X : ℝ)/10 ≤ N := (div_le_iff₀ (by norm_num : (0 : ℝ) < 10)).mpr (by
    exact_mod_cast (show X ≤ N*10 by omega))
  have hlogB : Real.log (B : ℝ) ≤ W := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < B)) (Nat.cast_le.mpr hBX)
    dsimp only [W]
    linarith only [h]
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
  have hAbs : W^8 ≤ c*(X : ℝ)/40 := calc
    _ ≤ (2*Real.log (X : ℝ))^8 := pow_le_pow_left₀ hW.le (by dsimp only [W]; linarith only [hLog]) 8
    _ = 256*Real.log (X : ℝ)^8 := by rw [mul_pow]; norm_num
    _ ≤ 256*(c/(40*256)*(X : ℝ)^1) := mul_le_mul_of_nonneg_left hAbsorb (by norm_num)
    _ = _ := by rw [Real.rpow_one]; ring
  have hTwo : (2 : ℝ) ≤ (c/20)*(X : ℝ)/W^8 := (le_div_iff₀ (pow_pos hW 8)).mpr (by linarith only [hAbs])
  obtain ⟨E,hE,hCount⟩ := hCount
  let restore (s : ℕ) := 5*s-4
  refine ⟨E.image restore,?_,?_⟩
  · calc
      _ ≤ (E.card : ℝ) := Nat.cast_le.mpr card_image_le
      _ ≤ 210^2*(N : ℝ)^(1-ρ) := hE
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr (by dsimp only [B] at hBX; omega)) (sub_nonneg.mpr hρ₁))
        (by positivity)
  intro T hLo hHi hT hGood
  let s := normalizedTarget T
  obtain ⟨_,hsLo,hsHi,hs⟩ := normalized_box hX hLo hHi hT
  have hsGood : s ∉ E := by
    intro h
    apply hGood
    have he : restore s = T := by dsimp only [s,restore,normalizedTarget]; omega
    exact mem_image.mpr ⟨s,h,he⟩
  have hA : c*(N : ℝ)/Real.log (B : ℝ)^8 ≤ ((witnesses N s Y).card : ℝ) :=
    hCount s (by dsimp only [s,N] at *; omega) (by dsimp only [s,N] at *; omega) hs hsGood
  have hScale : (c/10)*(X : ℝ)/W^8 ≤ c*(N : ℝ)/Real.log (B : ℝ)^8 := by
    apply div_le_div₀ (by positivity) _ (pow_pos hL 8) (pow_le_pow_left₀ hL.le hlogB 8)
    calc
      _ = c*((X : ℝ)/10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN' hc.le
  have hRestore := restored_count (γ := γ/2) hT hY (hThree.trans hY)
  change ((witnesses N s Y).card : ℝ)-2 ≤ _ at hRestore
  let target := (c/20)*(X : ℝ)/W^8
  have hScale' : 2*target ≤ c*(N : ℝ)/Real.log (B : ℝ)^8 :=
    (show 2*target = (c/10)*(X : ℝ)/W^8 by dsimp only [target]; ring).le.trans hScale
  change 2 ≤ target at hTwo
  change target ≤ _
  linarith only [hA,hScale',hTwo,hRestore]

#print axioms original_double_chen_count
#print axioms member_semiprimes

end Chen39FiveNormalizedOriginal
