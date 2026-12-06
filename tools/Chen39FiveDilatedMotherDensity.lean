import Chen39FiveDilatedMotherTransfer
import Chen39FiveDilatedSquarefree

/-! A fixed-power stock estimate supplies the scale required by the right model. -/

namespace Chen39FiveDilatedMotherDensity

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel ChenSquareSample.BrunCut
open Chen39FiveDilatedGeometry Chen39FiveDilatedMoment Chen39FiveDilatedMasks Chen39FiveDilatedScale
open Chen39FiveDilatedBox Chen39FiveDilatedLeftSupply Chen39FiveDilatedMotherTransfer
open Chen39FiveDilatedSquarefree
open Chen39FiveDilatedSquareTails (sevenProduct)
open QuantRowsToJoint39ExplicitFourier QuantRowsToJoint39Assembly
open scoped Classical BigOperators Topology

open private Chen39FiveDilatedSquarefree.eventual_failure_half from Chen39FiveDilatedSquarefree

noncomputable def stockRow (N S a Z : ℕ) (P : ℕ → Prop) : Finset ℕ :=
  (rowLine N S 210 ((S+210-a)%210) a).filter fun v =>
    IsChen v ∧ P v ∧ ∀ p ∈ Z.primesLE, (v : ZMod p) ∉ roots S p

/-- This is the fixed small-prime cutoff statement for the actual seven-form stock. -/
def ActualStockSupply (P : ℕ → Prop) : Prop :=
  ∃ β c : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S a : ℕ, 5*N ≤ 2*S → 2*S ≤ 7*N → S%6=1 → a<210 → wheelOk (5*S+1) a →
      let Z := powerFloor (2*N+3) β
      c*(N : ℝ)*density (roots S) Z ≤ ((stockRow N S a Z P).card : ℝ)

theorem stock_subset_seed {N S a Z w Y : ℕ} {P : ℕ → Prop} (hS : S%6=1) (ha : wheelOk (5*S+1) a)
    (hYw : Y≤w) (hwZ : w≤Z) : stockRow N S a Z P ⊆ seedRow N S a ((S+210-a)%210) Y w P := by
  intro v hv
  obtain ⟨hv,hCv,hP,hZ⟩ := mem_filter.mp hv
  obtain ⟨hvS,hvI,_,hW⟩ := certified_row ha hv
  have hv₀ := (Nat.zero_le N).trans_lt (mem_Ioc.mp hvI).1
  have hC := clean_of_forms (S := S) (v := v) (Y := Z) (fun p hp i =>
    clean_at_all_primes hS hv₀ hvS hW hZ p
      (Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (le_max_left Z 7),Nat.prime_of_mem_primesLE hp⟩) i)
  exact mem_filter.mpr ⟨hv,hCv,hP,clean_mono (hYw.trans hwZ) hC.1,clean_mono hwZ hC.2⟩

private theorem cutoff_order {N Q : ℕ} {β : ℝ} (hN : 1≤N) (hQ : 1≤Q) (hβ : 4*rankAlpha Q ≤ β) :
    smallCut (3*long N) Q ≤ powerFloor (2*N+3) β := by
  have hA : 0 < rankAlpha Q := by unfold rankAlpha; positivity
  have hX : (1 : ℝ) ≤ ((2*N+3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2*N+3 by omega)
  have hB : ((3*long N : ℕ) : ℝ) ≤ (((2*N+3 : ℕ):ℝ)^2) := by
    unfold long
    push_cast
    have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    nlinarith only [hN',sq_nonneg ((N : ℝ)-1)]
  apply Nat.floor_mono
  calc
    _ ≤ (((2*N+3 : ℕ) : ℝ)^2)^(2*rankAlpha Q) := Real.rpow_le_rpow (by positivity) hB (by positivity)
    _ = ((2*N+3 : ℕ) : ℝ)^(4*rankAlpha Q) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg (2*N+3))]
      push_cast
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX hβ

private theorem cutoff_log_ratio {N Q : ℕ} {β : ℝ} (hN : 1≤N) (hQ : 1≤Q) (hβ : β≤1)
    (hL : 1 ≤ Real.log ((3*long N : ℕ) : ℝ)) :
    (1+Real.log ((powerFloor (2*N+3) β : ℝ)+1))/(1+Real.log ((smallCut (3*long N) Q : ℝ)+1)) ≤
      2/rankAlpha Q := by
  let B := 3*long N
  let Z := powerFloor (2*N+3) β
  let w := smallCut B Q
  let L := Real.log (B : ℝ)
  let a := rankAlpha Q
  have hB : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1≤B by dsimp only [B,long]; omega)
  have hA : 0 < a := by unfold a rankAlpha; positivity
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hP : 0 < (2*a)*L := by positivity
  have hZ : (Z : ℝ) ≤ B := calc
    _ ≤ ((2*N+3 : ℕ) : ℝ)^β := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    _ ≤ ((2*N+3 : ℕ) : ℝ)^1 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤2*N+3 by omega)) hβ
    _ = ((2*N+3 : ℕ) : ℝ) := Real.rpow_one _
    _ ≤ _ := by exact_mod_cast (show 2*N+3≤B by dsimp only [B,long]; omega)
  have hW : (2*a)*L ≤ Real.log ((w : ℝ)+1) := by
    change (2*a)*Real.log (B : ℝ) ≤ _
    rw [← Real.log_rpow (zero_lt_one.trans_le hB)]
    exact Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans_le hB) _) (Nat.lt_floor_add_one _).le
  have hTop : 1+Real.log ((Z : ℝ)+1) ≤ 3*L := by
    have hh := Real.log_le_log (show 0 < (Z : ℝ)+1 by positivity) (show (Z : ℝ)+1≤2*B by linarith only [hZ,hB])
    rw [Real.log_mul (by norm_num : (2 : ℝ)≠0) (zero_lt_one.trans_le hB).ne'] at hh
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    change 1≤L at hL
    change _ ≤ Real.log 2 + L at hh
    linarith only [hh,h₂,hL]
  have hBot : (2*a)*L ≤ 1+Real.log ((w : ℝ)+1) := by linarith only [hW]
  have hBot₀ := hP.trans_le hBot
  exact (div_le_div_of_nonneg_right hTop hBot₀.le).trans
    ((div_le_div_of_nonneg_left (by positivity : 0≤3*L) hP hBot).trans (by
      apply (div_le_div_iff₀ hP hA).mpr
      nlinarith only [mul_nonneg hA.le hL₀.le]))

set_option maxHeartbeats 1800000 in
theorem polynomial_of_actual (P : ℕ → Prop) (hP : ActualStockSupply P) : PolynomialSeed P := by
  obtain ⟨β,c,hβ,hβ₁,hc,hStock⟩ := hP
  obtain ⟨C,hC,hDensity⟩ := ChenEightDensity39.density_cut_of_radius 7
  obtain ⟨K,hK,hBand⟩ := prime_product_band
  let M := C*(2*K)^7
  have hK₀ := zero_lt_one.trans_le hK
  have hM : 0 < M := by dsimp only [M]; positivity
  have hRank := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4/β)
  have hBInf : Tendsto (fun N : ℕ => 3*long N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with N hN
    dsimp only [long]
    omega
  have hLog := (Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hBInf)).eventually_ge_atTop 1
  refine ⟨c/M,by positivity,?_⟩
  filter_upwards [hRank,eventually_ge_atTop (1 : ℕ)] with Q hRank hQ
  let a₀ := rankAlpha Q
  have hQ₁ : (1 : ℝ) ≤ Q := Nat.one_le_cast.mpr hQ
  have hA : 0 < a₀ := by unfold a₀ rankAlpha; positivity
  have hAβ : 4*a₀ ≤ β := by
    change 4*(1/(Q : ℝ)^3) ≤ β
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < (Q : ℝ)^3)).mpr
    have h₁ : 4 ≤ (Q : ℝ)*β := (div_le_iff₀ hβ).mp hRank
    exact h₁.trans ((mul_le_mul_of_nonneg_right (le_self_pow₀ hQ₁ (by decide : (3 : ℕ) ≠ 0)) hβ.le).trans_eq
      (mul_comm _ _))
  filter_upwards [hStock,hLog,eventually_ge_atTop (1 : ℕ)] with N hStock hLog hN
  intro S a Y hS₁ hS₂ hS ha hWheel w hY
  let Z := powerFloor (2*N+3) β
  let V := density (roots S) Z
  have hwZ : w ≤ Z := cutoff_order hN hQ hAβ
  have hV : 0 ≤ V := (ChenEightDensity39.density_pos _ _ fun p hp => (roots_local S p hp).2).le
  have hPr : 0 ≤ primeProduct (Z.primesLE \ w.primesLE) := zero_le_one.trans
    (product_one_le _ fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1)
  have hPr' : primeProduct (Z.primesLE \ w.primesLE) ≤ 2*K/a₀ := calc
    _ ≤ K*((1+Real.log ((Z : ℝ)+1))/(1+Real.log ((w : ℝ)+1))) := by
      rw [← mul_div_assoc]
      exact hBand Z w hwZ
    _ ≤ K*(2/a₀) := mul_le_mul_of_nonneg_left (cutoff_log_ratio hN hQ hβ₁ hLog) hK₀.le
    _ = _ := by ring
  have hDen : density (roots S) w ≤ M*V/a₀^7 :=
    (hDensity (roots S) w Z hwZ (roots_local S)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPr hPr' 7) (by positivity : 0≤C*V)).trans_eq
        (by dsimp only [M]; rw [div_pow]; ring))
  have hScale : a₀^7*density (roots S) w ≤ M*V := by
    exact (mul_comm _ _).le.trans ((le_div_iff₀ (pow_pos hA 7)).mp hDen)
  have hstock := hStock S a hS₁ hS₂ hS ha hWheel
  calc
    _ = (c/M*(N : ℝ))*(a₀^7*density (roots S) w) := by dsimp only [a₀]; ring
    _ ≤ (c/M*(N : ℝ))*(M*V) := mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = c*(N : ℝ)*V := by field_simp [hM.ne']
    _ ≤ _ := hstock.trans (Nat.cast_le.mpr (card_le_card (stock_subset_seed hS hWheel hY hwZ)))

theorem original_of_actual (P : ℕ → Prop) (hP : ActualStockSupply P) :
    ∃ (c γ ρ : ℝ), 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
        ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30=4 → T∉E →
          c*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤
            (((Chen39FiveDilatedOriginal.originalRight X T γ).filter (fun q => P ((T-q+2)/5))).card : ℝ) :=
  original_of_seed P (polynomial_of_actual P hP)

theorem original_squarefree_of_actual (P : ℕ → Prop) (hP : ActualStockSupply P) :
    ∃ (c γ ρ : ℝ), 0 < c ∧ 0 < γ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ X : ℕ in atTop, ∃ E : Finset ℕ, (E.card : ℝ) ≤ 210^2*(X : ℝ)^(1-ρ) ∧
        ∀ T : ℕ, X+X/2 < T → T ≤ 2*X → T%30=4 → T∉E →
          let U := (squarefreeRight X T γ).filter (fun q => P (leftCofactor T q))
          c*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤ (U.card : ℝ) ∧
            ∀ q ∈ U, Squarefree (rawProduct T q) := by
  obtain ⟨c,γ,ρ,hc,hγ,hρ,hρ₁,hCount⟩ := original_of_actual P hP
  refine ⟨c/2,γ,ρ,by positivity,hγ,hρ,hρ₁,?_⟩
  filter_upwards [hCount,Chen39FiveDilatedSquarefree.eventual_failure_half hc hγ] with X hCount hSq
  obtain ⟨E,hE,hCounts⟩ := hCount
  refine ⟨E,hE,?_⟩
  intro T hLo hHi h6 hGood U
  let A := Chen39FiveDilatedOriginal.originalRight X T γ
  let F := A.filter (fun q => P (leftCofactor T q))
  let sf (q : ℕ) := Squarefree (sevenProduct (targetIndex T) (leftCofactor T q))
  have hE : U = F.filter sf := by
    ext q
    simp only [U,F,A,squarefreeRight,sf,mem_filter]
    tauto
  have hLoss : ((F.filter (fun q => ¬sf q)).card : ℝ) ≤ (c/2)*(X : ℝ)/(1+Real.log (X : ℝ))^7 := by
    have hsub : F.filter (fun q => ¬sf q) ⊆ A.filter (fun q => ¬sf q) := by
      intro q hq
      obtain ⟨hq,hn⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨(mem_filter.mp hq).1,hn⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hSq.2 T hLo hHi)
  have hPart : (U.card : ℝ)+((F.filter (fun q => ¬sf q)).card : ℝ)=F.card := by
    rw [hE]
    exact_mod_cast card_filter_add_card_filter_not (s := F) sf
  have hMain : c*(X : ℝ)/(1+Real.log (X : ℝ))^7 ≤ F.card := hCounts T hLo hHi h6 hGood
  refine ⟨?_,?_⟩
  · have he : (c/2)*(X : ℝ)/(1+Real.log (X : ℝ))^7 =
        (c*(X : ℝ)/(1+Real.log (X : ℝ))^7)/2 := by ring
    rw [he] at hLoss ⊢
    linarith only [hMain,hPart,hLoss]
  · intro q hq
    exact member_squarefree hSq.1 (mem_filter.mp hq).1

#print axioms stock_subset_seed
#print axioms polynomial_of_actual
#print axioms original_of_actual
#print axioms original_squarefree_of_actual

end Chen39FiveDilatedMotherDensity
