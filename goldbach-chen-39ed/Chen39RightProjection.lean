import QuantRowsToJoint39Squarefree
import Chen39NextPositiveSieve

/-! Project the same genuine representations to their distinct right endpoints.
The upper sieve on the two left forms saves two powers of the logarithm. -/

namespace Chen39RightProjection

open Filter Finset ChenSquareSample ChenSquareSample.BrunCut
open QuantRowsToJoint39Assembly QuantRowsToJoint39Squarefree
open scoped Classical Topology

open private Chen39NextPositive.twinRoots Chen39NextPositive.twin_density_le
  Chen39NextPositive.clean_pair_card_le from Chen39NextPositiveSieve
open private ChenPrescribedProgressions.log_power_le from
  Conjectures.Goldbach.ChenPrescribedProgressions

def targets (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 6 = 4

noncomputable def projections (X : ℕ) (γ : ℝ) : Finset ℕ :=
  (targets X).biUnion fun n => squarefreeFixedPowerRight X n γ

noncomputable def leftPool (X : ℕ) (γ : ℝ) : Finset ℕ :=
  let N := 3 * X / 5
  let w := ⌊(X : ℝ) ^ γ⌋₊
  (Ioc N (2 * N)).filter fun p => Clean w p ∧ Clean w (p + 2)

private theorem targets_card {X : ℕ} (hX : 240 ≤ X) : X / 24 ≤ (targets X).card := by
  let f (i : ℕ) := 6 * ((X + X / 2) / 6 + 1 + i) + 4
  rw [← card_range (X / 24)]
  apply card_le_card_of_injOn f
  · intro i hi
    have hi' := mem_range.mp hi
    apply mem_filter.mpr
    dsimp only [f]
    exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i _ j _ hij
    dsimp only [f] at hij
    omega

private theorem capacity (X : ℕ) (γ : ℝ) (G : Finset ℕ) (hG : G ⊆ targets X) :
    (∑ n ∈ G, (squarefreeFixedPowerRight X n γ).card) ≤
      (leftPool X γ).card * (projections X γ).card := by
  let f (a : (n : ℕ) × ℕ) := (a.1 - a.2, a.2)
  rw [← card_sigma, ← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨n, q⟩ h
    obtain ⟨hn, hq⟩ := mem_sigma.mp h
    obtain ⟨_, hp, _, _, _, _, hp₁, hp₂, _⟩ :=
      mem_filter.mp (show q ∈ fixedPowerRight X n γ from (mem_filter.mp hq).1)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hp, hp₁, hp₂⟩, mem_biUnion.mpr ⟨n, hG hn, hq⟩⟩
  · rintro ⟨n, q⟩ h ⟨m, r⟩ h' he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    change q = r at he₂
    subst r
    change n - q = m - q at he₁
    have hn := (mem_Ioc.mp (mem_filter.mp
      (show q ∈ fixedPowerRight X n γ from (mem_filter.mp (mem_sigma.mp h).2).1)).2.1).1
    have hm := (mem_Ioc.mp (mem_filter.mp
      (show q ∈ fixedPowerRight X m γ from (mem_filter.mp (mem_sigma.mp h').2).1)).2.1).1
    have hnm : n = m := by omega
    subst m
    rfl

private theorem left_upper {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((leftPool X γ).card : ℝ) * (1 + Real.log X) ^ 2 ≤ C * X := by
  let e : ℝ := min γ (1 / 8192)
  have he : 0 < e := lt_min hγ (by norm_num)
  have he' : e ≤ 1 / 8192 := min_le_right .. 
  refine ⟨64 / e ^ 2 + 4, by positivity, ?_⟩
  have hR := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    ((tendsto_rpow_atTop he).comp hR).eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop 1,
    ChenPrescribedProgressions.log_power_le 2 (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1)] with X hX hW hLog hSmall
  let N := 3 * X / 5
  let w := ⌊(X : ℝ) ^ e⌋₊
  let L := Real.log (X : ℝ)
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hx' := zero_lt_one.trans_le hx
  have hL : 1 ≤ L := hLog
  have hw : 2 ≤ w := Nat.le_floor hW
  have hwy : w ≤ ⌊(X : ℝ) ^ γ⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx (min_le_left ..))
  have hleft : leftPool X γ ⊆ (Ioc N (2 * N)).filter (fun p => Clean w p ∧ Clean w (p + 2)) := by
    intro p hp
    obtain ⟨hI, hp₁, hp₂⟩ := mem_filter.mp hp
    have hSub : w.primesLE ⊆ (⌊(X : ℝ) ^ γ⌋₊).primesLE := by
      intro r hr
      exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hr).1.trans hwy, Nat.prime_of_mem_primesLE hr⟩
    exact mem_filter.mpr ⟨hI, fun r hr => hp₁ r (hSub hr), fun r hr => hp₂ r (hSub hr)⟩
  have hS := (Nat.cast_le.mpr (card_le_card hleft) : ((leftPool X γ).card : ℝ) ≤ _).trans
    (Chen39NextPositive.clean_pair_card_le N w hw)
  have hLogW : e * L ≤ Real.log ((w : ℝ) + 1) := by
    rw [← Real.log_rpow hx']
    exact Real.log_le_log (Real.rpow_pos_of_pos hx' _) (Nat.lt_floor_add_one _).le
  have hDen := (Chen39NextPositive.twin_density_le w hw).trans
    (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (mul_pos he (by linarith only [hL])))
      (pow_le_pow_left₀ (by positivity : 0 ≤ e * L) hLogW 2))
  have hErr : ((w : ℝ) ^ 1040) ^ 2 ≤ (X : ℝ) ^ (1/2 : ℝ) := by
    rw [← pow_mul]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg w) (Nat.floor_le (by positivity)) _).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith only [he']
  have hLo : (1 + L) ^ 2 ≤ 4 * L ^ 2 := calc
    _ ≤ (2 * L)^2 := pow_le_pow_left₀ (by linarith only [hL]) (by linarith only [hL]) 2
    _ = _ := by ring
  have hN : (N : ℝ) ≤ X := Nat.cast_le.mpr (by dsimp only [N]; omega)
  have hMain : 4 * ((N : ℝ) + 1) * (2 / (e * L) ^ 2) * (1 + L) ^ 2 ≤
      (64 / e ^ 2) * X := by
    calc
      _ ≤ 4 * (2 * (X : ℝ)) * (2 / (e * L) ^ 2) * (4 * L ^ 2) := by
        gcongr
        linarith only [hN, hx]
      _ = _ := by field_simp [he.ne', (show L ≠ 0 by linarith only [hL])]; ring
  have hHalf : (X : ℝ) ^ (1/2:ℝ) * (X : ℝ) ^ (1/2:ℝ) = X := by
    rw [← Real.rpow_add hx']; norm_num
  have hErr' : ((w : ℝ) ^ 1040) ^ 2 * (1 + L) ^ 2 ≤ 4 * X := calc
    _ ≤ (X : ℝ) ^ (1/2:ℝ) * (4 * (X : ℝ) ^ (1/2:ℝ)) := by
      apply mul_le_mul hErr (hLo.trans ?_) (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (by simpa [L] using hSmall) (by norm_num)
    _ = _ := by linarith only [hHalf]
  have hMajor : ((leftPool X γ).card : ℝ) ≤ 4 * ((N : ℝ) + 1) *
      (2 / (e * L)^2) + ((w : ℝ)^1040)^2 := by
    apply hS.trans
    exact add_le_add (mul_le_mul_of_nonneg_left hDen
      (by positivity : 0 ≤ 4 * ((N : ℝ) + 1))) (le_refl _)
  have hTot := mul_le_mul_of_nonneg_right hMajor (sq_nonneg (1+L))
  change ((leftPool X γ).card : ℝ) * (1+L)^2 ≤ _
  linarith only [hTot, hMain, hErr']

/-- Each projected integer belongs to an actual squarefree representation in
the original window, even when other targets share that endpoint. -/
theorem mem_projections {X q : ℕ} {γ : ℝ} (hq : q ∈ projections X γ) :
    ∃ n ∈ targets X, q ∈ fixedPowerRight X n γ ∧
      Squarefree (ChenNearRightProductSquarefree.fullProduct n q) := by
  obtain ⟨n, hn, hq⟩ := mem_biUnion.mp hq
  exact ⟨n, hn, (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩

/-- In each sufficiently large physical block, there are at least
c X/(1+log X)^4 distinct actual right endpoints subject to all the
fixed-power and squarefree restrictions. -/
theorem distinct_right_supply :
    ∃ γ k : ℝ, 0 < γ ∧ 0 < k ∧ ∀ᶠ X : ℕ in atTop,
      k * (X : ℝ) / (1 + Real.log X)^4 ≤ ((projections X γ).card : ℝ) := by
  obtain ⟨c, γ, ρ, K, hc, hγ, hρ, _, hCount⟩ := fixed_power_joint_squarefree_count
  obtain ⟨C, hC, hUpper⟩ := left_upper hγ
  have hPow := ((tendsto_rpow_atTop hρ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (200 * (1050:ℝ)^2)
  refine ⟨γ, c / (128 * C), hγ, by positivity, ?_⟩
  filter_upwards [hPow, hCount, hUpper, eventually_ge_atTop (480 : ℕ)]
    with X hPow hCount hUp hX
  obtain ⟨E, hE, h⟩ := hCount
  let G := targets X \ E
  have hGX : G ⊆ targets X := sdiff_subset
  have hx : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hL : 0 < 1 + Real.log (X : ℝ) := by linarith only [Real.log_natCast_nonneg X]
  have hEP : (E.card : ℝ) ≤ (X : ℝ) / 200 := by
    refine hE.trans ?_
    rw [Real.rpow_sub hx, Real.rpow_one]
    calc
      _ = ((X : ℝ) / 200) * ((200 * (1050:ℝ)^2) / (X : ℝ)^ρ) := by ring
      _ ≤ ((X : ℝ) / 200) * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (Real.rpow_pos_of_pos hx _)).mpr hPow) (by positivity)
      _ = _ := mul_one _
  have hGW : (targets X).card ≤ G.card + E.card := by
    have hs : targets X ⊆ G ∪ E := by
      intro n hn
      by_cases he : n ∈ E
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hn, he⟩)
    exact (card_le_card hs).trans (card_union_le _ _)
  have hNat : X ≤ 24 * (G.card + E.card) + 23 := by
    have ht := targets_card (by omega : 240 ≤ X)
    omega
  have hCast : (X : ℝ) ≤ 24 * ((G.card : ℝ) + (E.card : ℝ)) + 23 := by exact_mod_cast hNat
  have hXL : (480 : ℝ) ≤ X := by exact_mod_cast hX
  have hGood : (X : ℝ) / 64 ≤ (G.card : ℝ) := by linarith only [hCast,hEP,hXL]
  let H := (c/2) * (X : ℝ) / (1 + Real.log X)^6
  have hEach : ∀ n ∈ G, H ≤ ((squarefreeFixedPowerRight X n γ).card : ℝ) := by
    intro n hn
    obtain ⟨ht, he⟩ := mem_sdiff.mp hn
    obtain ⟨hi, hm⟩ := mem_filter.mp ht
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    exact (h n (by omega) hu hm he).2.1
  have hSum : (G.card : ℝ) * H ≤
      ∑ n ∈ G, ((squarefreeFixedPowerRight X n γ).card : ℝ) := by
    simpa using sum_le_sum hEach
  have hCap : (∑ n ∈ G, ((squarefreeFixedPowerRight X n γ).card : ℝ)) ≤
      ((leftPool X γ).card : ℝ) * ((projections X γ).card : ℝ) := by
    exact_mod_cast capacity X γ G hGX
  have hTotal := (mul_le_mul_of_nonneg_right hGood (show 0 ≤ H by dsimp [H]; positivity)).trans
    (hSum.trans hCap)
  let M := (projections X γ).card
  have hBudget : ((leftPool X γ).card : ℝ) ≤ C * X / (1 + Real.log X)^2 :=
    (le_div_iff₀ (sq_pos_of_pos hL)).mpr hUp
  have hTot : (X : ℝ) / 64 * ((c/2) * X / (1 + Real.log X)^6) ≤
      (C * X / (1 + Real.log X)^2) * (M : ℝ) :=
    hTotal.trans (mul_le_mul_of_nonneg_right hBudget (Nat.cast_nonneg _))
  change c / (128 * C) * X / (1 + Real.log X)^4 ≤ (M : ℝ)
  apply (div_le_iff₀ (pow_pos hL 4)).mpr
  apply (le_of_mul_le_mul_left (a := (128 * C : ℝ)) _ (by positivity))
  apply (le_of_mul_le_mul_left (a := (X : ℝ)) _ hx)
  field_simp [hL.ne', hC.ne'] at hTot ⊢
  nlinarith only [hTot]

#print axioms distinct_right_supply
#print axioms mem_projections

end Chen39RightProjection
