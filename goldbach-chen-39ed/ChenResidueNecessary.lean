import Chen39ThirdNecessary

/-!
A power saving in the frozen window forces many real lifted triples even after
one prescribes a forbidden residue for the right endpoint at each prime divisor
of a fixed target modulus.
-/

namespace ChenResidueNecessary

open Finset Filter Sol39ChenObstruction Chen39Third
open scoped Classical Topology

noncomputable section

def targets (X m b : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % m = b)

def rightSupply (Y m b : ℕ) : Finset ℕ :=
  (LiftedUpTo Y).filter (fun q => ∀ l ∈ m.primeFactors, ¬ q ≡ b [MOD l])

private theorem target_count {m b X : ℕ} (hm : 0 < m) (hb : b < m) (hX : 16 * m ≤ X) :
    (X : ℝ) / (4 * (m : ℝ)) ≤ ((targets X m b).card : ℝ) := by
  let L := X + X / 2
  let U := 2 * X
  let low := L / m + 1
  let high := U / m
  let k := high - low
  have hL := Nat.mod_add_div L m
  have hU := Nat.mod_add_div U m
  have hrL := Nat.mod_lt L hm
  have hrU := Nat.mod_lt U hm
  have hLow : L < m * low := by dsimp [low]; rw [Nat.mul_succ]; omega
  have hHigh : m * high ≤ U := by dsimp [high]; omega
  have hGap := Nat.mul_le_mul_left m (show high ≤ k + low by dsimp [k]; omega)
  rw [Nat.mul_add, show m * low = m * (L / m) + m by simp [low, Nat.mul_succ]] at hGap
  change m * (U / m) ≤ m * k + (m * (L / m) + m) at hGap
  have hLin : X ≤ 4 * (m * k) := by
    dsimp only [U, L] at hL hU hrL hrU hGap
    omega
  let f (i : ℕ) := m * i + b
  have hf : StrictMono f := fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hm) b
  have hmap : Set.MapsTo f (↑(Ico low high) : Set ℕ) (↑(targets X m b)) := by
    intro i hi
    obtain ⟨hil, hih⟩ := mem_Ico.mp hi
    have h₁ := Nat.mul_le_mul_left m hil
    have h₂ := Nat.mul_le_mul_left m (show i + 1 ≤ high by omega)
    rw [Nat.mul_succ] at h₂
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ?_, ?_⟩
    · change L + 1 ≤ m * i + b ∧ m * i + b ≤ U
      omega
    · dsimp [f]
      simp [Nat.add_mod, Nat.mod_eq_of_lt hb]
  have hC : k ≤ (targets X m b).card := by
    simpa only [k, Nat.card_Ico] using card_le_card_of_injOn f hmap hf.injective.injOn
  have hFin := hLin.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m hC))
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * m)).mpr
  calc
    (X : ℝ) ≤ 4 * ((m : ℝ) * ((targets X m b).card : ℝ)) := by exact_mod_cast hFin
    _ = _ := by ring

private theorem capacity {m b : ℕ} (h30 : 30 ∣ m) (hb : b % 30 = 16)
    (X : ℕ) :
    ((targets X m b).filter HasRepresentation).card ≤ (ChenPrimesLE (2 * X)).card *
      (6 + m.primeFactors.card + (rightSupply (2 * X) m b).card) := by
  let P := ChenPrimesLE (2 * X)
  let Q := range 6 ∪ m.primeFactors ∪ rightSupply (2 * X) m b
  let f (z : ℕ × ℕ) := z.1 + z.2
  have hsub : (targets X m b).filter HasRepresentation ⊆ (P ×ˢ Q).image f := by
    intro n hn
    obtain ⟨hnS, p, hpRange, hp, hR⟩ := mem_filter.mp hn
    obtain ⟨hnW, hnR⟩ := mem_filter.mp hnS
    have hbnd := (mem_Icc.mp hnW).2
    have hnEq : n ≡ b [MOD m] := by
      change n % m = b % m
      rw [← hnR, Nat.mod_mod]
    have hnSix : n % 30 = 16 := Eq.trans (hnEq.of_dvd h30) hb
    let q := n - p
    have hq : RightEndpoint q := hR
    have hpLe : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hpRange)
    have hsum : p + q = n := Nat.add_sub_of_le hpLe
    have hple : p ∈ P := mem_chenPrimesLE.mpr ⟨hpLe.trans hbnd, hp⟩
    have hqle : q ∈ P := mem_chenPrimesLE.mpr ⟨by omega, hq.1⟩
    by_cases hps : p ≤ 5 ∨ p ∈ m.primeFactors
    · have hs : p ∈ Q := by
        apply mem_union_left
        rcases hps with hs | hs
        · exact mem_union_left _ (mem_range.mpr (by omega))
        · exact mem_union_right _ hs
      exact mem_image.mpr ⟨(q, p), mem_product.mpr ⟨hqle, hs⟩, by dsimp [f]; omega⟩
    · have hp5 : 5 < p := by omega
      have hqQ : q ∈ Q := by
        by_cases hqsmall : q ≤ 5
        · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))
        · apply mem_union_right
          have hlift := lifted_of_representation hnSix hp.1 hp5 (by omega) hq hsum
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hlift⟩, ?_⟩
          intro l hl heq
          have hns : p + q ≡ b [MOD l] := hsum ▸ (hnEq.of_dvd (Nat.dvd_of_mem_primeFactors hl))
          have hzero : p ≡ 0 [MOD l] := Nat.ModEq.add_right_cancel' q (by
            simpa only [Nat.zero_add] using hns.trans heq.symm)
          have hWhich : l = p :=
            (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hl) hp.1).mp
              (Nat.modEq_zero_iff_dvd.mp hzero)
          exact hps (Or.inr (hWhich ▸ hl))
      exact mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hple, hqQ⟩, hsum⟩
  have hQ : Q.card ≤ 6 + m.primeFactors.card + (rightSupply (2 * X) m b).card := by
    have h1 := card_union_le (range 6) m.primeFactors
    have h2 := card_union_le (range 6 ∪ m.primeFactors) (rightSupply (2 * X) m b)
    simp only [card_range] at h1
    dsimp [Q]
    omega
  calc
    _ ≤ ((P ×ˢ Q).image f).card := card_le_card hsub
    _ ≤ P.card * Q.card := by rw [← card_product]; exact card_image_le
    _ ≤ _ := Nat.mul_le_mul_left _ hQ

private theorem good_lower (hf : FrozenClaim) {m b : ℕ} (hm : 0 < m)
    (h30 : 30 ∣ m) (hb : b < m) (hb30 : b % 30 = 16) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / (8 * m) ≤ (((targets X m b).filter HasRepresentation).card : ℝ) := by
  obtain ⟨δ, F, hδ, _, hF, X₀, hFrozen⟩ := hf
  have hP := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (16 * m),
    hP.eventually_ge_atTop (8 * (m : ℝ) * F)] with X hX hL hScale
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hPow : (X : ℝ) ^ (1 - δ) * (X : ℝ) ^ δ = X := by
    rw [← Real.rpow_add hXp, sub_add_cancel, Real.rpow_one]
  have hErr : F * (X : ℝ) ^ (1 - δ) ≤ (X : ℝ) / (8 * m) := by
    apply (le_div_iff₀ (by positivity)).mpr
    change 8 * (m : ℝ) * F ≤ (X : ℝ) ^ δ at hScale
    have h := mul_le_mul_of_nonneg_left hScale (Real.rpow_nonneg hXp.le (1 - δ))
    rw [hPow] at h
    linarith only [h]
  have hsub : (targets X m b).filter (fun n => ¬HasRepresentation n) ⊆
      (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ ¬HasRepresentation n) := by
    intro n hn
    obtain ⟨hT, hNo⟩ := mem_filter.mp hn
    obtain ⟨hw, hcong⟩ := mem_filter.mp hT
    have he : n ≡ b [MOD m] := by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hb] using hcong
    have hh := he.of_dvd h30
    change n % 30 = b % 30 at hh
    exact mem_filter.mpr ⟨hw, by omega, hNo⟩
  have hBad := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub) |>.trans (hFrozen X hX)
  have hAll := target_count hm hb hL
  have hPart : (((targets X m b).filter HasRepresentation).card : ℝ) +
      (((targets X m b).filter (fun n => ¬HasRepresentation n)).card : ℝ) = (targets X m b).card := by
    exact_mod_cast card_filter_add_card_filter_not (s := targets X m b) HasRepresentation
  have hdbl : (X : ℝ) / (4 * m) = 2 * ((X : ℝ) / (8 * m)) := by field_simp; ring
  linarith only [hAll, hPart, hBad, hErr, hdbl]

/-- Even after excluding the designated target residue at every prime of the fixed
modulus, the original claim forces many of the two lifted triple families. -/
theorem frozen_forces_supply_avoiding_residues (hf : FrozenClaim) {m b : ℕ}
    (hm : 0 < m) (h30 : 30 ∣ m) (hb : b < m) (hb30 : b % 30 = 16) :
    ∃ K : ℝ, 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (Real.log (X : ℝ)) ^ 2 ≤ K * (1 + Real.log (Real.log (X : ℝ))) *
        ((rightSupply (2 * X) m b).card : ℝ) := by
  obtain ⟨A, hA, hChen⟩ := chen_capacity_estimate
  let D := 8 * (m : ℝ) * A
  let F : ℝ := 6 + m.primeFactors.card
  have hD : 0 < D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨2 * D, by positivity, eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [good_lower hf hm h30 hb hb30, hChen, eventually_ge_atTop (1 : ℕ),
    hLog.eventually_ge_atTop (max 1 (2 * D * F))] with X hGood hChenX hX hL
  let L := Real.log (X : ℝ)
  let V := 1 + Real.log L
  let Q : ℝ := (rightSupply (2 * X) m b).card
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hLarg : 2 * D * F ≤ L := (le_max_right _ _).trans hL
  have hVL : V ≤ L := by dsimp [V]; linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hL₁)]
  have hQ : 0 ≤ Q := Nat.cast_nonneg _
  have hCap : (X : ℝ) / (8 * m) ≤ ((ChenPrimesLE (2 * X)).card : ℝ) * (F + Q) := by
    apply hGood.trans
    dsimp only [F, Q]
    exact_mod_cast capacity h30 hb30 X
  have hStart : (X : ℝ) ≤ (8 * (m : ℝ)) * (((ChenPrimesLE (2 * X)).card : ℝ) * (F + Q)) := by
    simpa only [mul_comm (8 * (m : ℝ))] using (div_le_iff₀ (show (0:ℝ) < 8 * m by positivity)).mp hCap
  have hQuant : L ^ 2 ≤ D * V * (F + Q) := by
    apply le_of_mul_le_mul_left _ hXp
    have h1 := mul_le_mul_of_nonneg_right hStart (sq_nonneg L)
    change ((ChenPrimesLE (2 * X)).card : ℝ) * L ^ 2 ≤ A * (X : ℝ) * V at hChenX
    have hScaled := mul_le_mul_of_nonneg_left hChenX (show 0 ≤ 8 * (m : ℝ) * (F + Q) by positivity)
    dsimp only [D]
    linarith only [h1, hScaled]
  have hLoss : 2 * D * V * F ≤ L ^ 2 := by
    have bound := mul_le_mul hLarg hVL (show 0 ≤ V by
      dsimp [V]; linarith only [Real.log_nonneg hL₁]) (zero_le_one.trans hL₁)
    nlinarith only [bound]
  change L ^ 2 ≤ 2 * D * V * Q
  linarith only [hQuant, hLoss]

end

end ChenResidueNecessary
