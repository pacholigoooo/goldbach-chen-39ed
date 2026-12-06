import Chen39RestrictedAffineSupply

namespace Chen39SharedCoreNecessity

open Finset Filter Sol39ChenObstruction Chen39Third Chen39WeightedLift Chen39RestrictedAffineSupply
open scoped Classical Topology
noncomputable section

def Core (u : ℕ) : Prop := u % 6 = 5 ∧ u.Prime ∧ (5 * u - 2).Prime

def coreUpTo (Y : ℕ) : Finset ℕ := (range (Y + 1)).filter Core

def cofactor17 (q : ℕ) : ℕ := (q + 8) / 5

def cofactor23 (q : ℕ) : ℕ := (q + 2) / 5

def projected17 (Y m a : ℕ) : Finset ℕ := (restricted17 Y m a).image cofactor17

def projected23 (Y m a : ℕ) : Finset ℕ := (restricted23 Y m a).image cofactor23

/-- A cofactor belonging to both branches appears only once in this stock. -/
def restrictedCore (Y m a : ℕ) : Finset ℕ := projected17 Y m a ∪ projected23 Y m a

theorem mem_coreUpTo {Y u : ℕ} : u ∈ coreUpTo Y ↔ u ≤ Y ∧ Core u := by
  simp [coreUpTo]

theorem coreUpTo_mono {Y Z : ℕ} (h : Y ≤ Z) : coreUpTo Y ⊆ coreUpTo Z :=
  fun _ hu => mem_coreUpTo.mpr
    ⟨(mem_coreUpTo.mp hu).1.trans h, (mem_coreUpTo.mp hu).2⟩

theorem cofactor17_spec {Y q : ℕ} (hq : q ∈ lifted17 Y) :
    Core (cofactor17 q) ∧ 5 * cofactor17 q = q + 8 := by
  obtain ⟨_, k, he, hT⟩ := mem_filter.mp hq
  have hU : cofactor17 q = 6 * k + 5 := by unfold cofactor17; omega
  have hCorePrime : 5 * cofactor17 q - 2 = 30 * k + 23 := by omega
  exact ⟨⟨by omega, hU.symm ▸ hT.2.2.1, hCorePrime.symm ▸ hT.2.1⟩, by omega⟩

theorem cofactor23_spec {Y q : ℕ} (hq : q ∈ lifted23 Y) :
    Core (cofactor23 q) ∧ 5 * cofactor23 q = q + 2 := by
  obtain ⟨_, k, he, hT⟩ := mem_filter.mp hq
  have hU : cofactor23 q = 6 * k + 5 := by unfold cofactor23; omega
  have hCorePrime : 5 * cofactor23 q - 2 = 30 * k + 23 := by omega
  exact ⟨⟨by omega, hU.symm ▸ hT.2.2.1, hCorePrime.symm ▸ hT.1⟩, by omega⟩

theorem projected17_card (Y m a : ℕ) :
    (projected17 Y m a).card = (restricted17 Y m a).card := by
  unfold projected17
  apply card_image_of_injOn
  intro q hq r hr he
  have hq' := (cofactor17_spec (mem_filter.mp hq).1).2
  have hr' := (cofactor17_spec (mem_filter.mp hr).1).2
  omega

theorem projected23_card (Y m a : ℕ) :
    (projected23 Y m a).card = (restricted23 Y m a).card := by
  unfold projected23
  apply card_image_of_injOn
  intro q hq r hr he
  have hq' := (cofactor23_spec (mem_filter.mp hq).1).2
  have hr' := (cofactor23_spec (mem_filter.mp hr).1).2
  omega

theorem restricted_core_subset (Y m a : ℕ) :
    restrictedCore Y m a ⊆ coreUpTo ((Y + 8) / 5) := by
  intro u hu
  rcases mem_union.mp hu with hA | hB
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp hA
    have hL : q ∈ lifted17 Y := (mem_filter.mp hq).1
    have hQ := mem_range.mp (mem_filter.mp hL).1
    obtain ⟨hC, hE⟩ := cofactor17_spec hL
    exact mem_coreUpTo.mpr ⟨by omega, hC⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp hB
    have hL : q ∈ lifted23 Y := (mem_filter.mp hq).1
    have hQ := mem_range.mp (mem_filter.mp hL).1
    obtain ⟨hC, hE⟩ := cofactor23_spec hL
    exact mem_coreUpTo.mpr ⟨by omega, hC⟩

theorem restricted_core_subset_scale {X : ℕ} (hX : 3 ≤ X) (m a : ℕ) :
    restrictedCore (2 * X) m a ⊆ coreUpTo X :=
  (restricted_core_subset (2 * X) m a).trans (coreUpTo_mono (by omega))

theorem weighted_card_le_restricted_core {V : ℝ} (hV : 0 ≤ V) (Y m a : ℕ) :
    V * ((restricted17 Y m a).card : ℝ) + ((restricted23 Y m a).card : ℝ) ≤
      (V + 1) * ((restrictedCore Y m a).card : ℝ) := by
  have h17 : ((restricted17 Y m a).card : ℝ) ≤ ((restrictedCore Y m a).card : ℝ) := by
    rw [← projected17_card]
    exact_mod_cast (card_le_card (subset_union_left :
      projected17 Y m a ⊆ restrictedCore Y m a))
  have h23 : ((restricted23 Y m a).card : ℝ) ≤ ((restrictedCore Y m a).card : ℝ) := by
    rw [← projected23_card]
    exact_mod_cast (card_le_card (subset_union_right :
      projected23 Y m a ⊆ restrictedCore Y m a))
  linarith only [mul_le_mul_of_nonneg_left h17 hV, h23]

/-- The fixed target progression keeps its actual left congruence restrictions
on both lifts, and the projected lower bound counts distinct prime cores. -/
theorem frozen_forces_restricted_shared_core (hf : FrozenClaim) {m a : ℕ}
    (hm : 0 < m) (h30 : 30 ∣ m) (ha : a < m) (ha30 : a % 30 = 16) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      Real.log (X : ℝ) ^ 2 ≤
        K * (2 + Real.log (Real.log (X : ℝ))) * ((restrictedCore (2 * X) m a).card : ℝ) := by
  obtain ⟨K, hK, hWeighted⟩ := frozen_forces_restricted_affine_supply hf hm h30 ha ha30
  refine ⟨K, hK, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hWeighted, hLog.eventually_ge_atTop (1 : ℝ)] with X hW hLogX
  have hV : 0 ≤ 1 + Real.log (Real.log (X : ℝ)) :=
    add_nonneg zero_le_one (Real.log_nonneg hLogX)
  have hU := mul_le_mul_of_nonneg_left (weighted_card_le_restricted_core hV (2 * X) m a) hK.le
  exact hW.trans (hU.trans_eq (by ring))

theorem frozen_forces_restricted_shared_core_growth (hf : FrozenClaim) {m a : ℕ}
    (hm : 0 < m) (h30 : 30 ∣ m) (ha : a < m) (ha30 : a % 30 = 16) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (Real.log (X : ℝ) ^ 2 / (1 + Real.log (Real.log (X : ℝ)))) ≤
        ((restrictedCore (2 * X) m a).card : ℝ) := by
  obtain ⟨K, hK, hWeighted⟩ := frozen_forces_restricted_shared_core hf hm h30 ha ha30
  refine ⟨(2 * K)⁻¹, by positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hWeighted, hLog.eventually_ge_atTop (1 : ℝ)] with X hW hLogX
  change 1 ≤ Real.log (X : ℝ) at hLogX
  let V := 1 + Real.log (Real.log (X : ℝ))
  have hV1 : 1 ≤ V := by dsimp [V]; linarith only [Real.log_nonneg hLogX]
  have hV : 0 < V := zero_lt_one.trans_le hV1
  have hLe : 2 + Real.log (Real.log (X : ℝ)) ≤ 2 * V := by dsimp [V] at *; linarith
  have hC : 0 ≤ ((restrictedCore (2 * X) m a).card : ℝ) := Nat.cast_nonneg _
  have hUp := hW.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLe hK.le) hC)
  have hP : 0 < 2 * K := by positivity
  change (2 * K)⁻¹ * (Real.log (X : ℝ) ^ 2 / V) ≤ _
  calc
    _ = Real.log (X : ℝ) ^ 2 / ((2 * K) * V) := by
      field_simp [hP.ne', hV.ne']
    _ ≤ _ := (div_le_iff₀ (mul_pos hP hV)).mpr (hUp.trans_eq (by ring))

theorem frozen_forces_shared_core_growth (hf : FrozenClaim) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (Real.log (X : ℝ) ^ 2 / (1 + Real.log (Real.log (X : ℝ)))) ≤
        ((coreUpTo X).card : ℝ) := by
  obtain ⟨c, hc, h⟩ := frozen_forces_restricted_shared_core_growth hf (m := 30) (a := 16)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop (3 : ℕ)] with X hx hX
  exact hx.trans (by exact_mod_cast card_le_card (restricted_core_subset_scale hX 30 16))

theorem left_conditions_of_refinement {d m b a q : ℕ} (hm : 0 < m)
    (hd : d ∣ m) (hResidue : a ≡ b [MOD d]) (hLeft : leftConditions m a q) :
    leftConditions d b q := by
  have hEmbed {l : ℕ} (hl : l ∈ d.primeFactors) : l ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hl,
      (Nat.dvd_of_mem_primeFactors hl).trans hd, hm.ne'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l hl hEq
    exact hLeft.1 l (hEmbed hl)
      (hEq.trans (hResidue.of_dvd (Nat.dvd_of_mem_primeFactors hl)).symm)
  · intro l hl r hr h1 h2
    exact hLeft.2.1 l (hEmbed hl) r (hEmbed hr)
      (h1.trans ((hResidue.of_dvd (Nat.dvd_of_mem_primeFactors hl)).add_right 2).symm)
      (h2.trans ((hResidue.of_dvd (Nat.dvd_of_mem_primeFactors hr)).add_right 2).symm)
  · intro l hl hDvd hEq
    exact hLeft.2.2 l (hEmbed hl) (hDvd.trans hd)
      (hEq.trans ((hResidue.of_dvd hDvd).add_right 2).symm)

theorem restricted_core_of_refinement {d m b a : ℕ} (Y : ℕ) (hm : 0 < m)
    (hd : d ∣ m) (hResidue : a ≡ b [MOD d]) :
    restrictedCore Y m a ⊆ restrictedCore Y d b := by
  intro u hu
  rcases mem_union.mp hu with h17 | h23
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp h17
    obtain ⟨hQ, hLeft⟩ := mem_filter.mp hq
    exact mem_union_left _ (mem_image.mpr ⟨q,
      mem_filter.mpr ⟨hQ, left_conditions_of_refinement hm hd hResidue hLeft⟩, rfl⟩)
  · obtain ⟨q, hq, rfl⟩ := mem_image.mp h23
    obtain ⟨hQ, hLeft⟩ := mem_filter.mp hq
    exact mem_union_right _ (mem_image.mpr ⟨q,
      mem_filter.mpr ⟨hQ, left_conditions_of_refinement hm hd hResidue hLeft⟩, rfl⟩)

/-- Compatibility is exactly the CRT condition for meeting the target class
16 modulo 30. No uniformity in the progressions is needed. -/
theorem frozen_forces_shared_core_on_compatible_progression (hf : FrozenClaim) {d b : ℕ}
    (hd : 0 < d) (hCompat : b ≡ 16 [MOD Nat.gcd d 30]) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (Real.log (X : ℝ) ^ 2 / (1 + Real.log (Real.log (X : ℝ)))) ≤
        ((restrictedCore (2 * X) d b).card : ℝ) := by
  let m := Nat.lcm d 30
  let a := (Nat.chineseRemainder' hCompat).val
  have hm : 0 < m := Nat.lcm_pos hd (by decide)
  have hDvm : d ∣ m := Nat.dvd_lcm_left _ _
  have h30m : 30 ∣ m := Nat.dvd_lcm_right _ _
  have ha : a < m := Nat.chineseRemainder'_lt_lcm hCompat hd.ne' (by decide)
  have hRes : a ≡ b [MOD d] := (Nat.chineseRemainder' hCompat).property.1
  have ha30 : a % 30 = 16 := (Nat.chineseRemainder' hCompat).property.2
  obtain ⟨c, hc, h⟩ := frozen_forces_restricted_shared_core_growth hf hm h30m ha ha30
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with X hX
  exact hX.trans (by exact_mod_cast
    (card_le_card (restricted_core_of_refinement (2 * X) hm hDvm hRes)))

#print axioms cofactor17_spec
#print axioms cofactor23_spec
#print axioms projected17_card
#print axioms projected23_card
#print axioms restricted_core_subset_scale
#print axioms frozen_forces_restricted_shared_core
#print axioms frozen_forces_restricted_shared_core_growth
#print axioms frozen_forces_shared_core_growth
#print axioms left_conditions_of_refinement
#print axioms frozen_forces_shared_core_on_compatible_progression

end
end Chen39SharedCoreNecessity
