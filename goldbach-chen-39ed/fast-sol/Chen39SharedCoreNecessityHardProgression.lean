import Chen39SharedCoreNecessity
import Chen39HardPairGeometry

namespace Chen39SharedCoreNecessity

open Finset Filter Sol39ChenObstruction Chen39Third Chen39HardPairGeometry
open scoped Classical Topology
noncomputable section

open private ChenResidueNecessary.target_count from ChenResidueNecessary

/-- In class 16 mod 30 this stock uses the two actual right branches.
In class 4 mod 30 it also records the cofactor in the pure left branch. -/
def actualHardCore (X m a : ℕ) : Finset ℕ :=
  (coreUpTo X).filter fun u =>
    ∃ n ∈ ChenResidueNecessary.targets X m a, ∃ q,
      Witness n q ∧ 5 < n - q ∧ 5 < q ∧
        (q + 8 = 5 * u ∨ q + 2 = 5 * u ∨ (n % 5 = 4 ∧ n - q + 2 = 5 * u))

private theorem ultimately_good_six_targets (hf : FrozenClaim) {m a : ℕ} (hm : 0 < m)
    (h6 : 6 ∣ m) (ha : a < m) (ha6 : a % 6 = 4) :
    ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / (8 * m) ≤ (((ChenResidueNecessary.targets X m a).filter HasRepresentation).card : ℝ) := by
  obtain ⟨δ, C, hδ, _, hC, N, hFrozen⟩ := hf
  have hPow := (tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (16 * m),
    hPow.eventually_ge_atTop (8 * (m : ℝ) * C)] with X hN hX hLarge
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hError : C * (X : ℝ) ^ (1 - δ) ≤ (X : ℝ) / (8 * m) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * m)).mpr
    change 8 * (m : ℝ) * C ≤ (X : ℝ) ^ δ at hLarge
    have h := mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hx.le (1 - δ))
    rw [← Real.rpow_add hx, show δ + (1 - δ) = 1 by ring, Real.rpow_one] at h
    calc
      _ = (8 * (m : ℝ) * C) * (X : ℝ) ^ (1 - δ) := by ring
      _ ≤ _ := h
  let T := ChenResidueNecessary.targets X m a
  have hSub : T.filter (fun n => ¬ HasRepresentation n) ⊆
      (Icc (X + X / 2 + 1) (2 * X)).filter
        (fun n => n % 6 = 4 ∧ ¬ HasRepresentation n) := by
    intro n hn
    obtain ⟨hT, hNo⟩ := mem_filter.mp hn
    obtain ⟨hI, hMod⟩ := mem_filter.mp hT
    have hRes : n ≡ a [MOD m] := hMod.trans (Nat.mod_eq_of_lt ha).symm
    exact mem_filter.mpr ⟨hI, (show n % 6 = a % 6 from hRes.of_dvd h6).trans ha6, hNo⟩
  have hBad : ((T.filter (fun n => ¬ HasRepresentation n)).card : ℝ) ≤ (X : ℝ) / (8 * m) :=
    ((Nat.cast_le (α := ℝ)).mpr (card_le_card hSub)).trans ((hFrozen X hN).trans hError)
  have hAll : (X : ℝ) / (4 * m) ≤ (T.card : ℝ) := ChenResidueNecessary.target_count hm ha hX
  have hParts : ((T.filter HasRepresentation).card : ℝ) +
      ((T.filter (fun n => ¬ HasRepresentation n)).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := T) HasRepresentation
  have hDouble : (X : ℝ) / (4 * m) = 2 * ((X : ℝ) / (8 * m)) := by
    field_simp
    norm_num
  linarith only [hBad, hAll, hParts, hDouble]

theorem hard_progression_capacity {X m a : ℕ} (hX : 3 ≤ X) (ha : a < m)
    (h30 : 30 ∣ m) (ha30 : a % 30 = 4 ∨ a % 30 = 16) :
    ((ChenResidueNecessary.targets X m a).filter HasRepresentation).card ≤
      (ChenPrimesLE (2 * X)).card * (6 + 2 * (actualHardCore X m a).card) := by
  let T := ChenResidueNecessary.targets X m a
  let P := ChenPrimesLE (2 * X)
  let C := actualHardCore X m a
  let small := (P ×ˢ range 6).image (fun z => z.1 + z.2)
  let far := (P ×ˢ C).image (fun z => z.1 + farRight z.2)
  let near := (P ×ˢ C).image (fun z => z.1 + nearRight z.2)
  have hSub : T.filter HasRepresentation ⊆ small ∪ (far ∪ near) := by
    intro n hn
    obtain ⟨hT, p, hpMem, hp, hR⟩ := mem_filter.mp hn
    obtain ⟨hI, hMod⟩ := mem_filter.mp hT
    have hRes : n ≡ a [MOD m] := hMod.trans (Nat.mod_eq_of_lt ha).symm
    have h30n : n % 30 = a % 30 := hRes.of_dvd h30
    have hn6 : n % 6 = 4 := by omega
    have hn5 : n % 5 = 1 ∨ n % 5 = 4 := by omega
    have hnX := (mem_Icc.mp hI).2
    have hpN := Nat.lt_succ_iff.mp (mem_range.mp hpMem)
    let q := n - p
    have hQ : q ≤ n := by dsimp [q]; omega
    have hS : p + q = n := by dsimp [q]; omega
    have hPE : n - q = p := by omega
    have hpP : p ∈ P := mem_chenPrimesLE.mpr ⟨by omega, hp⟩
    have hqP : q ∈ P := mem_chenPrimesLE.mpr ⟨by omega, hR.1⟩
    by_cases hp5 : 5 < p
    · by_cases hq5 : 5 < q
      · have hW : Witness n q :=
          ⟨hQ, hPE.symm ▸ hp, hR.1, ⟨hR.2.1, hR.2.2⟩⟩
        have hP5 : 5 < n - q := by omega
        have hUsed {u : ℕ} (hBound : u ≤ X) (hCore : Core u)
            (hForm : q + 8 = 5 * u ∨ q + 2 = 5 * u ∨
              (n % 5 = 4 ∧ n - q + 2 = 5 * u)) : u ∈ C :=
          mem_filter.mpr ⟨mem_coreUpTo.mpr ⟨hBound, hCore⟩,
            n, hT, q, hW, hP5, hq5, hForm⟩
        rcases regular_affine_cover hn6 hn5 hW hP5 hq5 with hA | hB | hL
        · obtain ⟨_, u, hu, hu6, hEq, _⟩ := hA
          have hE : q + 8 = 5 * u := by unfold farRight at hEq; omega
          have hp' : (5 * u - 2).Prime := by rw [show 5 * u - 2 = q + 6 by omega]; exact hR.2.1
          have huC := hUsed (u := u) (by omega) ⟨hu6, hu, hp'⟩ (Or.inl hE)
          exact mem_union_right _ (mem_union_left _ (mem_image.mpr
            ⟨(p,u), mem_product.mpr ⟨hpP,huC⟩, by dsimp; omega⟩))
        · obtain ⟨_, u, hu, hu6, hEq, _⟩ := hB
          have hu5 : 5 ≤ u := hu6 ▸ Nat.mod_le u 6
          have h2u : 2 ≤ 5 * u := (by decide : 2 ≤ 5 * 5).trans (Nat.mul_le_mul_left 5 hu5)
          have hE : q + 2 = 5 * u := by
            rw [hEq]
            exact Nat.sub_add_cancel h2u
          have hp' : (5 * u - 2).Prime := by
            change (nearRight u).Prime
            rw [← hEq]
            exact hR.1.1
          have huX : u ≤ X := by
            apply Nat.le_of_mul_le_mul_left _ (show 0 < 5 by decide)
            calc
              _ = q + 2 := hE.symm
              _ ≤ 2 * X + 2 := Nat.add_le_add_right (hQ.trans hnX) 2
              _ ≤ _ := by omega
          have huC := hUsed (u := u) huX ⟨hu6, hu, hp'⟩ (Or.inr (Or.inl hE))
          exact mem_union_right _ (mem_union_right _ (mem_image.mpr
            ⟨(p,u), mem_product.mpr ⟨hpP,huC⟩, by change p + nearRight u = n; rwa [← hEq]⟩))
        · obtain ⟨hn4, _, v, hv, hv6, hEq⟩ := hL
          have hPe : p = nearRight v := hPE ▸ hEq
          have hE : n - q + 2 = 5 * v := by unfold nearRight at hPe; omega
          have hp' : (5 * v - 2).Prime := by
            change (nearRight v).Prime
            rw [← hPe]
            exact hp.1
          have hvC := hUsed (u := v) (by omega) ⟨hv6, hv, hp'⟩ (Or.inr (Or.inr ⟨hn4,hE⟩))
          exact mem_union_right _ (mem_union_right _ (mem_image.mpr
            ⟨(q,v), mem_product.mpr ⟨hqP,hvC⟩, by dsimp; omega⟩))
      · exact mem_union_left _ (mem_image.mpr
          ⟨(p,q), mem_product.mpr ⟨hpP, mem_range.mpr (by omega)⟩, hS⟩)
    · exact mem_union_left _ (mem_image.mpr
        ⟨(q,p), mem_product.mpr ⟨hqP, mem_range.mpr (by omega)⟩, by dsimp; omega⟩)
  have hS : small.card ≤ P.card * 6 := by
    simpa only [small, card_product, card_range] using (card_image_le (s := P ×ˢ range 6)
      (f := fun z : ℕ × ℕ => z.1 + z.2))
  have hF : far.card ≤ P.card * C.card := by unfold far; exact card_image_le.trans_eq (card_product P C)
  have hN : near.card ≤ P.card * C.card := by unfold near; exact card_image_le.trans_eq (card_product P C)
  calc
    _ ≤ (small ∪ (far ∪ near)).card := card_le_card hSub
    _ ≤ small.card + (far.card + near.card) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    _ ≤ P.card * 6 + (P.card * C.card + P.card * C.card) :=
      Nat.add_le_add hS (Nat.add_le_add hF hN)
    _ = _ := by dsimp only [P, C]; ring

/-- Each of the two hard classes forces many cores which occur in actual
witnesses of the selected progression. The target interval is the frozen one. -/
theorem frozen_forces_actual_hard_progression_core (hf : FrozenClaim) {m a : ℕ}
    (hm : 0 < m) (h30 : 30 ∣ m) (ha : a < m) (ha30 : a % 30 = 4 ∨ a % 30 = 16) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (Real.log (X : ℝ)^2 / (1 + Real.log (Real.log (X : ℝ)))) ≤
        ((actualHardCore X m a).card : ℝ) := by
  obtain ⟨K, hK, hChen⟩ := chen_capacity_estimate
  let D : ℝ := 8 * m * K
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hD : 0 < D := by dsimp [D]; positivity
  have ha6 : a % 6 = 4 := by omega
  refine ⟨(4 * D)⁻¹, by positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ultimately_good_six_targets hf hm ((by decide : 6 ∣ 30).trans h30) ha ha6,
    hChen, eventually_ge_atTop (3 : ℕ), hLog.eventually_ge_atTop (max 1 (12 * D))]
      with X hGood hChenX hX hLogX
  let A : ℝ := (actualHardCore X m a).card
  let P : ℝ := (ChenPrimesLE (2 * X)).card
  let L := Real.log (X : ℝ)
  let V := 1 + Real.log L
  let J : ℝ := (X : ℝ) / (8 * m)
  have hXR : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hL1 : 1 ≤ L := (le_max_left 1 _).trans hLogX
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hV1 : 1 ≤ V := by dsimp [V]; linarith only [Real.log_nonneg hL1]
  have hV : 0 < V := zero_lt_one.trans_le hV1
  have hVL : V ≤ L := by dsimp [V]; linarith only [Real.log_le_sub_one_of_pos hL]
  have hCap : J ≤ P * (6 + 2 * A) := hGood.trans (by
    dsimp only [P, A]
    exact_mod_cast (hard_progression_capacity hX ha h30 ha30))
  have hSix : 0 ≤ 6 + 2 * A := by dsimp [A]; positivity
  have hScale : J * L^2 ≤ K * (X : ℝ) * V * (6 + 2 * A) := calc
    _ ≤ (P * (6 + 2 * A)) * L^2 := mul_le_mul_of_nonneg_right hCap (sq_nonneg L)
    _ = (P * L^2) * (6 + 2 * A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hChenX hSix
  have hJD : J * D = K * (X : ℝ) := by dsimp [J, D]; field_simp [hmR.ne']
  have hScaled : L^2 ≤ D * V * (6 + 2 * A) := by
    apply le_of_mul_le_mul_left _ hJ
    exact hScale.trans_eq (by rw [← hJD]; ring)
  have hLge : 12 * D ≤ L := (le_max_right 1 _).trans hLogX
  have hCharge : 6 * D * V ≤ L^2 / 2 := by
    nlinarith only [mul_le_mul hLge hVL hV.le hL.le]
  have hA : L^2 ≤ 4 * D * V * A := by nlinarith only [hScaled, hCharge]
  change (4 * D)⁻¹ * (L^2 / V) ≤ A
  have h4D : 0 < 4 * D := by positivity
  calc
    _ = L^2 / (4 * D * V) := by field_simp [h4D.ne', hV.ne']
    _ ≤ _ := (div_le_iff₀ (mul_pos h4D hV)).mpr (hA.trans_eq (by ring))

#print axioms hard_progression_capacity
#print axioms frozen_forces_actual_hard_progression_core

end
end Chen39SharedCoreNecessity
