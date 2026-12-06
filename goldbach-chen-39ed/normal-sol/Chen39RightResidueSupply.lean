import Chen39ThirdNecessary

namespace Chen39RightResidueSupply

open Finset Filter Sol39ChenObstruction Chen39Third
open scoped Classical Topology

def rightResidues : Finset ℕ := {11, 17, 23}

/-- The chosen target residue modulo `d` must leave the left prime a unit at each prime of `d`. -/
def allowsLeftPrime (d a q : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ∣ d → q % l ≠ a % l

noncomputable def rightClass (d a B N r : ℕ) : Finset ℕ :=
  (Ioc B N).filter (fun q => RightEndpoint q ∧ q % 30 = r ∧ allowsLeftPrime d a q)

noncomputable def rightThrough (B : ℕ) : Finset ℕ := (range (B + 1)).filter RightEndpoint

noncomputable def exceptionalShifts (d B : ℕ) : Finset ℕ :=
  range 6 ∪ d.primeFactors ∪ rightThrough B

theorem exceptional_shifts_le (d B : ℕ) : (exceptionalShifts d B).card ≤
    6 + d.primeFactors.card + (rightThrough B).card := by
  unfold exceptionalShifts
  exact (card_union_le _ _).trans (Nat.add_le_add_right (by simpa using card_union_le (range 6) d.primeFactors) _)

noncomputable def targets (X d a r : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 30 = r + 5 ∧ n % d = a % d)

noncomputable def goodRow (X d a r : ℕ) : Finset ℕ :=
  (targets X d a r).filter HasRepresentation

private theorem zero_residue_forbidden {p l : ℕ} (hp : p.Prime) (hl : 1 < l)
    (hlt : l < p) : p % l ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with he | he <;> omega

private theorem right_residue_of_witness {n p q r : ℕ} (hr : r ∈ rightResidues)
    (hn : n % 30 = r + 5) (hp : p.Prime) (hq : RightEndpoint q)
    (hpLarge : 5 < p) (hqLarge : 5 < q) (hsum : p + q = n) :
    q % 30 ∈ rightResidues.erase r := by
  have hp2 := zero_residue_forbidden hp (l := 2) (by decide) (by omega)
  have hp3 := zero_residue_forbidden hp (l := 3) (by decide) (by omega)
  have hp5 := zero_residue_forbidden hp (l := 5) (by decide) hpLarge
  have hq2 := zero_residue_forbidden hq.1.1 (l := 2) (by decide) (by omega)
  have hq3 := zero_residue_forbidden hq.1.1 (l := 3) (by decide) (by omega)
  have hq5 := zero_residue_forbidden hq.1.1 (l := 5) (by decide) hqLarge
  have hq65 := zero_residue_forbidden hq.2.1 (l := 5) (by decide) (by omega)
  have hn6 : n % 6 = 4 := by
    simp only [rightResidues, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> omega
  have hn3 : n % 3 = 1 := by omega
  have hqMod3 : q % 3 = 2 := by omega
  have hqOdd : q % 2 = 1 := by omega
  have hq6 : q % 6 = 5 := by omega
  refine mem_erase.mpr ⟨by omega, ?_⟩
  simp only [rightResidues, mem_insert, mem_singleton]
  omega

private theorem allowed_of_witness {n p q d a : ℕ} (hpd : ¬ p ∣ d)
    (hp : p.Prime) (hn : n % d = a % d) (hsum : p + q = n) : allowsLeftPrime d a q := by
  intro l hl hld hq
  have hnₗ : n ≡ a [MOD l] := (show n ≡ a [MOD d] from hn).of_dvd hld
  have hsumₗ : q + p ≡ q + 0 [MOD l] := by
    rw [Nat.add_comm q p, hsum, Nat.add_zero]
    exact hnₗ.trans (show q ≡ a [MOD l] from hq).symm
  have hpₗ : l ∣ p := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' q hsumₗ)
  rcases (Nat.dvd_prime hp).mp hpₗ with hl₁ | rfl
  · exact hl.ne_one hl₁
  · exact hpd hld

private theorem right_residue_has_small_value {r : ℕ} (hr : r ∈ rightResidues) : r + 5 < 30 := by
  simp only [rightResidues, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;> decide

private theorem targets_lower {X d a r : ℕ} (hd : 0 < d) (hc : Nat.Coprime 30 d)
    (hr : r ∈ rightResidues) (hX : 8 * (30 * d) + 8 ≤ X) :
    (X : ℝ) / (8 * (30 * (d : ℝ))) ≤ ((targets X d a r).card : ℝ) := by
  let D := 30 * d
  have hD : 0 < D := by dsimp [D]; positivity
  let A := X + X / 2
  let J := (X / 4) / D
  let k := Nat.chineseRemainder hc (r + 5) a
  let b := (k : ℕ) % D
  have hb : b < D := Nat.mod_lt _ hD
  have hbMod : b ≡ (k : ℕ) [MOD D] := Nat.mod_modEq _ _
  have hb30 : b ≡ r + 5 [MOD 30] := (hbMod.of_dvd (dvd_mul_right 30 d)).trans k.prop.1
  have hbd : b ≡ a [MOD d] := (hbMod.of_dvd (dvd_mul_left d 30)).trans k.prop.2
  let f (j : ℕ) := D * (A / D + 1 + j) + b
  have hA := Nat.div_add_mod A D
  have hAmod := Nat.mod_lt A hD
  have hJ : D * J + (X / 4) % D = X / 4 := Nat.div_add_mod _ _
  have hJmod := Nat.mod_lt (X / 4) hD
  have hDQuarter : D ≤ X / 4 := by change 8 * D + 8 ≤ X at hX; omega
  have hJCard : J ≤ (targets X d a r).card := by
    rw [← card_range J]
    apply card_le_card_of_injOn f
    · intro j hj
      have hjLt := mem_range.mp hj
      have hDJ : D * (j + 1) ≤ D * J := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hjLt)
      have hFeq : f j = D * (A / D) + D * (j + 1) + b := by dsimp [f]; ring
      have hFRange : f j ∈ Icc (X + X / 2 + 1) (2 * X) := by
        have hMin : D ≤ D * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        change f j ∈ Icc (A + 1) (2 * X)
        apply mem_Icc.mpr
        rw [hFeq]
        have hAeq : A ≤ X + X / 2 := le_rfl
        omega
      have hfMod : f j ≡ b [MOD D] := by
        have hDvd : D ∣ D * (A / D + 1 + j) := dvd_mul_right _ _
        simpa only [f, Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr hDvd).add_right b
      have hf30 := (hfMod.of_dvd (dvd_mul_right 30 d)).trans hb30
      have hfd := (hfMod.of_dvd (dvd_mul_left d 30)).trans hbd
      exact mem_filter.mpr ⟨hFRange, by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt (right_residue_has_small_value hr)] using hf30, hfd⟩
    · intro i _ j _ hEq
      have hEq' : D * (A / D + 1 + i) = D * (A / D + 1 + j) := Nat.add_right_cancel hEq
      have hCancel := Nat.eq_of_mul_eq_mul_left hD hEq'
      omega
  have hJbound : X ≤ 8 * (D * J) := by
    change 8 * D + 8 ≤ X at hX
    omega
  have hCast : (X : ℝ) ≤ (8 * (30 * (d : ℝ))) * (J : ℝ) := by
    have h : (X : ℝ) ≤ ((8 * (D * J) : ℕ) : ℝ) := Nat.cast_le.mpr hJbound
    push_cast at h
    simpa only [D, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using h
  exact ((div_le_iff₀ (by positivity : 0 < 8 * (30 * (d : ℝ)))).mpr
    (by simpa only [mul_comm] using hCast)).trans (Nat.cast_le.mpr hJCard)

/-- Every such target row can use only the other two classes, apart from small summands. -/
theorem good_row_capacity {X d a B r : ℕ} (hd : 0 < d) (hr : r ∈ rightResidues) :
    (goodRow X d a r).card ≤ (ChenPrimesLE (2 * X)).card *
      ((exceptionalShifts d B).card + ∑ s ∈ rightResidues.erase r, (rightClass d a B (2 * X) s).card) := by
  let H := exceptionalShifts d B
  let P := ChenPrimesLE (2 * X)
  let Q := H ∪ (rightResidues.erase r).biUnion (rightClass d a B (2 * X))
  let f (x : ℕ × ℕ) := x.1 + x.2
  have hSub : goodRow X d a r ⊆ (P ×ˢ Q).image f := by
    intro n hn
    obtain ⟨hnt, p, hpRange, hp, hq⟩ := mem_filter.mp hn
    obtain ⟨hnw, hrn, hdn⟩ := mem_filter.mp hnt
    let q := n - p
    have hpLe := Nat.le_of_lt_succ (mem_range.mp hpRange)
    have hsum : p + q = n := Nat.add_sub_of_le hpLe
    have hnMax := (mem_Icc.mp hnw).2
    have hpP : p ∈ P := mem_chenPrimesLE.mpr ⟨hpLe.trans hnMax, hp⟩
    have hqP : q ∈ P := mem_chenPrimesLE.mpr ⟨by omega, hq.1⟩
    by_cases hpH : p ∈ H
    · have hpQ : p ∈ Q := mem_union_left _ hpH
      exact mem_image.mpr ⟨(q, p), mem_product.mpr ⟨hqP, hpQ⟩, by dsimp [f]; omega⟩
    by_cases hqH : q ∈ H
    · have hqQ : q ∈ Q := mem_union_left _ hqH
      exact mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hpP, hqQ⟩, hsum⟩
    have hp5 : 5 < p := by
      by_contra! h
      exact hpH (mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega))))
    have hq5 : 5 < q := by
      by_contra! h
      exact hqH (mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega))))
    have hqB : B < q := by
      by_contra! h
      exact hqH (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hq⟩))
    have hpD : ¬ p ∣ d := fun h =>
      hpH (mem_union_left _ (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp.1, h, hd.ne'⟩)))
    have hqClass := right_residue_of_witness hr hrn hp.1 hq hp5 hq5 hsum
    have hAvoid := allowed_of_witness hpD hp.1 hdn hsum
    have hqQ : q ∈ Q := mem_union_right _ (mem_biUnion.mpr ⟨q % 30, hqClass,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hqB, by omega⟩, hq, rfl, hAvoid⟩⟩)
    exact mem_image.mpr ⟨(p, q), mem_product.mpr ⟨hpP, hqQ⟩, hsum⟩
  have hQ : Q.card ≤ H.card + ∑ s ∈ rightResidues.erase r, (rightClass d a B (2 * X) s).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  calc
    _ ≤ ((P ×ˢ Q).image f).card := card_le_card hSub
    _ ≤ P.card * Q.card := card_image_le.trans_eq (card_product _ _)
    _ ≤ _ := Nat.mul_le_mul_left _ hQ

private theorem good_row_lower_of_error {X d a : ℕ} (hd : 0 < d) (hc : Nat.Coprime 30 d)
    (hXD : 8 * (30 * d) + 8 ≤ X)
    (hErr : (((Icc (X + X / 2 + 1) (2 * X)).filter
      (fun n => n % 6 = 4 ∧ ¬ HasRepresentation n)).card : ℝ) ≤
      (X : ℝ) / (16 * (30 * (d : ℝ)))) :
    ∀ r ∈ rightResidues, (X : ℝ) / (16 * (30 * (d : ℝ))) ≤ ((goodRow X d a r).card : ℝ) := by
  intro r hr
  let A := 16 * (30 * (d : ℝ))
  have hBad : (((targets X d a r).filter (fun n => ¬ HasRepresentation n)).card : ℝ) ≤ (X : ℝ) / A := by
    refine le_trans ?_ hErr
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hnt, hnBad⟩ := mem_filter.mp hn
    obtain ⟨hnw, hnMod, _⟩ := mem_filter.mp hnt
    have hn6 : n % 6 = 4 := by
      simp only [rightResidues, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> omega
    exact mem_filter.mpr ⟨hnw, hn6, hnBad⟩
  have hBoth : ((goodRow X d a r).card : ℝ) +
      (((targets X d a r).filter (fun n => ¬ HasRepresentation n)).card : ℝ) =
      ((targets X d a r).card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := targets X d a r) HasRepresentation
  have hTwice : (X : ℝ) / (8 * (30 * (d : ℝ))) = 2 * ((X : ℝ) / A) := by
    dsimp [A]
    ring
  have hLower := targets_lower (a := a) hd hc hr hXD
  rw [hTwice] at hLower
  linarith only [hBad, hBoth, hLower]

private theorem remaining_card {r : ℕ} (hr : r ∈ rightResidues) :
    (rightResidues.erase r).card = 2 := by
  simp only [rightResidues, mem_insert, mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;> decide

private theorem two_classes_of_capacity {X d a B : ℕ} (hd : 0 < d) (hX : 0 < X)
    {K : ℝ} (hK : 0 < K) (hL₁ : 1 ≤ Real.log (X : ℝ))
    (hCount : ((ChenPrimesLE (2 * X)).card : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
      K * (X : ℝ) * (1 + Real.log (Real.log (X : ℝ))))
    (hGood : ∀ r ∈ rightResidues, (X : ℝ) / (16 * (30 * (d : ℝ))) ≤ ((goodRow X d a r).card : ℝ))
    (hFewSmall : 2 * (16 * (30 * (d : ℝ)) * K) * (1 + Real.log (Real.log (X : ℝ))) *
      ((exceptionalShifts d B).card : ℝ) ≤ (Real.log (X : ℝ)) ^ 2) :
    ∃ r ∈ rightResidues, ∃ s ∈ rightResidues, r ≠ s ∧
      (Real.log (X : ℝ)) ^ 2 ≤ 1920 * K * (d : ℝ) * (1 + Real.log (Real.log (X : ℝ))) *
        ((rightClass d a B (2 * X) r).card : ℝ) ∧
      (Real.log (X : ℝ)) ^ 2 ≤ 1920 * K * (d : ℝ) * (1 + Real.log (Real.log (X : ℝ))) *
        ((rightClass d a B (2 * X) s).card : ℝ) := by
  let F := 16 * (30 * (d : ℝ)) * K
  let H := (exceptionalShifts d B).card
  have hF : 0 < F := by dsimp [F]; positivity
  let L := Real.log (X : ℝ)
  let V := 1 + Real.log L
  let Q (r : ℕ) : ℝ := ((rightClass d a B (2 * X) r).card : ℝ)
  have hXPos : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  have hV : 0 < V := by dsimp [V, L]; linarith only [Real.log_nonneg hL₁]
  change 2 * F * V * (H : ℝ) ≤ L ^ 2 at hFewSmall
  have existsOther (r : ℕ) (hr : r ∈ rightResidues) : ∃ s ∈ rightResidues.erase r,
      L ^ 2 ≤ 4 * F * V * Q s := by
    let R := rightResidues.erase r
    let S := ∑ s ∈ R, Q s
    have hS₀ : 0 ≤ S := sum_nonneg (fun s _ => Nat.cast_nonneg _)
    have hCard : R.card = 2 := remaining_card hr
    have hCapacity : ((goodRow X d a r).card : ℝ) ≤
        ((ChenPrimesLE (2 * X)).card : ℝ) * ((H : ℝ) + S) := by
      dsimp only [H, S, R, Q]
      exact_mod_cast good_row_capacity (X := X) (a := a) (B := B) hd hr
    have hLower : (X : ℝ) ≤ (16 * (30 * (d : ℝ))) *
        (((ChenPrimesLE (2 * X)).card : ℝ) * ((H : ℝ) + S)) := by
      have h := (div_le_iff₀ (by positivity : 0 < 16 * (30 * (d : ℝ)))).mp
        ((hGood r hr).trans hCapacity)
      simpa only [mul_comm] using h
    have hSquare : L ^ 2 ≤ F * V * ((H : ℝ) + S) := by
      apply le_of_mul_le_mul_right _ hXPos
      have hA := mul_le_mul_of_nonneg_right hLower (sq_nonneg L)
      have hB := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hCount (add_nonneg (Nat.cast_nonneg H) hS₀))
        (by positivity : 0 ≤ 16 * (30 * (d : ℝ)))
      change (16 * (30 * (d : ℝ))) *
        (((ChenPrimesLE (2 * X)).card : ℝ) * L ^ 2 * ((H : ℝ) + S)) ≤
        (16 * (30 * (d : ℝ))) * ((K * (X : ℝ) * V) * ((H : ℝ) + S)) at hB
      change (X : ℝ) * L ^ 2 ≤ _ at hA
      dsimp only [F]
      nlinarith only [hA, hB]
    have hSumLarge : (H : ℝ) ≤ S := by
      apply le_of_mul_le_mul_left _ (mul_pos hF hV)
      nlinarith only [hFewSmall, hSquare]
    obtain ⟨s, hs, hsMax⟩ := exists_max_image R Q (card_pos.mp (by omega))
    have hSMax : S ≤ 2 * Q s := by
      calc
        S ≤ ∑ t ∈ R, Q s := sum_le_sum (fun t ht => hsMax t ht)
        _ = 2 * Q s := by simp [hCard, two_mul]
    refine ⟨s, hs, hSquare.trans ?_⟩
    have hTwo : (H : ℝ) + S ≤ 4 * Q s := by linarith only [hSumLarge, hSMax]
    have hScaled := mul_le_mul_of_nonneg_left hTwo (mul_nonneg hF.le hV.le)
    nlinarith only [hScaled]
  obtain ⟨r, hr, hQr⟩ := existsOther 11 (by decide)
  obtain ⟨s, hs, hQs⟩ := existsOther r (mem_erase.mp hr).2
  have hF' : 4 * F = 1920 * K * (d : ℝ) := by dsimp [F]; ring
  rw [hF'] at hQr hQs
  exact ⟨r, (mem_erase.mp hr).2, s, (mem_erase.mp hs).2, (mem_erase.mp hs).1.symm, hQr, hQs⟩

private theorem log_square_bound {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ 2 ≤ c * (X : ℝ) ^ δ := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2 hδ).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).bound hc
  filter_upwards [h] with X hX
  change ‖(Real.log (X : ℝ)) ^ (2 : ℝ)‖ ≤ c * ‖(X : ℝ) ^ δ‖ at hX
  rwa [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) δ)] at hX

/-- The required endpoint supply is uniform in all `a` and in growing `d` and `B` in the
displayed range. The frozen 39ed assertion is the only unproved premise. -/
theorem frozen_requires_two_residue_classes_uniform (hFrozen : FrozenClaim) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ d : ℕ, 0 < d → Nat.Coprime 30 d → ∀ a B : ℕ,
      960 * K * (d : ℝ) * (1 + Real.log (Real.log (X : ℝ))) *
        ((exceptionalShifts d B).card : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 →
      ∃ r ∈ rightResidues, ∃ s ∈ rightResidues, r ≠ s ∧
        (Real.log (X : ℝ)) ^ 2 ≤ 1920 * K * (d : ℝ) * (1 + Real.log (Real.log (X : ℝ))) *
          ((rightClass d a B (2 * X) r).card : ℝ) ∧
        (Real.log (X : ℝ)) ^ 2 ≤ 1920 * K * (d : ℝ) * (1 + Real.log (Real.log (X : ℝ))) *
          ((rightClass d a B (2 * X) s).card : ℝ) := by
  obtain ⟨K₀, _, hChen⟩ := chen_capacity_estimate
  obtain ⟨δ, C, hδ, _, hC, X₀, hWindow⟩ := hFrozen
  let K := max 1 K₀
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K, hK, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (max X₀ 16), hLog.eventually_ge_atTop 1, hChen,
    log_square_bound one_pos (show (0 : ℝ) < 1 / 480 by norm_num),
    log_square_bound hδ (by positivity : 0 < 1 / (480 * C))]
    with X hX hL hCount hSize hPow d hd hCoprime a B hFewSmall
  change 1 ≤ Real.log (X : ℝ) at hL
  let V := 1 + Real.log (Real.log (X : ℝ))
  let H := (exceptionalShifts d B).card
  have hXNat : 0 < X := by omega
  have hXPos : 0 < (X : ℝ) := Nat.cast_pos.mpr hXNat
  have hX₀ : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX16 : (16 : ℝ) ≤ X := by exact_mod_cast (le_max_right X₀ 16).trans hX
  have hV : 1 ≤ V := by dsimp [V]; linarith only [Real.log_nonneg hL]
  have hH : (1 : ℝ) ≤ H := by
    have hCards : (range 6).card ≤ H := card_le_card
      (fun _ hn => mem_union_left _ (mem_union_left _ hn))
    rw [card_range] at hCards
    exact_mod_cast (show 1 ≤ H by omega)
  have hBase : 1 ≤ 960 * K * V * (H : ℝ) := by
    have h₁ := one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 960) hK
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ hV) hH
  have hdLog : (d : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by
    have hD := mul_le_mul_of_nonneg_left hBase (Nat.cast_nonneg (α := ℝ) d)
    change (960 : ℝ) * K * (d : ℝ) * V * (H : ℝ) ≤ _ at hFewSmall
    nlinarith only [hD, hFewSmall]
  have hXD : 8 * (30 * d) + 8 ≤ X := by
    have hSize' : (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) / 480 := by
      simpa only [div_eq_mul_inv, one_mul, Real.rpow_one, mul_comm] using hSize
    have hRd : (8 : ℝ) * (30 * (d : ℝ)) + 8 ≤ X := by
      linarith only [hdLog, hSize', hX16]
    exact_mod_cast hRd
  have hBig : (16 : ℝ) * (30 * (d : ℝ)) * C ≤ (X : ℝ) ^ δ := by
    have h := hdLog.trans hPow
    have h' := (le_div_iff₀ (by positivity : 0 < 480 * C)).mp
      (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using h : (d : ℝ) ≤ (X : ℝ) ^ δ / (480 * C))
    nlinarith only [h']
  have hR : (X : ℝ) ^ (1 - δ) * (X : ℝ) ^ δ = X := by
    rw [← Real.rpow_add hXPos, sub_add_cancel, Real.rpow_one]
  have hError : C * (X : ℝ) ^ (1 - δ) ≤ (X : ℝ) / (16 * (30 * (d : ℝ))) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hProd := mul_le_mul_of_nonneg_left hBig (Real.rpow_nonneg hXPos.le (1 - δ))
    nlinarith only [hR, hProd]
  have hChen' : ((ChenPrimesLE (2 * X)).card : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
      K * (X : ℝ) * V := hCount.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hXPos.le)
      (zero_le_one.trans hV))
  refine two_classes_of_capacity hd hXNat hK' hL hChen'
    (good_row_lower_of_error hd hCoprime hXD ((hWindow X hX₀).trans hError)) ?_
  have hCeq : 2 * (16 * (30 * (d : ℝ)) * K) * V * (H : ℝ) =
      960 * K * (d : ℝ) * V * (H : ℝ) := by ring
  exact hCeq.le.trans hFewSmall

/-- For fixed `d`, each of two mod-30 classes supplies log-squared over log-log genuine endpoints
after excluding any fixed initial range and any prescribed residue modulo each prime dividing `d`. -/
theorem frozen_requires_two_residue_classes (hFrozen : FrozenClaim) {d : ℕ} (hd : 0 < d)
    (hc : Nat.Coprime 30 d) (a B : ℕ) :
    ∃ K > 0, ∀ᶠ X : ℕ in atTop, ∃ r ∈ rightResidues, ∃ s ∈ rightResidues, r ≠ s ∧
      (Real.log (X : ℝ)) ^ 2 ≤
        K * (1 + Real.log (Real.log (X : ℝ))) * ((rightClass d a B (2 * X) r).card : ℝ) ∧
      (Real.log (X : ℝ)) ^ 2 ≤
        K * (1 + Real.log (Real.log (X : ℝ))) * ((rightClass d a B (2 * X) s).card : ℝ) := by
  obtain ⟨K, hK, hUniform⟩ := frozen_requires_two_residue_classes_uniform hFrozen
  let H := (exceptionalShifts d B).card
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨1920 * K * (d : ℝ), by positivity, ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hUniform, hLog.eventually_ge_atTop (max 1 (960 * K * (d : ℝ) * (H : ℝ)))]
    with X hEst hLarge
  have hL : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hLarge)
  have hL' : 960 * K * (d : ℝ) * (H : ℝ) ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hLarge
  have hV : 1 + Real.log (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos hL]
  apply hEst d hd hc a B
  have hMult := mul_le_mul hL' hV (by linarith only [Real.log_nonneg (show 1 ≤ Real.log (X : ℝ) from
    (le_max_left _ _).trans hLarge)]) hL.le
  nlinarith only [hMult]

#print axioms frozen_requires_two_residue_classes
#print axioms frozen_requires_two_residue_classes_uniform

end Chen39RightResidueSupply
