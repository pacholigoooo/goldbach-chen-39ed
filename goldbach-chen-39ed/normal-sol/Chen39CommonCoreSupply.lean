import Chen39CommonCoreCount

namespace Chen39CommonCoreSupply

open Finset Filter Sol39ChenObstruction Chen39Third Chen39CommonCoreCount
open Chen39HardPairGeometry (Witness)
open scoped Classical Topology

noncomputable section

def regularMultiplicity (X n : ℕ) : ℕ :=
  ((activeStock X).filter (fun u => n ∈ fiber X u)).card

/-- Count distinct cores attached to a target, and count the exceptional shift once. -/
def multiplicity (X n : ℕ) : ℕ :=
  regularMultiplicity X n + if n ∈ fiveTargets X then 1 else 0

theorem multiplicity_pos_iff (X n : ℕ) : 0 < multiplicity X n ↔ n ∈ Good X := by
  rw [good_eq_union]
  by_cases h : n ∈ fiveTargets X
  · simp [multiplicity, h]
  · simp only [multiplicity, regularMultiplicity, h, ite_false, Nat.add_zero,
      mem_union, false_or, card_pos]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨huA, hn⟩ := mem_filter.mp hu
      exact mem_biUnion.mpr ⟨u, huA, hn⟩
    · intro hn
      obtain ⟨u, huA, hn⟩ := mem_biUnion.mp hn
      exact ⟨u, mem_filter.mpr ⟨huA, hn⟩⟩

private theorem multiplicity_zero_of_not_good {X n : ℕ} (h : n ∉ Good X) :
    multiplicity X n = 0 :=
  Nat.eq_zero_of_not_pos (fun hh => h ((multiplicity_pos_iff X n).mp hh))

private theorem sum_eq_good (X : ℕ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ n ∈ Candidates X, f (multiplicity X n)) =
      ∑ n ∈ Good X, f (multiplicity X n) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro n _ h
  rw [multiplicity_zero_of_not_good h, Nat.cast_zero, hf]

def firstMoment (X : ℕ) : ℝ := ∑ n ∈ Candidates X, (multiplicity X n : ℝ)

def secondMoment (X : ℕ) : ℝ := ∑ n ∈ Candidates X, (multiplicity X n : ℝ) ^ 2

theorem card_le_firstMoment (X : ℕ) : ((Good X).card : ℝ) ≤ firstMoment X := by
  unfold firstMoment
  rw [show (∑ n ∈ Candidates X, (multiplicity X n : ℝ)) =
    ∑ n ∈ Good X, (multiplicity X n : ℝ) from sum_eq_good X id rfl]
  calc
    _ = ∑ _n ∈ Good X, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum (fun n hn => by
      exact_mod_cast Nat.succ_le_of_lt ((multiplicity_pos_iff X n).mpr hn))

theorem firstMoment_sq_le_card_mul_secondMoment (X : ℕ) :
    firstMoment X ^ 2 ≤ ((Good X).card : ℝ) * secondMoment X := by
  unfold firstMoment secondMoment
  rw [show (∑ n ∈ Candidates X, (multiplicity X n : ℝ)) =
    ∑ n ∈ Good X, (multiplicity X n : ℝ) from sum_eq_good X id rfl]
  rw [show (∑ n ∈ Candidates X, (multiplicity X n : ℝ) ^ 2) =
    ∑ n ∈ Good X, (multiplicity X n : ℝ) ^ 2 from sum_eq_good X (fun z => z ^ 2) (by norm_num)]
  simpa [mul_comm] using
    (sum_mul_sq_le_sq_mul_sq (Good X) (fun _ => (1 : ℝ)) (fun n => (multiplicity X n : ℝ)))

/-- A signed lower-tail estimate suffices. All actual representations with
the same core at the same target need contribute only one unit in the test. -/
theorem bad_card_mul_sq_le_lowerTail {X : ℕ} {m : ℝ} (hm : 0 < m)
    {M : ℕ → ℝ} (hM : ∀ n ∈ Candidates X, m ≤ M n) :
    ((Bad X).card : ℝ) * m ^ 2 ≤
      ∑ n ∈ Candidates X, (max 0 (M n - (multiplicity X n : ℝ))) ^ 2 := by
  calc
    _ = ∑ _n ∈ Bad X, m ^ 2 := by simp
    _ ≤ ∑ n ∈ Bad X, (max 0 (M n - (multiplicity X n : ℝ))) ^ 2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hT, hBad⟩ := mem_filter.mp hn
      have hz := multiplicity_zero_of_not_good (X := X) (fun h => hBad (mem_filter.mp h).2)
      have hLower := hM n hT
      rw [hz, Nat.cast_zero, sub_zero, max_eq_right (hm.le.trans hLower)]
      exact pow_le_pow_left₀ hm.le hLower 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

theorem bad_card_le_of_lowerTail {X : ℕ} {m E : ℝ} (hm : 0 < m)
    {M : ℕ → ℝ} (hM : ∀ n ∈ Candidates X, m ≤ M n)
    (hTail : (∑ n ∈ Candidates X, (max 0 (M n - (multiplicity X n : ℝ))) ^ 2) ≤
      E * m ^ 2) : ((Bad X).card : ℝ) ≤ E :=
  le_of_mul_le_mul_right ((bad_card_mul_sq_le_lowerTail hm hM).trans hTail) (by positivity)

def regularMass (X : ℕ) : ℕ := ∑ n ∈ Candidates X, regularMultiplicity X n

theorem regularMass_eq_fibers (X : ℕ) :
    regularMass X = ∑ u ∈ activeStock X, (fiber X u).card := by
  have hFilter (u : ℕ) : (Candidates X).filter (fun n => n ∈ fiber X u) = fiber X u := by
    have hSub : fiber X u ⊆ Candidates X := union_subset (filter_subset _ _) (filter_subset _ _)
    ext n
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hSub h, h⟩⟩
  unfold regularMass regularMultiplicity
  calc
    _ = ∑ n ∈ Candidates X, ∑ u ∈ activeStock X, (if n ∈ fiber X u then 1 else 0) :=
      sum_congr rfl (fun n _ => (sum_boole (fun u => n ∈ fiber X u) (activeStock X)).symm)
    _ = ∑ u ∈ activeStock X, ∑ n ∈ Candidates X, (if n ∈ fiber X u then 1 else 0) :=
      sum_comm
    _ = _ := sum_congr rfl (fun u _ => (sum_boole (fun n => n ∈ fiber X u) _).trans (congrArg card (hFilter u)))

private theorem shift_card_le (X q : ℕ) :
    ((Candidates X).filter (fun n => Witness n q)).card ≤ (ChenPrimesLE (2 * X)).card := by
  apply card_le_card_of_injOn (fun n : ℕ => n - q)
  · intro n hn
    obtain ⟨hT, hw⟩ := mem_filter.mp hn
    have hX := (mem_Icc.mp (mem_filter.mp hT).1).2
    exact mem_chenPrimesLE.mpr ⟨(Nat.sub_le n q).trans hX, hw.2.1⟩
  · intro m hm n hn heq
    have hmQ := ((mem_filter.mp hm).2 : Witness m q).1
    have hnQ := ((mem_filter.mp hn).2 : Witness n q).1
    dsimp at heq
    omega

theorem regularMass_capacity (X : ℕ) :
    regularMass X ≤ 2 * (activeStock X).card * (ChenPrimesLE (2 * X)).card := by
  rw [regularMass_eq_fibers]
  let P := (ChenPrimesLE (2 * X)).card
  calc
    _ ≤ ∑ _u ∈ activeStock X, (P + P) := by
      apply sum_le_sum
      intro u _
      exact (card_union_le _ _).trans (Nat.add_le_add (shift_card_le X _) (shift_card_le X _))
    _ = _ := by simp [P]; ring

/-- Near-linear core supply follows from a lower bound for the total number of
genuine, deduplicated target-core incidences. -/
theorem near_linear_core_of_regularMass {a : ℝ}
    (hMass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) ^ (2 : ℕ) ≤ (regularMass X : ℝ) * Real.log (X : ℝ) ^ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * (X : ℝ) ≤
      ((cores X).card : ℝ) * Real.log (X : ℝ) ^ (a - 2) *
        (1 + Real.log (Real.log (X : ℝ))) := by
  apply Chen39CoreSumsetCapacity.near_linear_core_of_total _ hMass
  apply Eventually.of_forall
  intro X
  have hCard := card_le_card (active_subset_core X)
  exact_mod_cast (regularMass_capacity X).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hCard))

/-- The same average hypothesis lower-bounds cores that have an actual lift
on at least one of the two right branches. -/
theorem near_linear_active_of_regularMass {a : ℝ}
    (hMass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c * (X : ℝ) ^ (2 : ℕ) ≤ (regularMass X : ℝ) * Real.log (X : ℝ) ^ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * (X : ℝ) ≤
      ((activeStock X).card : ℝ) * Real.log (X : ℝ) ^ (a - 2) *
        (1 + Real.log (Real.log (X : ℝ))) := by
  apply Chen39CoreSumsetCapacity.near_linear_stock_of_total _ hMass
  apply Eventually.of_forall
  intro X
  exact_mod_cast regularMass_capacity X

end

end Chen39CommonCoreSupply
