import Chen39CofactorP4Hybrid

namespace Chen39CofactorP3Radii

open Filter Finset Chen39CofactorP4Hybrid Chen39LinearSieveAudit
open scoped Topology

noncomputable section

def richertBase (X : ℕ) : ℕ := ⌈(X : ℝ) ^ (1 / 108 : ℝ)⌉₊
def lowerCut (B : ℕ) : ℕ := B ^ 16
def lowerLevel (B : ℕ) : ℕ := B ^ 48
def loExp (i : Fin 5) : ℕ := 16 + 4 * i.val
def hiExp (i : Fin 5) : ℕ := 20 + 4 * i.val
def upperExp (i : Fin 5) : ℕ := 14 - 2 * i.val
def upperCut (B : ℕ) (i : Fin 5) : ℕ := B ^ upperExp i
def upperLevel (B : ℕ) (i : Fin 5) : ℕ := upperCut B i ^ 2
def blockWeight (i : Fin 5) : ℝ := 1 - (loExp i : ℝ) / 36

def marks (B : ℕ) (i : Fin 5) : Finset ℕ :=
  (Ico (B ^ loExp i) (B ^ hiExp i)).filter Nat.Prime

def markedBand (B : ℕ) : Finset ℕ := (Ico (lowerCut B) (B ^ 36)).filter Nat.Prime

theorem upper_exp_pos (i : Fin 5) : 1 ≤ upperExp i := by
  unfold upperExp
  have := i.isLt
  omega

theorem upper_exp_lt_lower (i : Fin 5) : upperExp i < 16 := by
  unfold upperExp
  omega

theorem block_weight_bounds (i : Fin 5) : 0 ≤ blockWeight i ∧ blockWeight i ≤ 1 := by
  have hlo : loExp i ≤ 36 := by unfold loExp; have := i.isLt; omega
  unfold blockWeight
  exact ⟨sub_nonneg.mpr ((div_le_one (by norm_num)).mpr (by exact_mod_cast hlo)),
    sub_le_self _ (by positivity)⟩

theorem smaller_upper_cut {B : ℕ} (hB : 2 ≤ B) (i : Fin 5) : upperCut B i < lowerCut B :=
  Nat.pow_lt_pow_right (by omega) (upper_exp_lt_lower i)

theorem upper_level_exp (B : ℕ) (i : Fin 5) : upperLevel B i = B ^ (48 - hiExp i) := by
  rw [upperLevel, upperCut, ← pow_mul]
  congr 1
  unfold upperExp hiExp
  have := i.isLt
  omega

theorem mem_marks {B p : ℕ} {i : Fin 5} :
    p ∈ marks B i ↔ p.Prime ∧ B ^ loExp i ≤ p ∧ p < B ^ hiExp i := by
  simp only [marks, mem_filter, mem_Ico]
  tauto

theorem mark_le_total_level {B r : ℕ} {i : Fin 5} (hr : r ∈ marks B i) :
    upperLevel B i * r ≤ lowerLevel B := by
  have hi : hiExp i ≤ 48 := by unfold hiExp; have := i.isLt; omega
  rw [upper_level_exp, lowerLevel]
  calc
    _ ≤ B ^ (48 - hiExp i) * B ^ hiExp i := Nat.mul_le_mul_left _ (mem_marks.mp hr).2.2.le
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi]

theorem mark_ge_lower_cut {B r : ℕ} (hB : 2 ≤ B) {i : Fin 5} (hr : r ∈ marks B i) :
    lowerCut B ≤ r := by
  exact (Nat.pow_le_pow_right (by omega : 0 < B) (by unfold loExp; omega)).trans (mem_marks.mp hr).2.1

theorem marked_subset {B : ℕ} (hB : 2 ≤ B) (i : Fin 5) : marks B i ⊆ markedBand B := by
  intro r hr
  obtain ⟨hrP, _, hrH⟩ := mem_marks.mp hr
  have hh : hiExp i ≤ 36 := by unfold hiExp; have := i.isLt; omega
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨mark_ge_lower_cut hB hr,
    hrH.trans_le (Nat.pow_le_pow_right (by omega) hh)⟩, hrP⟩

theorem marked_cover (B : ℕ) (hB : 2 ≤ B) : univ.biUnion (marks B) = markedBand B := by
  ext r
  constructor
  · intro hr
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hr
    exact marked_subset hB i hi
  · intro hr
    obtain ⟨hR, hP⟩ := mem_filter.mp hr
    obtain ⟨hLo, hHi⟩ := mem_Ico.mp hR
    by_cases h₂₀ : r < B ^ 20
    · exact mem_biUnion.mpr ⟨0, mem_univ _, mem_marks.mpr ⟨hP, hLo, h₂₀⟩⟩
    by_cases h₂₄ : r < B ^ 24
    · exact mem_biUnion.mpr ⟨1, mem_univ _, mem_marks.mpr ⟨hP, le_of_not_gt h₂₀, h₂₄⟩⟩
    by_cases h₂₈ : r < B ^ 28
    · exact mem_biUnion.mpr ⟨2, mem_univ _, mem_marks.mpr ⟨hP, le_of_not_gt h₂₄, h₂₈⟩⟩
    by_cases h₃₂ : r < B ^ 32
    · exact mem_biUnion.mpr ⟨3, mem_univ _, mem_marks.mpr ⟨hP, le_of_not_gt h₂₈, h₃₂⟩⟩
    exact mem_biUnion.mpr ⟨4, mem_univ _, mem_marks.mpr ⟨hP, le_of_not_gt h₃₂, hHi⟩⟩

theorem marked_disjoint {B : ℕ} (hB : 2 ≤ B) : Pairwise (fun i j : Fin 5 => Disjoint (marks B i) (marks B j)) := by
  intro i j hij
  have h {v w : Fin 5} (hv : v < w) : Disjoint (marks B v) (marks B w) := by
    rw [disjoint_left]
    intro r hr hs
    have he : hiExp v ≤ loExp w := by
      have hNat : v.val < w.val := hv
      unfold hiExp loExp
      omega
    exact ((mem_marks.mp hr).2.2.trans_le (Nat.pow_le_pow_right (by omega) he)).not_ge (mem_marks.mp hs).2.1
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h hlt
  · exact (h hgt).symm

theorem richertBase_tendsto : Tendsto richertBase atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have h := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 108)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (k : ℝ)
  filter_upwards [h] with X hX
  exact Nat.cast_le.mp (hX.trans (Nat.le_ceil _))

theorem eventually_richert_radii (K : ℕ) : ∀ᶠ X : ℕ in atTop,
    let B := richertBase X
    let y := lowCut X K
    2 ≤ B ∧ 8 ≤ y ∧ y < B ∧ X ≤ B ^ 108 ∧ lowerCut B ≤ X / 6 ∧
      210 * y ^ (8 * (K + 2)) * lowerLevel B ≤ ⌊(X : ℝ) ^ (9 / 20 : ℝ)⌋₊ := by
  let cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hY := ((tendsto_rpow_atTop (lowExponent_pos K)).comp cast).eventually_ge_atTop (8 : ℝ)
  have hFit := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 11 / 3600)).comp cast).eventually_ge_atTop
    ((210 : ℝ) * 2 ^ (48 : ℕ))
  have hShort := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 9)).comp cast).eventually_ge_atTop
    ((6 : ℝ) * 2 ^ (48 : ℕ))
  filter_upwards [richertBase_tendsto.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ), hY, hFit, hShort] with
    X hB hX hY hFit hShort B y
  have hx : (1 : ℝ) < X := Nat.one_lt_cast.mpr (by omega)
  have hx₀ : 0 < (X : ℝ) := zero_lt_one.trans hx
  have hy : 8 ≤ y := Nat.le_floor hY
  have hκ : lowExponent K < 1 / 108 := by
    unfold lowExponent
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [Nat.cast_nonneg (α := ℝ) K]
  have hYle : (y : ℝ) ≤ (X : ℝ) ^ lowExponent K := Nat.floor_le (by positivity)
  have hBge : (X : ℝ) ^ (1 / 108 : ℝ) ≤ (B : ℝ) := Nat.le_ceil _
  have hLt : y < B := Nat.cast_lt.mp (hYle.trans_lt
    ((Real.rpow_lt_rpow_of_exponent_lt hx hκ).trans_le hBge))
  have hX_B : X ≤ B ^ 108 := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    calc
      (X : ℝ) = ((X : ℝ) ^ (1 / 108 : ℝ)) ^ (108 : ℕ) := by
        rw [← Real.rpow_mul_natCast hx₀.le]
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hBge _
  have hBwide : (B : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 108 : ℝ) := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hx₀.le (1 / 108))
    change (B : ℝ) < (X : ℝ) ^ (1 / 108 : ℝ) + 1 at h
    have hone := Real.one_le_rpow hx.le (by norm_num : (0 : ℝ) ≤ 1 / 108)
    linarith only [h, hone]
  have hD : (lowerLevel B : ℝ) ≤ (2 : ℝ) ^ (48 : ℕ) * (X : ℝ) ^ (4 / 9 : ℝ) := calc
    _ = (B : ℝ) ^ 48 := Nat.cast_pow _ _
    _ ≤ (2 * (X : ℝ) ^ (1 / 108 : ℝ)) ^ (48 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hBwide _
    _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hx₀.le]; norm_num
  have hWindow : lowerCut B ≤ X / 6 := by
    have hNat : lowerCut B ≤ lowerLevel B := Nat.pow_le_pow_right (by omega) (by decide)
    have hLtReal : 6 * (lowerCut B : ℝ) ≤ X := calc
      _ ≤ 6 * ((2 : ℝ) ^ (48 : ℕ) * (X : ℝ) ^ (4 / 9 : ℝ)) :=
        mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hNat).trans hD) (by norm_num)
      _ = (6 * (2 : ℝ) ^ (48 : ℕ)) * (X : ℝ) ^ (4 / 9 : ℝ) := by ring
      _ ≤ (X : ℝ) ^ (5 / 9 : ℝ) * (X : ℝ) ^ (4 / 9 : ℝ) :=
        mul_le_mul_of_nonneg_right hShort (by positivity)
      _ = _ := by rw [← Real.rpow_add hx₀]; norm_num
    have hBound : 6 * lowerCut B ≤ X := by exact_mod_cast hLtReal
    omega
  have hE : ((y ^ (8 * (K + 2)) : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 400 : ℝ) := calc
    _ = (y : ℝ) ^ (8 * (K + 2)) := Nat.cast_pow _ _
    _ ≤ ((X : ℝ) ^ lowExponent K) ^ (8 * (K + 2)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hYle _
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx₀.le, mul_comm (lowExponent K), lowExponent_budget K]
  refine ⟨hB, hy, hLt, hX_B, hWindow, ?_⟩
  apply Nat.le_floor
  push_cast
  simp only [Nat.cast_pow] at hE
  calc
    _ ≤ 210 * (X : ℝ) ^ (1 / 400 : ℝ) * ((2 : ℝ) ^ (48 : ℕ) * (X : ℝ) ^ (4 / 9 : ℝ)) := by gcongr
    _ = (210 * (2 : ℝ) ^ (48 : ℕ)) * ((X : ℝ) ^ (1 / 400 : ℝ) * (X : ℝ) ^ (4 / 9 : ℝ)) := by ring
    _ ≤ (X : ℝ) ^ (11 / 3600 : ℝ) * ((X : ℝ) ^ (1 / 400 : ℝ) * (X : ℝ) ^ (4 / 9 : ℝ)) :=
      mul_le_mul_of_nonneg_right hFit (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]; norm_num

#print axioms marked_cover
#print axioms marked_disjoint
#print axioms eventually_richert_radii

end
end Chen39CofactorP3Radii
