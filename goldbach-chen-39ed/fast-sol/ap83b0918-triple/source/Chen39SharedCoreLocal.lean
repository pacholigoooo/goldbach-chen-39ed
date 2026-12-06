import Chen39SharedCoreFourier

namespace Chen39ModFiveAP83

open Finset

/-- The final constant term is either that of the lower or upper arm. -/
def outerConstant : Bool → ℤ
  | false => -8
  | true => 4

def forbiddenRoots (upper : Bool) (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.filter (fun u => u = 0 ∨ (5 : ZMod p) * u - 2 = 0 ∨
    5 * u + (outerConstant upper : ZMod p) = 0)

theorem forbidden_two (upper : Bool) : (forbiddenRoots upper 2).card = 1 := by
  cases upper <;> decide

theorem forbidden_three (upper : Bool) : (forbiddenRoots upper 3).card = 2 := by
  cases upper <;> decide

theorem forbidden_five (upper : Bool) : (forbiddenRoots upper 5).card = 1 := by
  cases upper <;> decide

private theorem card_three_roots {p : ℕ} (r : ZMod p) (h2 : (2 : ZMod p) ≠ 0)
    (hr : r ≠ 0) (hr₂ : r ≠ 2) :
    (insert (0 : ZMod p) (insert 2 {r}) : Finset (ZMod p)).card = 3 := by
  rw [card_insert_of_notMem (by simp [Ne.symm h2,Ne.symm hr]),
    card_insert_of_notMem (by simp [Ne.symm hr₂]),card_singleton]

theorem forbidden_large (upper : Bool) {p : ℕ} [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    (forbiddenRoots upper p).card = 3 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdvd (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt hn hlt) ((ZMod.natCast_eq_zero_iff n p).mp h)
  have h₂ : (2 : ZMod p) ≠ 0 := hdvd 2 (by decide) (by omega)
  have h₄ : (4 : ZMod p) ≠ 0 := hdvd 4 (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := hdvd 5 (by decide) (by omega)
  have h₆ : (6 : ZMod p) ≠ 0 := hdvd 6 (by decide) (by omega)
  have h₈ : (8 : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 8 p).mp he
    have h := hp.dvd_of_dvd_pow (show p ∣ (2 : ℕ)^3 from hd)
    exact h₂ ((ZMod.natCast_eq_zero_iff 2 p).mpr h)
  let r : ZMod p := -(outerConstant upper : ZMod p)
  let s : Finset (ZMod p) := insert 0 (insert 2 {r})
  have hmem (u : ZMod p) : u ∈ forbiddenRoots upper p ↔ (5 : ZMod p) * u ∈ s := by
    simp [forbiddenRoots,s,r,sub_eq_zero,add_eq_zero_iff_eq_neg,mul_eq_zero,h₅]
  have hinj : Function.Injective (fun u : ZMod p => (5 : ZMod p) * u) :=
    fun _ _ h => mul_left_cancel₀ h₅ h
  have himage : (forbiddenRoots upper p).image (fun u => (5 : ZMod p) * u) = s := by
    apply Finset.ext
    intro y
    constructor
    · rintro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact (hmem u).mp hu
    · intro hy
      let u : ZMod p := (5 : ZMod p)⁻¹ * y
      have hu : (5 : ZMod p) * u = y := by
        dsimp [u]
        rw [← mul_assoc,mul_inv_cancel₀ h₅,one_mul]
      exact mem_image.mpr ⟨u,(hmem u).mpr (hu.symm ▸ hy),hu⟩
  have hr₀ : r ≠ 0 := by
    cases upper
    · simpa [r,outerConstant] using h₈
    · simpa [r,outerConstant] using h₄
  have hr₂ : r ≠ 2 := by
    cases upper
    · intro h
      have he : (8 : ZMod p) = 2 := by simpa [r,outerConstant] using h
      apply h₆
      calc
        (6 : ZMod p) = 8 - 2 := by ring
        _ = 0 := by rw [he,sub_self]
    · intro h
      have he : -(4 : ZMod p) = 2 := by simpa [r,outerConstant] using h
      apply h₆
      calc
        (6 : ZMod p) = 2 - (-4) := by ring
        _ = 0 := by rw [he,sub_self]
  rw [← card_image_of_injective _ hinj,himage]
  exact card_three_roots r h₂ hr₀ hr₂

noncomputable def tripleLocalFactor (upper : Bool) (p : ℕ) [NeZero p] : ℝ :=
  (1 - (forbiddenRoots upper p).card / (p : ℝ)) / (1 - 1/(p : ℝ))^3

theorem small_triple_local_factors (upper : Bool) :
    tripleLocalFactor upper 2 = 4 ∧ tripleLocalFactor upper 3 = 9/8 ∧
      tripleLocalFactor upper 5 = 25/16 := by
  norm_num [tripleLocalFactor,forbidden_two,forbidden_three,forbidden_five]

theorem large_triple_local_factor (upper : Bool) {p : ℕ} [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p) :
    tripleLocalFactor upper p = (1 - 3/(p : ℝ)) / (1 - 1/(p : ℝ))^3 := by
  rw [tripleLocalFactor,forbidden_large upper hp h7]
  norm_num

#print axioms forbidden_large
#print axioms small_triple_local_factors
#print axioms large_triple_local_factor

end Chen39ModFiveAP83
