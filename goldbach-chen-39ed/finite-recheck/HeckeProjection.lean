import Mathlib

namespace Chen39HeckeProjection

theorem one_factor_affine {F : Type*} [CommRing F] (a v r c : F) :
    a * (r + c) = v * r + 2 ↔ (a - v) * r = 2 - c * a := by
  constructor <;> intro h <;> linear_combination h

theorem zero_slope {F : Type*} [Field F] (a v c : F) (h2 : (2 : F) ≠ 0)
    (hc : c = 0 ∨ c = 2) (hSlope : a - v = 0) (hConstant : 2 - c * a = 0) :
    c = 2 ∧ a = 1 ∧ v = 1 := by
  rcases hc with hc | hc
  · subst c
    simp [h2] at hConstant
  · subst c
    have hz : 2 * (1-a) = 0 := by linear_combination hConstant
    have ha : 1-a = 0 := (mul_eq_zero.mp hz).resolve_left h2
    exact ⟨rfl, (sub_eq_zero.mp ha).symm, (sub_eq_zero.mp hSlope).symm.trans
      (sub_eq_zero.mp ha).symm⟩

theorem anisotropic_scalar {F : Type*} [Field F] (u x y : F)
    (hn : ¬ ∃ z : F, z^2 = u) : x^2 - u*y^2 = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hy : y = 0 := by
      by_contra hy
      apply hn
      refine ⟨x/y, ?_⟩
      rw [div_pow]
      exact (div_eq_iff (pow_ne_zero 2 hy)).2 (sub_eq_zero.mp h)
    subst y
    simpa using h
  · rintro ⟨rfl, rfl⟩
    simp

theorem five_scalar :
    ∀ x y : ZMod 5, x^2 - 2*y^2 = 0 ↔ x = 0 ∧ y = 0 := by decide

theorem short_window_margin :
    (1:ℚ)/247 - 1/744 - 1/762 = 32491/23338536 ∧
    0 < (1:ℚ)/247 - 1/744 - 1/762 := by norm_num

theorem normalized_line_first_coordinate {F : Type*} [Field F]
    (v w a b : F) (hv : v ≠ 0) (h2 : (2 : F) ≠ 0)
    (h : ∀ x y : F, v*x+a*y = 2 → w*x+b*y = 2) : v = w := by
  have hpt : v*((2:F)/v)+a*0=2 := by
    simp only [mul_zero, add_zero]
    field_simp
  have he := h ((2:F)/v) 0 hpt
  simp only [mul_zero, add_zero] at he
  field_simp at he
  exact he.symm

theorem square_step (r k a : ℤ) (h1 : 6 ∣ r+1) (h2 : 6 ∣ r*k+a) :
    36 ∣ r^2*k+(r+1)*a-(-r*k) := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  use u*v
  calc
    r^2*k+(r+1)*a-(-r*k) = (r+1)*(r*k+a) := by ring
    _ = 36*(u*v) := by rw [hu, hv]; ring

theorem projected_determinant {F : Type*} [CommRing F] (a₀ a₆ b₀ b₆ u₀ u₆ : F)
    (h₀ : a₀*u₀=1) (h₆ : a₆*u₆=1) (hgap : a₆*b₆-a₀*b₀=6) :
    b₆*u₀-b₀*u₆-6*u₀*u₆=0 := by
  linear_combination u₀*u₆*hgap - b₆*u₀*h₆ + b₀*u₆*h₀

theorem rational_gap_divisor (q u v : ℤ) (h : (q+6)*u=q*v+6*u*v) :
    (u-v)*(q+6*u)=6*u*(u-1) := by linear_combination h

theorem rational_gap_descends (q u v : ℤ) (hq : 0 ≤ q) (hu : 1 < u)
    (h : (q+6)*u=q*v+6*u*v) : v < u := by
  by_contra! hv
  have h₁ : 0 ≤ q*(v-u) := mul_nonneg hq (sub_nonneg.mpr hv)
  have h₂ : 0 ≤ u*(v-u) := mul_nonneg (by omega) (sub_nonneg.mpr hv)
  have h₃ : 0 < u*(u-1) := mul_pos (by omega) (by omega)
  nlinarith

theorem tagged_family (h r : ℤ) : (1+h*r)*(r+6)-(1+h*(r+6))*r=6 := by ring

theorem tagged_margin : (998551220000-702216477340-274450628812-16080117314-5468883011 : ℚ)
    / 1000000000000 > 33 / 100000 := by norm_num

theorem ordered_band_forces_units (q u v y H : ℤ) (hH : 0 ≤ H) (hq : H < q)
    (hy : 2 ≤ y) (hu : u = 1 ∨ y ≤ u) (hv : 1 ≤ v) (huv : u ≤ v)
    (hcap : H < 6*y*(y-1)) (hbody : -H ≤ (q+6)*u-q*v-6*u*v) :
    u = 1 ∧ v = 1 := by
  have hu₁ : 1 ≤ u := by omega
  have heq : v = u := by
    by_contra hne
    have h₁ : 0 ≤ q*(v-u-1) := mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ u*(v-1) := mul_nonneg (by omega) (by omega)
    nlinarith
  subst v
  rcases hu with hunit | hrough
  · exact ⟨hunit, hunit⟩
  · have h₁ : 0 ≤ (u-y)*(u+y-1) := mul_nonneg (by omega) (by omega)
    nlinarith

end Chen39HeckeProjection
