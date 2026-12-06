import Mathlib

namespace Chen39DivisorThird

/-- If two factors have logarithms c and b, their four subproducts meet
every window of width w starting between zero and their total. -/
theorem four_subproducts {c b w l : ℝ}
    (hc : 0 ≤ c) (hcw : c < w) (hgap : b - c < w)
    (hl : 0 ≤ l) (hend : l ≤ b + c) :
    ∃ s : ℝ, (s = 0 ∨ s = c ∨ s = b ∨ s = b + c) ∧ l ≤ s ∧ s < l + w := by
  by_cases h0 : l = 0
  · exact ⟨0, Or.inl rfl, by linarith, by linarith⟩
  by_cases h1 : l ≤ c
  · exact ⟨c, Or.inr (Or.inl rfl), h1, by linarith⟩
  by_cases h2 : l ≤ b
  · exact ⟨b, Or.inr (Or.inr (Or.inl rfl)), h2, by linarith⟩
  exact ⟨b + c, Or.inr (Or.inr (Or.inr rfl)), hend, by linarith⟩

/-- The two inequalities for a complementary divisor in Proposition 6.6
give a single interval in the logarithm of the selected divisor. -/
theorem factor_window {t m s e : ℝ} :
    (t - s ≤ 1 - m - e ∧ t + s ≤ m - e) ↔
    (t + m - 1 + e ≤ s ∧ s ≤ m - t - e) := by
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- On a physical prime row, splitting a squarefree divisor into coprime
parts preserves exactly the shifted congruence. -/
theorem split_shifted_row {p w u v : ℕ} (hp : p + 2 = 5 * w)
    (huv : u.Coprime v) (h5 : (u * v).Coprime 5) :
    u * v ∣ w ↔ u ∣ p + 2 ∧ v ∣ p + 2 := by
  rw [hp]
  constructor
  · intro h
    have hprod : u * v ∣ 5 * w := h.trans (dvd_mul_left w 5)
    exact ⟨(dvd_mul_right u v).trans hprod, (dvd_mul_left v u).trans hprod⟩
  · rintro ⟨hu, hv⟩
    exact h5.dvd_of_dvd_mul_left (huv.mul_dvd_of_dvd_of_dvd hu hv)

#print axioms four_subproducts
#print axioms factor_window
#print axioms split_shifted_row

end Chen39DivisorThird
