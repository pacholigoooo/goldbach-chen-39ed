import Mathlib.Data.Nat.ModEq

namespace ChenAdmissibleResidueLift

private theorem compatibility_at_six :
    ∀ (g : Fin 7) (r : Fin 6), (g : ℕ) ∣ 6 →
      ((r : ℕ) * ((r : ℕ) + 2)).Coprime (g : ℕ) →
      (r : ℕ) ≡ 5 [MOD (g : ℕ)] := by
  decide

/-- A twin-admissible class modulo `d` lifts to a twin-admissible class
modulo `d.lcm 6` whose members are all `5` modulo `6`. -/
theorem exists_lift_mod_six {d a : ℕ} (hd : 0 < d) (ha : a < d)
    (hadm : (a * (a + 2)).Coprime d) :
    ∃ A < d.lcm 6, A % d = a ∧ A % 6 = 5 ∧ (A * (A + 2)).Coprime (d.lcm 6) := by
  let g := d.gcd 6
  have hg_d : g ∣ d := Nat.gcd_dvd_left d 6
  have hg_six : g ∣ 6 := Nat.gcd_dvd_right d 6
  let r := a % 6
  have har : a ≡ r [MOD g] := (Nat.mod_modEq a 6).symm.of_dvd hg_six
  have hr : (r * (r + 2)).Coprime g := by
    unfold Nat.Coprime
    rw [← (har.mul (har.add_right 2)).gcd_eq]
    exact hadm.coprime_dvd_right hg_d
  have hcompat : a ≡ 5 [MOD d.gcd 6] :=
    har.trans (compatibility_at_six
      ⟨g, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hg_six)⟩
      ⟨r, Nat.mod_lt a (by decide)⟩ hg_six hr)
  let A := Nat.chineseRemainder' hcompat
  have hA_d : (A : ℕ) ≡ a [MOD d] := A.prop.1
  have hA_six : (A : ℕ) ≡ 5 [MOD 6] := A.prop.2
  have hc_d : ((A : ℕ) * ((A : ℕ) + 2)).Coprime d := by
    unfold Nat.Coprime
    rw [(hA_d.mul (hA_d.add_right 2)).gcd_eq]
    exact hadm
  have hc_six : ((A : ℕ) * ((A : ℕ) + 2)).Coprime 6 := by
    unfold Nat.Coprime
    rw [(hA_six.mul (hA_six.add_right 2)).gcd_eq]
    decide
  exact ⟨A, Nat.chineseRemainder'_lt_lcm hcompat hd.ne' (by decide),
    by simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using hA_d, hA_six,
    (hc_d.mul_right hc_six).coprime_dvd_right (Nat.lcm_dvd_mul d 6)⟩

end ChenAdmissibleResidueLift
