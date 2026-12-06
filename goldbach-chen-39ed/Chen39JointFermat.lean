import Mathlib

namespace Chen39JointFermat

theorem four_primes_pass {a p q u v : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hu : u.Prime) (hv : v.Prime)
    (h₁ : p.Coprime q) (h₂ : (p*q).Coprime u) (h₃ : (p*q*u).Coprime v)
    (ha : a.Coprime (p*q*u*v)) :
    a ^ ((p-1)*(q-1)*(u-1)*(v-1)) ≡ 1 [MOD p*q*u*v] := by
  simpa only [Nat.totient_mul h₃, Nat.totient_mul h₂, Nat.totient_mul h₁,
    Nat.totient_prime hp, Nat.totient_prime hq, Nat.totient_prime hu,
    Nat.totient_prime hv] using Nat.ModEq.pow_totient ha

def rootsProduct (x r₁ r₂ r₃ r₄ : ℤ) : ℤ := (x-r₁)*(x-r₂)*(x-r₃)*(x-r₄)

theorem cofactor_root {h P m a b r₁ r₂ r₃ r₄ : ℤ} (hp : P ≡ 1 [ZMOD h])
    (hd : h ∣ rootsProduct (a*(P*m)+b) r₁ r₂ r₃ r₄) :
    h ∣ rootsProduct (a*m+b) r₁ r₂ r₃ r₄ := by
  have hx : a*(P*m)+b ≡ a*m+b [ZMOD h] := by
    simpa only [one_mul] using ((hp.mul_right m).mul_left a).add_right b
  have hprod := (((hx.sub_right r₁).mul (hx.sub_right r₂)).mul
    (hx.sub_right r₃)).mul (hx.sub_right r₄)
  exact Int.modEq_zero_iff_dvd.mp (hprod.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))

def rootsA (s x : ℤ) : Prop := x = 1 ∨ x = -5 ∨ x = -3 ∨ x = s-2
def rootsB (s x : ℤ) : Prop := x = 1 ∨ x = -5 ∨ x = 3 ∨ x = s-8

theorem exceptional_A {s m : ℤ} (hs : 11 < s) (hr : s % 30 = 17 ∨ s % 30 = 23) (hm : 1 < m) :
    (rootsA s m → 3 ∣ m ∨ 7 ∣ m) ∧ (rootsA s (m-6) → 3 ∣ m ∨ 7 ∣ m) ∧
    ¬rootsA s (5*m-8) ∧ ¬rootsA s (s*m-2) := by
  have hbig : s*m > s := by
    nlinarith [mul_pos (show 0 < s by omega) (show 0 < m-1 by omega)]
  unfold rootsA
  omega

theorem exceptional_B {s m : ℤ} (hs : 11 < s) (hr : s % 30 = 17 ∨ s % 30 = 23) (hm : 1 < m) :
    (rootsB s m → 3 ∣ m ∨ 7 ∣ m) ∧ (rootsB s (m-6) → 3 ∣ m ∨ 7 ∣ m) ∧
    ¬rootsB s (5*m-2) ∧ ¬rootsB s (s*m-8) := by
  have hbig : s*m > s := by
    nlinarith [mul_pos (show 0 < s by omega) (show 0 < m-1 by omega)]
  unfold rootsB
  omega

/-- A surviving nonconstant cofactor costs a second factor in the right progression. -/
theorem extra_stride {s m w a d : ℕ} (hsm : s.Coprime m) (hs : w*s ∣ d)
    (hm : a*m ∣ d) : s*m ∣ d :=
  hsm.mul_dvd_of_dvd_of_dvd ((dvd_mul_left s w).trans hs) ((dvd_mul_left m a).trans hm)

theorem residual_order_dvd {h k E : ℕ} (hg : 0 < h.gcd k) (hd : h ∣ k*E) :
    h / h.gcd k ∣ E := by
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _), Nat.mul_comm E k]
  exact hd

theorem multiplier_iff {h k E : ℕ} (hg : 0 < h.gcd E) :
    h ∣ k*E ↔ h / h.gcd E ∣ k := by
  constructor
  · intro hd
    exact residual_order_dvd hg (by simpa only [Nat.mul_comm E k] using hd)
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := Nat.gcd_dvd_right h E
    refine ⟨u*v, ?_⟩
    calc
      k*E = ((h / h.gcd E)*u) * (h.gcd E*v) := congrArg₂ (· * ·) hu hv
      _ = ((h / h.gcd E)*h.gcd E) * (u*v) := by ring
      _ = h*(u*v) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

#print axioms four_primes_pass
#print axioms cofactor_root
#print axioms exceptional_A
#print axioms exceptional_B
#print axioms extra_stride
#print axioms residual_order_dvd
#print axioms multiplier_iff

end Chen39JointFermat
