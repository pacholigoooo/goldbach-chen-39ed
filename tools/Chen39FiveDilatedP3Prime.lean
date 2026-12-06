import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-! A one-sided short-divisor prime test on squarefree P3. -/

namespace Chen39FiveDilatedP3Prime

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

def shortMobius (C n : ℕ) : ℤ := ∑ d ∈ n.divisors, if d≤C then μ d else 0

private theorem sum_coprime_divisors {a b : ℕ} (h : a.Coprime b) (f : ℕ → ℤ) :
    (∑ d ∈ (a*b).divisors, f d) = ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, f (x*y) := by
  let g (p : ℕ × ℕ) := f (p.1*p.2)
  calc
    _ = ∑ x ∈ (a.divisors ×ˢ b.divisors).attach, g x.1 := by
      rw [h.divisors_mul,sum_map]
      rfl
    _ = ∑ x ∈ a.divisors ×ˢ b.divisors, g x := sum_attach _ g
    _ = _ := sum_product ..

theorem shortMobius_prime {C p : ℕ} (hp : p.Prime) (hC : 1≤C) (hP : C<p) : shortMobius C p=1 := by
  rw [shortMobius,hp.divisors,sum_pair hp.ne_one.symm,ite_eq_left hC,ite_eq_right (not_le_of_gt hP)]
  simp

theorem shortMobius_two {C a b : ℕ} (hA : a.Prime) (hB : b.Prime) (hAB : a<b)
    (hAC : a≤C) (hC : C*C<a*b) : shortMobius C (a*b)=0 := by
  have hC₁ : 1≤C := (hA.two_le.trans hAC).trans' (by decide)
  have hBC : C<b := by
    by_contra! h
    exact (not_le_of_gt hC) (Nat.mul_le_mul hAC h)
  have hAB' : C<a*b := hBC.trans_le (Nat.le_mul_of_pos_left _ hA.pos)
  have hCo : a.Coprime b := hA.coprime_iff_not_dvd.mpr
    (fun h => hAB.ne ((Nat.prime_dvd_prime_iff_eq hA hB).mp h))
  rw [shortMobius,sum_coprime_divisors hCo,hA.divisors,hB.divisors]
  rw [sum_pair hA.ne_one.symm]
  simp only [sum_pair hB.ne_one.symm,one_mul,mul_one,ite_eq_left hC₁,ite_eq_left hAC,
    ite_eq_right (not_le_of_gt hBC),ite_eq_right (not_le_of_gt hAB'),moebius_apply_one,moebius_apply_prime hA]
  norm_num

theorem shortMobius_three {C a b c : ℕ} (hA : a.Prime) (hB : b.Prime) (hD : c.Prime)
    (hab : a<b) (hbc : b<c) (haC : a≤C) (hC : C*C<a*b*c) : shortMobius C (a*b*c)≤0 := by
  have hCo {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x≠y) : x.Coprime y :=
    hx.coprime_iff_not_dvd.mpr fun hd => hxy ((Nat.prime_dvd_prime_iff_eq hx hy).mp hd)
  have hAB := hCo hA hB hab.ne
  have hac := hab.trans hbc
  have hAC := hCo hA hD hac.ne
  have hBC := hCo hB hD hbc.ne
  have hABC := hAC.mul_left hBC
  have hC₁ : 1≤C := (hA.two_le.trans haC).trans' (by decide)
  have hTot : C<a*b*c := (Nat.le_mul_of_pos_left C (by omega : 0<C)).trans_lt hC
  let F (d : ℕ) := if d≤C then μ d else 0
  change (∑ d ∈ (a*b*c).divisors, F d)≤0
  rw [sum_coprime_divisors hABC,sum_coprime_divisors hAB,hA.divisors,hB.divisors,hD.divisors]
  simp only [sum_pair hA.ne_one.symm,sum_pair hB.ne_one.symm,sum_pair hD.ne_one.symm,
    one_mul,mul_one]
  have h1 : F 1=1 := by simp [F,hC₁]
  have hA' : F a= -1 := by simp [F,haC,moebius_apply_prime hA]
  have hB' : F b≤0 := by unfold F; split_ifs <;> simp [moebius_apply_prime hB]
  have hD' : F c≤0 := by unfold F; split_ifs <;> simp [moebius_apply_prime hD]
  have hTot' : F (a*b*c)=0 := ite_eq_right (not_le_of_gt hTot)
  have hPair (x y : ℕ) (hx : x.Prime) (hy : y.Prime) (hxy : x.Coprime y) (h : x*y≤C) : F (x*y)=1 := by
    dsimp only [F]
    rw [ite_eq_left h,isMultiplicative_moebius.map_mul_of_coprime hxy,moebius_apply_prime hx,moebius_apply_prime hy]
    norm_num
  by_cases hAB1 : a*b≤C
  · have hAC1 : C<a*c := by
      by_contra! h
      have hLE := Nat.mul_le_mul hAB1 h
      have haP : a*b*c ≤ (a*b)*(a*c) := by
        rw [show (a*b)*(a*c)=a*(a*b*c) by ring]
        exact Nat.le_mul_of_pos_left _ hA.pos
      exact (not_le_of_gt hC) (haP.trans hLE)
    have hBC1 : C<b*c := hAC1.trans_le (Nat.mul_le_mul_right _ hab.le)
    have h1b : b≤C := (Nat.le_mul_of_pos_left b hA.pos).trans hAB1
    rw [h1,hA',hPair a b hA hB hAB hAB1,hTot',show F (a*c)=0 from ite_eq_right (not_le_of_gt hAC1),
      show F (b*c)=0 from ite_eq_right (not_le_of_gt hBC1),
      show F b= -1 by simp [F,h1b,moebius_apply_prime hB]]
    linarith only [hD']
  · have hAC1 : C<a*c := (lt_of_not_ge hAB1).trans_le (Nat.mul_le_mul_left _ hbc.le)
    have hBC1 : C<b*c := hAC1.trans_le (Nat.mul_le_mul_right _ hab.le)
    rw [h1,hA',hTot',show F (a*b)=0 from ite_eq_right hAB1,
      show F (a*c)=0 from ite_eq_right (not_le_of_gt hAC1),show F (b*c)=0 from ite_eq_right (not_le_of_gt hBC1)]
    linarith only [hB',hD']

/-- `C` is below the square root. The smallest factors of all the
semiprime and three-factor candidates must be included. -/
theorem stock_prime_count (A : Finset ℕ) (C : ℕ → ℕ)
    (hBounds : ∀ n ∈ A, 1≤C n ∧ C n*C n<n)
    (hShapes : ∀ n ∈ A, n.Prime ∨
      (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a<b ∧ a≤C n ∧ n=a*b) ∨
      ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a<b ∧ b<c ∧ a≤C n ∧ n=a*b*c) :
    (∑ n ∈ A, shortMobius (C n) n) ≤ ((A.filter Nat.Prime).card : ℤ) := by
  have hMass : (∑ n ∈ A, if Nat.Prime n then (1 : ℤ) else 0) = ((A.filter Nat.Prime).card : ℤ) := by
    rw [← sum_filter]
    simp
  rw [← hMass]
  apply sum_le_sum
  intro n hn
  obtain ⟨hC₁,hSmall⟩ := hBounds n hn
  rcases hShapes n hn with hp | ⟨a,b,ha,hb,hab,haC,he⟩ | ⟨a,b,c,ha,hb,hc,hab,hbc,haC,he⟩
  · have hLt : C n<n := (Nat.le_mul_of_pos_left (C n) (by omega)).trans_lt hSmall
    rw [ite_eq_left hp,shortMobius_prime hp hC₁ hLt]
  · have hnComp : ¬ n.Prime := by
      rw [he]
      exact Nat.not_prime_mul ha.ne_one hb.ne_one
    rw [ite_eq_right hnComp]
    exact (congrArg (shortMobius (C n)) he).le.trans (shortMobius_two ha hb hab haC (he ▸ hSmall)).le
  · have hnComp : ¬ n.Prime := by
      rw [he]
      have hab₁ : a*b≠1 := (show 1<a*b from ha.one_lt.trans_le (Nat.le_mul_of_pos_right _ hb.pos)).ne'
      exact Nat.not_prime_mul hab₁ hc.ne_one
    rw [ite_eq_right hnComp]
    exact (congrArg (shortMobius (C n)) he).le.trans (shortMobius_three ha hb hc hab hbc haC (he ▸ hSmall))

#print axioms shortMobius_prime
#print axioms shortMobius_two
#print axioms shortMobius_three
#print axioms stock_prime_count

end Chen39FiveDilatedP3Prime
