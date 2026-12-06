import Chen39HyperbolaWeights

namespace Chen39FilteredEndpoint

open Finset ArithmeticFunction Chen39HyperbolaWeights
open private Chen39HyperbolaWeights.primeLog_nonneg Chen39HyperbolaWeights.hyperbola_nonneg
  Chen39HyperbolaWeights.chenLog_nonneg Chen39HyperbolaWeights.chenLog_upper from Chen39HyperbolaWeights
open scoped Classical
noncomputable section

/-- Remove exact perfect powers of degree 2 through r−1. This acts on the
individual von Mangoldt atom. A valid pair a=a of prime factors is retained. -/
def removed (r t : ℕ) : Prop :=
  ∃ e∈Ico 2 r, ∃ b∈Icc 2 t, b^e=t

def filtered (r t : ℕ) : ℝ := if removed r t then 0 else vonMangoldt t

def high (r t : ℕ) : Prop := ∃ p e : ℕ, p.Prime ∧ 0<e ∧ r≤e ∧ p^e=t

private theorem prime_kept {r t : ℕ} (ht : t.Prime) : ¬removed r t := by
  rintro ⟨e,he,b,_,h⟩
  exact Nat.Prime.not_prime_pow (mem_Ico.mp he).1 (h ▸ ht)

theorem sandwiched (r t : ℕ) : primeLog t ≤ filtered r t ∧ filtered r t ≤ vonMangoldt t := by
  by_cases hp : t.Prime
  · simp [primeLog,filtered,prime_kept hp,hp]
  · simp only [primeLog,ite_eq_right hp,filtered]
    split_ifs <;> simp [vonMangoldt_nonneg]

theorem eq_off_high {r t : ℕ} (hh : ¬high r t) : filtered r t=primeLog t := by
  by_cases hp : t.Prime
  · simp [filtered,primeLog,hp,prime_kept hp]
  by_cases hv : vonMangoldt t=0
  · simp [filtered,primeLog,hp,hv]
  obtain ⟨p,e,hp',he,ht⟩ := (isPrimePow_nat_iff t).mp (vonMangoldt_ne_zero_iff.mp hv)
  have hn : e≠1 := by rintro rfl; simp only [pow_one] at ht; exact hp (ht ▸ hp')
  have hlt : e<r := by
    by_contra! h
    exact hh ⟨p,e,hp',he,h,ht⟩
  have hrem : removed r t := ⟨e,mem_Ico.mpr ⟨by omega,hlt⟩,p,
    mem_Icc.mpr ⟨hp'.two_le,ht ▸ Nat.le_pow he⟩,ht⟩
  simp [filtered,primeLog,hp,hrem]

private theorem hmono {f g : ℕ→ℝ} (h : ∀ t, f t≤g t) (m : ℕ) :
    hyperbola f m≤hyperbola g m := by
  exact add_le_add (mul_le_mul_of_nonneg_right (h m) (Real.log_natCast_nonneg _))
    (sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h _) vonMangoldt_nonneg))

private theorem cmono {f g : ℕ→ℝ} (hf : ∀ t,0≤f t) (hg : ∀ t,0≤g t)
    (h : ∀ t,f t≤g t) (m : ℕ) : chenLog f m≤chenLog g m :=
  mul_le_mul (h m) (hmono h _) (Chen39HyperbolaWeights.hyperbola_nonneg hf _) (hg m)

theorem filtered_nonneg (r t : ℕ) : 0 ≤ filtered r t :=
  (Chen39HyperbolaWeights.primeLog_nonneg t).trans (sandwiched r t).1

theorem chen_bounds (r t : ℕ) :
    0 ≤ chenLog primeLog t ∧ chenLog primeLog t ≤ chenLog (filtered r) t ∧
    chenLog (filtered r) t ≤ chenLog vonMangoldt t := by
  refine ⟨Chen39HyperbolaWeights.chenLog_nonneg Chen39HyperbolaWeights.primeLog_nonneg t,?_,?_⟩
  · exact cmono Chen39HyperbolaWeights.primeLog_nonneg (filtered_nonneg r) (fun m => (sandwiched r m).1) t
  · exact cmono (filtered_nonneg r) (fun _ => vonMangoldt_nonneg) (fun m => (sandwiched r m).2) t

theorem chen_eq {r t : ℕ} (hp : ¬high r t) (hT : ¬high r (t+2))
    (hL : ∀ a∈smallFactors (t+2), ¬high r ((t+2)/a)) :
    chenLog (filtered r) t=chenLog primeLog t := by
  unfold chenLog hyperbola
  rw [eq_off_high hp,eq_off_high hT]
  congr 2
  exact sum_congr rfl (fun a ha => by rw [eq_off_high (hL a ha)])

theorem upper {t B : ℕ} (ht : t+2≤B) (r : ℕ) : chenLog (filtered r) t ≤ 2*Real.log B^3 :=
  (chen_bounds r t).2.2.trans (Chen39HyperbolaWeights.chenLog_upper ht)

theorem prime_square_kept {p : ℕ} (hp : p.Prime) (r : ℕ) :
    0 < hyperbola (filtered r) (p*p) := by
  have hsmall := hp.two_le
  exact ((exact_hyperbola_pos_iff (by nlinarith : 1<p*p)).mpr
    (hp.mul_isAlmostPrime_two hp).2.le).trans_le (hmono (fun t => (sandwiched r t).1) _)

#print axioms eq_off_high
#print axioms chen_eq
#print axioms prime_square_kept

end
end Chen39FilteredEndpoint
