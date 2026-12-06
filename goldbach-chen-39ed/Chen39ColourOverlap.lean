import Chen39CofactorBVWeight

namespace Chen39ColourOverlap

open Finset
noncomputable section

def euler (P : Finset ℕ) (a : ℕ → ℝ) := ∏ p ∈ P, (1+a p)
def marked (P : Finset ℕ) (a : ℕ → ℝ) (r : ℕ) :=
  ∑ U ∈ P.powerset, if r ∈ U then ∏ p ∈ U,a p else 0

private theorem marked_eq {P : Finset ℕ} {r : ℕ} (hr : r ∈ P) (a : ℕ → ℝ) :
    marked P a r = a r*euler (P.erase r) a := by
  let F := fun U : Finset ℕ => if r ∈ U then ∏ p ∈ U,a p else 0
  have hn (U : Finset ℕ) (hU : U ∈ (P.erase r).powerset) : r ∉ U :=
    fun h => (notMem_erase r P) (mem_powerset.mp hU h)
  have h₁ : (∑ U ∈ (P.erase r).powerset,F U) = 0 :=
    sum_eq_zero (fun U hU => by simp [F,hn U hU])
  have h₂ : (∑ U ∈ (P.erase r).powerset,F (insert r U)) = a r*euler (P.erase r) a := by
    rw [euler,prod_one_add,mul_sum]
    exact sum_congr rfl (fun U hU => by simp [F,prod_insert (hn U hU)])
  change (∑ U ∈ P.powerset,F U) = _
  calc
    _ = ∑ U ∈ (insert r (P.erase r)).powerset,F U := by rw [insert_erase hr]
    _ = _ := by rw [sum_powerset_insert (notMem_erase r P),h₁,h₂,zero_add]

private theorem marked_bound {P : Finset ℕ} {r : ℕ} (hr : r ∈ P) {a : ℕ → ℝ} (ha : ∀ p,0 ≤ a p) :
    marked P a r ≤ a r*euler P a := by
  rw [marked_eq hr]
  apply mul_le_mul_of_nonneg_left _ (ha r)
  exact prod_le_prod_of_subset_of_one_le₀ (erase_subset r P)
    (fun p _ => by linarith [ha p]) (fun p _ _ => le_add_of_nonneg_right (ha p))

private theorem marked_nonneg (P : Finset ℕ) (r : ℕ) {a : ℕ → ℝ} (ha : ∀ p,0 ≤ a p) : 0 ≤ marked P a r := by
  apply sum_nonneg
  intro U _
  split_ifs
  · exact prod_nonneg (fun p _ => ha p)
  · exact le_rfl

/-- Total virtual weight on overlapping high divisors, for arbitrary signed sieve coefficients. -/
theorem signed_overlap {P Q : Finset ℕ} {a b : ℕ → ℝ} (ha : ∀ p,0 ≤ a p) (hb : ∀ p,0 ≤ b p)
    {f g : Finset ℕ → ℝ} (hf : ∀ U ∈ P.powerset, |f U| ≤ ∏ p ∈ U,a p)
    (hg : ∀ V ∈ Q.powerset, |g V| ≤ ∏ p ∈ V,b p) :
    |∑ U ∈ P.powerset, ∑ V ∈ Q.powerset, if Disjoint U V then 0 else f U*g V| ≤
      euler P a*euler Q b*∑ r ∈ P∩Q, a r*b r := by
  let A := fun (r : ℕ) (U : Finset ℕ) => if r∈U then ∏ p ∈ U,a p else 0
  let B := fun (r : ℕ) (V : Finset ℕ) => if r∈V then ∏ p ∈ V,b p else 0
  have hA r U : 0 ≤ A r U := by dsimp [A]; split_ifs; exact prod_nonneg (fun p _ => ha p); exact le_rfl
  have hB r V : 0 ≤ B r V := by dsimp [B]; split_ifs; exact prod_nonneg (fun p _ => hb p); exact le_rfl
  have hpt U (hU : U∈P.powerset) V (hV : V∈Q.powerset) :
      |if Disjoint U V then 0 else f U*g V| ≤ ∑ r ∈ P∩Q,A r U * B r V := by
    by_cases hd : Disjoint U V
    · simp only [hd,ite_true,abs_zero]
      exact sum_nonneg (fun r _ => mul_nonneg (hA r U) (hB r V))
    obtain ⟨r,hrU,hrV⟩ := Finset.not_disjoint_iff.mp hd
    have hr : r ∈ P∩Q := mem_inter.mpr ⟨mem_powerset.mp hU hrU,mem_powerset.mp hV hrV⟩
    simp only [hd,ite_false,abs_mul]
    calc
      _ ≤ A r U * B r V := by
        simpa [A,B,hrU,hrV] using mul_le_mul (hf U hU) (hg V hV) (abs_nonneg _) (prod_nonneg (fun p _ => ha p))
      _ ≤ _ := single_le_sum (fun j _ => mul_nonneg (hA j U) (hB j V)) hr
  calc
    _ ≤ ∑ U ∈ P.powerset, ∑ V ∈ Q.powerset, |if Disjoint U V then 0 else f U*g V| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun U _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ U ∈ P.powerset, ∑ V ∈ Q.powerset, ∑ r ∈ P∩Q,A r U * B r V :=
      sum_le_sum (fun U hU => sum_le_sum (fun V hV => hpt U hU V hV))
    _ = ∑ U ∈ P.powerset, ∑ r ∈ P∩Q, ∑ V ∈ Q.powerset,A r U * B r V :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ r ∈ P∩Q, ∑ U ∈ P.powerset, ∑ V ∈ Q.powerset,A r U * B r V := sum_comm
    _ = ∑ r ∈ P∩Q,marked P a r*marked Q b r := by
      apply sum_congr rfl
      intro r _
      change _ = (∑ U ∈ P.powerset,A r U)*(∑ V ∈ Q.powerset,B r V)
      rw [sum_mul]
      exact sum_congr rfl (fun U _ => (mul_sum ..).symm)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro r hr
      have h := mul_le_mul (marked_bound (mem_inter.mp hr).1 ha) (marked_bound (mem_inter.mp hr).2 hb)
        (marked_nonneg Q r hb) (mul_nonneg (ha r) (prod_nonneg (fun p _ => by linarith [ha p])))
      exact h.trans_eq (by ring)

#print axioms signed_overlap

def oneRoot (p : ℕ) : ℝ := 1/(p-1:ℕ)

theorem high_overlap {P Q : Finset ℕ} {y z : ℕ} (hy : 0 < y) (hyz : y ≤ z)
    (hRange : P ∩ Q ⊆ Ioc y z) {f g : Finset ℕ → ℝ}
    (hf : ∀ U ∈ P.powerset, |f U| ≤ ∏ p ∈ U,oneRoot p)
    (hg : ∀ V ∈ Q.powerset, |g V| ≤ ∏ p ∈ V,oneRoot p) :
    |∑ U ∈ P.powerset, ∑ V ∈ Q.powerset, if Disjoint U V then 0 else f U*g V| ≤
      euler P oneRoot*euler Q oneRoot*(4/y) := by
  have hroot (p : ℕ) : 0 ≤ oneRoot p := one_div_nonneg.mpr (Nat.cast_nonneg _)
  refine (signed_overlap hroot hroot hf hg).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · calc
      _ ≤ ∑ p ∈ P∩Q,4*((p:ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro p hp
        have hyp := (mem_Ioc.mp (hRange hp)).1
        have hp₂ : (2:ℝ) ≤ p := Nat.ofNat_le_cast.mpr (by omega)
        have hi : oneRoot p ≤ 2/(p:ℝ) := by
          rw [oneRoot,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
          apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          linarith
        calc
          _ ≤ (2/(p:ℝ))*(2/(p:ℝ)) := mul_le_mul hi hi (hroot p) (by positivity)
          _ = _ := by ring
      _ ≤ 4*∑ p ∈ Ioc y z,((p:ℝ)^2)⁻¹ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hRange (fun _ _ _ => by positivity)) (by norm_num)
      _ ≤ _ := by
        have hi := sum_Ioc_inv_sq_le_sub (α:=ℝ) hy.ne' hyz
        have hz : 0 ≤ (z:ℝ)⁻¹ := by positivity
        rw [div_eq_mul_inv]
        linarith only [hi,hz]
  · apply mul_nonneg <;> apply prod_nonneg <;> intro p _ <;> linarith only [hroot p]

#print axioms high_overlap

open private Chen39CofactorBVWeight.primeProduct_upper from Chen39CofactorBVWeight

private theorem prime_euler_bound {P : Finset ℕ} {X : ℕ} (hP : P ⊆ X.primesLE) :
    euler P oneRoot ≤ ChenSquareSample.WindowModel.primeProduct X.primesLE := by
  calc
    _ ≤ euler X.primesLE oneRoot := by
      apply prod_le_prod_of_subset_of_one_le₀ hP
      · exact fun p _ => add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg (p-1)))
      · exact fun p _ _ => le_add_of_nonneg_right (one_div_nonneg.mpr (Nat.cast_nonneg (p-1)))
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      have hp₁ := (Nat.prime_of_mem_primesLE hp).one_le
      rw [oneRoot,Nat.cast_sub hp₁,Nat.cast_one]

theorem physical_high_overlap : ∃ C : ℝ, 0 < C ∧ ∀ X y : ℕ,
    1 ≤ Real.log X → 0 < y → y ≤ X → ∀ P Q : Finset ℕ,
    P ⊆ X.primesLE → Q ⊆ X.primesLE → P∩Q ⊆ Ioc y X →
    ∀ f g : Finset ℕ → ℝ, (∀ U ∈ P.powerset, |f U| ≤ ∏ p ∈ U,oneRoot p) →
    (∀ V ∈ Q.powerset, |g V| ≤ ∏ p ∈ V,oneRoot p) →
    |∑ U ∈ P.powerset, ∑ V ∈ Q.powerset, if Disjoint U V then 0 else f U*g V| ≤
      C*(Real.log X)^2/y := by
  obtain ⟨K,hK,hEuler⟩ := Chen39CofactorBVWeight.primeProduct_upper
  refine ⟨4*K^2,by positivity,?_⟩
  intro X y hLog hy hyX P Q hP hQ hHigh f g hf hg
  have ha (R : Finset ℕ) : 0 ≤ euler R oneRoot :=
    prod_nonneg (fun p _ => add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg (p-1))))
  have he := mul_le_mul ((prime_euler_bound hP).trans (hEuler X hLog))
    ((prime_euler_bound hQ).trans (hEuler X hLog)) (ha Q) (mul_nonneg (zero_le_one.trans hK) (zero_le_one.trans hLog))
  exact (high_overlap hy hyX hHigh hf hg).trans ((mul_le_mul_of_nonneg_right he (by positivity)).trans_eq (by ring))

#print axioms physical_high_overlap

theorem excluded_by_other_colour {r q : ℕ} (hr : 4 < r) (hv : r ∣ q+2) (ht : r ∣ q+6) : False := by
  have h := Nat.dvd_sub ht hv
  rw [show q+6-(q+2)=4 by omega] at h
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hr) h

theorem disjoint_real_divisors {U V : Finset ℕ} {q : ℕ} (hHigh : ∀ p ∈ U∩V,4 < p)
    (hU : ∀ p ∈ U,p ∣ q+6) (hV : ∀ p ∈ V,p ∣ q+2) : Disjoint U V := by
  apply Finset.disjoint_left.mpr
  intro r hrU hrV
  exact excluded_by_other_colour (hHigh r (mem_inter.mpr ⟨hrU,hrV⟩)) (hV r hrV) (hU r hrU)

theorem independent_product_sub_disjoint (P Q : Finset ℕ) (f g : Finset ℕ → ℝ) :
    (∑ U ∈ P.powerset,f U)*(∑ V ∈ Q.powerset,g V) -
      (∑ U ∈ P.powerset, ∑ V ∈ Q.powerset, if Disjoint U V then f U*g V else 0) =
       ∑ U ∈ P.powerset, ∑ V ∈ Q.powerset, if Disjoint U V then 0 else f U*g V := by
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro U _
  rw [←sum_sub_distrib]
  exact sum_congr rfl (fun V _ => by by_cases h : Disjoint U V <;> simp [h])

#print axioms disjoint_real_divisors
#print axioms independent_product_sub_disjoint

end
end Chen39ColourOverlap
