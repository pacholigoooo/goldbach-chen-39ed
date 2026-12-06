import Chen39SparseRightFamilies

namespace Chen39HalfDivisorKernel

open Finset Chen39RoughWitnessCount Chen39GapSixStock
open scoped BigOperators

def lower (A u v : ℝ) : ℝ := A*u-(A-1)*v

def kernel (s : ℕ) (A x y : ℝ) : ℝ :=
  (x*y)^s * (2*A-1-(A-1)*(x^2+y^2))

theorem lower_nonpos_of_gap {A u v : ℝ} (h : u ≤ (A-1)*(v-u)) :
    lower A u v ≤ 0 := by
  unfold lower
  linarith only [h]

theorem lower_one (A : ℝ) : lower A 1 1 = 1 := by simp [lower]

theorem vector_lower {i j U V b c : ℝ}
    (hi : i ≤ U) (hj : j ≤ V) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hb : b ≤ i) (hc : c ≤ j) :
    b*V+U*c-U*V ≤ i*j := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj),
    mul_nonneg (sub_nonneg.mpr hb) hV, mul_nonneg hU (sub_nonneg.mpr hc)]

theorem kernel_identity (s : ℕ) (A x y : ℝ) :
    lower A (x^s) (x^(s+2)) * y^s + x^s * lower A (y^s) (y^(s+2)) - x^s*y^s =
      kernel s A x y := by
  simp only [lower, kernel, pow_add, mul_pow]
  ring

theorem kernel_bounds (s : ℕ) {A x y : ℝ} (hA : 1 ≤ A) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    (x*y)^s ≤ kernel s A x y ∧ kernel s A x y ≤ 2*A*(x*y)^s := by
  have hsq : x^2+y^2 ≤ 2 := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx'), mul_nonneg hy (sub_nonneg.mpr hy')]
  have hneg : 0 ≤ x^2+y^2 := by positivity
  have hh : 1 ≤ 2*A-1-(A-1)*(x^2+y^2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hsq)]
  have hhi : 2*A-1-(A-1)*(x^2+y^2) ≤ 2*A := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hA) hneg]
  have hP : 0 ≤ (x*y)^s := pow_nonneg (mul_nonneg hx hy) _
  exact ⟨by simpa only [mul_one,kernel] using mul_le_mul_of_nonneg_left hh hP,
    by simpa only [kernel,mul_comm (2*A)] using mul_le_mul_of_nonneg_left hhi hP⟩

theorem exponent_barrier {a b : ℝ} :
    (1-2*a)*(1-2*b) ≤ (1-a-b)^2 := by nlinarith [sq_nonneg (a-b)]

theorem rational_barrier {a b : ℝ} (ha' : 2*a ≤ 1)
    (hb' : 2*b ≤ 1) (hs : (423:ℝ)/1000 ≤ a+b) :
    3*((1-2*a)*(1-2*b)) ≤ (998787:ℝ)/1000000 := by
  have hh : 0 ≤ 1-a-b := by linarith
  have hhi : 1-a-b ≤ 577/1000 := by linarith
  have hs' := exponent_barrier (a:=a) (b:=b)
  nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ 577/1000+(1-a-b) by linarith)]

-- The following are the 3-, 5- and 7-step all-odd coefficients on three labels.
def triple3 (x y z : ℝ) := 24*x*y*z
def triple5 (x y z : ℝ) := 80*x*y*z*(x^2+y^2+z^2)
def triple7 (x y z : ℝ) := x*y*z*(168*(x^4+y^4+z^4)+560*(x^2*y^2+x^2*z^2+y^2*z^2))

theorem cubic_triple {x y z : ℝ} (hs : x+y+z=1) :
    lower 10 (triple3 x y z) (triple5 x y z) =
      -240*x*y*z*((x-y)^2+(x-z)^2+(y-z)^2) := by
  unfold lower triple3 triple5
  linear_combination -240*x*y*z*(1+x+y+z)*hs

private theorem quartic_ordered {x y z : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x) :
    91*(x+y+z)^2*(x^2+y^2+z^2) ≤
      189*(x^4+y^4+z^4)+630*(x^2*y^2+x^2*z^2+y^2*z^2) := by
  let a := x-y
  let b := y-z
  have ha : 0 ≤ a := sub_nonneg.mpr hx
  have hb : 0 ≤ b := sub_nonneg.mpr hy
  have hpoly : 0 ≤ 98*a^4+210*a^3*b+28*a^3*z+490*a^2*b^2+252*a^2*b*z+
      210*a^2*z^2+560*a*b^3+588*a*b^2*z+210*a*b*z^2+280*b^4+392*b^3*z+210*b^2*z^2 := by
    positivity
  dsimp [a,b] at hpoly
  ring_nf at hpoly ⊢
  linarith only [hpoly]

theorem quintic_triple {x y z : ℝ} (hz : 0 ≤ z) (hy : z ≤ y) (hx : y ≤ x) (hs : x+y+z=1) :
    lower 91 (triple5 x y z) (triple7 x y z) ≤ 0 := by
  have hq := quartic_ordered hz hy hx
  rw [hs] at hq
  have hprod : 0 ≤ x*y*z := by have := hz.trans hy; have := (hz.trans hy).trans hx; positivity
  unfold lower triple5 triple7
  nlinarith only [mul_nonneg hprod (sub_nonneg.mpr hq)]

theorem five_order_gap {x1 x2 x3 x4 x5 : ℝ} (h : x1+x2+x3+x4+x5=1) :
    1 ≤ 5*(x1^2+x2^2+x3^2+x4^2+x5^2) := by
  nlinarith [sq_nonneg (x1-x2),sq_nonneg (x1-x3),sq_nonneg (x1-x4),sq_nonneg (x1-x5),
    sq_nonneg (x2-x3),sq_nonneg (x2-x4),sq_nonneg (x2-x5),sq_nonneg (x3-x4),
    sq_nonneg (x3-x5),sq_nonneg (x4-x5),sq_nonneg (x1+x2+x3+x4+x5-1),
    show (x1+x2+x3+x4+x5)^2=1 by rw [h]; norm_num]

theorem clipped_exact {value eps : ℝ} {P : Prop} [Decidable P] (he : eps < 1)
    (htrue : P → value=1) (hfalse : ¬P → value ≤ eps) :
    max 0 (value-eps) = (if P then 1-eps else 0) := by
  by_cases h : P
  · simp [h,htrue h,show (0:ℝ) ≤ 1-eps by linarith]
  · simp [h,show value-eps ≤ 0 by linarith [hfalse h]]

theorem threshold_original {n p q u w b : ℕ} {v eps : ℝ} (he : eps<1)
    (hn : p+q=n) (hp : chen p) (hb : chen b) (hu : 2 ≤ u) (hw : w+2=5*u)
    (hcase : (q=b ∧ q+6=w) ∨ (q=w ∧ q+6=b))
    (htrue : u.Prime ∧ w.Prime → v=1) (hfalse : ¬(u.Prime ∧ w.Prime) → v≤eps) :
    eps<v ↔ p ∈ representations n := by
  rw [Chen39TwinFactorLoss.outer_witness hn hp hb hu hw hcase]
  by_cases h : u.Prime ∧ w.Prime
  · simp [h,htrue h,he]
  · simp [h,not_lt.mpr (hfalse h)]

def halfScore (pos neg : Finset ℕ) (x : ℕ → ℝ) (s : ℕ) : ℝ :=
  1 + ∑ d ∈ pos, x d ^ s - ∑ d ∈ neg, x d ^ s

theorem gap_identity (pos neg : Finset ℕ) (x : ℕ → ℝ) (s : ℕ) :
    halfScore pos neg x (s+2) - halfScore pos neg x s =
      (∑ d ∈ neg, x d ^ s*(1-x d^2)) - ∑ d ∈ pos, x d ^ s*(1-x d^2) := by
  have hh (t : Finset ℕ) : ∑ d ∈ t, x d^s*(1-x d^2) =
      (∑ d ∈ t, x d^s) - ∑ d ∈ t, x d^(s+2) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    rw [pow_add]
    ring
  rw [hh,hh]
  unfold halfScore
  ring

theorem gap_from_least (pos neg : Finset ℕ) (x : ℕ → ℝ) (s r : ℕ) {κ η : ℝ}
    (hr : r ∈ neg) (hN : ∀ d ∈ neg, 0 ≤ x d ∧ x d ≤ 1)
    (hP : ∀ d ∈ pos, 0 ≤ x d ∧ x d ≤ κ*x r)
    (hbudget : (pos.card : ℝ)*κ^s ≤ 1-x r^2-η) :
    η * (x r)^s ≤ halfScore pos neg x (s+2) - halfScore pos neg x s := by
  rw [gap_identity]
  have hterm (d : ℕ) (hd : d ∈ neg) : 0 ≤ x d^s*(1-x d^2) := by
    obtain ⟨hl,hu⟩ := hN d hd
    apply mul_nonneg (pow_nonneg hl _)
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
  have hl := single_le_sum hterm hr
  have hu : (∑ d ∈ pos, x d^s*(1-x d^2)) ≤ (pos.card : ℝ)*κ^s*(x r)^s := by
    calc
      _ ≤ ∑ _d ∈ pos, (κ*x r)^s := by
        apply sum_le_sum
        intro d hd
        obtain ⟨h0,hκ⟩ := hP d hd
        have hh := pow_le_pow_left₀ h0 hκ s
        have hz := mul_nonneg (pow_nonneg h0 s) (sq_nonneg (x d))
        nlinarith only [hh,hz]
      _ = _ := by simp [mul_pow, mul_assoc]
  have hz := mul_le_mul_of_nonneg_right hbudget (pow_nonneg (hN r hr).1 s)
  nlinarith only [hu,hl,hz]

theorem clipped_of_tail {P : Prop} [Decidable P] {score short eps : ℝ} (he : eps<1)
    (ht : P → short=1) (hf : ¬P → score ≤ 0) (herr : |short-score| ≤ eps) :
    max 0 (short-eps) = (if P then 1-eps else 0) := by
  apply clipped_exact he ht
  intro h
  have h₁ := (abs_le.mp herr).2
  linarith [hf h]

theorem explicit_tail_budgets :
    (16*37*2^23*7803^91 : ℕ) < 10000^91 ∧
    (10*998787^1000 : ℕ) < 3*1000000^1000 ∧
    (16*37*2^23*3^20 : ℕ) < 10^20 := by decide +kernel

open private Chen39RoughWitnessCount.prime_of_length_le_one from Chen39RoughWitnessCount

theorem cube_tag_iff {m : ℕ} (hm : 2 ≤ m) (ho : Odd m.primeFactorsList.length) :
    m.minFac^3 ≤ m ↔ ¬m.Prime := by
  constructor
  · intro hd hp
    rw [hp.minFac_eq] at hd
    nlinarith [Nat.mul_self_le_mul_self hm, Nat.mul_le_mul_right (m^2) hm]
  · intro hn
    apply least_factor_power hm
    obtain ⟨j,hj⟩ := ho
    by_contra! hsmall
    have hone : m.primeFactorsList.length ≤ 1 := by omega
    exact hn (Chen39RoughWitnessCount.prime_of_length_le_one hm hone)

def leastScore (u w D : ℕ) : ℤ :=
  1-(if u.minFac^3 ≤ u then 1 else 0)-(if w.minFac^3 ≤ w then 1 else 0)+
    (if u.minFac^3 ≤ u ∧ w.minFac^3 ≤ w ∧ u.minFac*w.minFac ≤ D then 1 else 0)

def longPair (u w D : ℕ) : Prop :=
  u.minFac^3 ≤ u ∧ w.minFac^3 ≤ w ∧ D < u.minFac*w.minFac

instance (u w D : ℕ) : Decidable (longPair u w D) := by unfold longPair; infer_instance

theorem least_exact {u w : ℕ} (D : ℕ) (hu : 2 ≤ u) (hw : 2 ≤ w)
    (hU : Odd u.primeFactorsList.length) (hW : Odd w.primeFactorsList.length) :
    leastScore u w D = (if u.Prime ∧ w.Prime then (1:ℤ) else 0) -
      (if longPair u w D then 1 else 0) := by
  classical
  unfold leastScore longPair
  simp only [cube_tag_iff hu hU,cube_tag_iff hw hW]
  by_cases pu : u.Prime <;> by_cases pw : w.Prime <;> by_cases hc : u.minFac*w.minFac ≤ D <;>
    simp [pu,pw,hc,
      show (D<u.minFac*w.minFac) ↔ ¬ u.minFac*w.minFac ≤ D by omega]

theorem positive_least_returns_original {n D : ℕ} (F : Finset ℕ) (u w b : ℕ → ℕ)
    (hrow : ∀ q ∈ F, q ≤ n ∧ chen (n-q) ∧ chen (b q) ∧ 2 ≤ u q ∧ 2 ≤ w q ∧
      w q+2 = 5*u q ∧ ((q=b q ∧ q+6=w q) ∨ (q=w q ∧ q+6=b q)) ∧
      Odd (u q).primeFactorsList.length ∧ Odd (w q).primeFactorsList.length)
    (hpos : 0 < ∑ q ∈ F, leastScore (u q) (w q) D) :
    originalHit n := by
  classical
  by_contra hnone
  have hz : ∑ q ∈ F, leastScore (u q) (w q) D ≤ 0 := by
    apply sum_nonpos
    intro q hq
    obtain ⟨hle,hp,hb,hu,hw,he,hcase,hU,hW⟩ := hrow q hq
    have hnp : ¬((u q).Prime ∧ (w q).Prime) := by
      intro yes
      have hm := (Chen39TwinFactorLoss.outer_witness (by omega : n-q+q=n) hp hb hu he hcase).mpr yes
      apply hnone
      apply (Chen39SparseRightFamilies.originalHit_iff n).mpr
      rw [Chen39SparseRightFamilies.literalSet_eq]
      exact card_pos.mpr ⟨n-q,hm⟩
    rw [least_exact D hu hw hU hW]
    by_cases hbad : longPair (u q) (w q) D <;> simp [hnp,hbad]
  omega

theorem grouped_lower {ι : Type*} (bins : Finset ι) (R E : ι → ℤ)
    (hr : ∀ a ∈ bins, 0 ≤ R a) (he : ∀ a ∈ bins, 0 ≤ E a) :
    ∑ a ∈ bins, max 0 (R a-E a) ≤ ∑ a ∈ bins, R a := by
  apply sum_le_sum
  intro a ha
  apply max_le (hr a ha)
  have := he a ha
  omega

theorem long_degree_profiles {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j) (oi : Odd i)
    (oj : Odd j) (hc : 49*i*j < 100*(i+j)) :
    (i=3 ∧ j=3) ∨ (i=3 ∧ j=5) ∨ (i=5 ∧ j=3) := by
  have block (a b : ℕ) (ha : 3 ≤ a) (hb : 7 ≤ b) : 100*(a+b) ≤ 49*a*b := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hb
    ring_nf
    omega
  have hswap : 49*j*i < 100*(j+i) := by
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_comm] using hc
  have hi7 : i < 7 := by
    by_contra! h
    exact (not_lt_of_ge (block j i hj h)) hswap
  have hj7 : j < 7 := by
    by_contra! h
    exact (not_lt_of_ge (block i j hi h)) hc
  obtain ⟨a,ha⟩ := oi
  obtain ⟨b,hb⟩ := oj
  have h₁ : i=3 ∨ i=5 := by omega
  have h₂ : j=3 ∨ j=5 := by omega
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> omega

end Chen39HalfDivisorKernel
