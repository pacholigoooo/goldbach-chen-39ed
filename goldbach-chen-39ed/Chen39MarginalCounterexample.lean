import Mathlib

/-! Complementary Rudin–Shapiro masks. A uniform bound for each one-variable
prime progression's marginal Fourier sum does not by itself give shared support. -/
namespace Chen39MarginalCounterexample

noncomputable section

def pair : ℕ → List ℂ × List ℂ
  | 0 => ([1],[1])
  | k+1 => let (a,b) := pair k
           (a++b,a++b.map (fun c => -c))

def poly (z : ℂ) : List ℂ → ℂ
  | [] => 0
  | a::rest => a+z*poly z rest

def flat (z : ℂ) (a : List ℂ) : ℂ := poly z (a.map fun _ => 1)
def plus (c : ℂ) : ℂ := (1+c)/2
def minus (c : ℂ) : ℂ := (1-c)/2

private theorem poly_append (z : ℂ) (a b : List ℂ) :
    poly z (a++b)=poly z a+z^a.length*poly z b := by
  induction a with
  | nil => simp [poly]
  | cons x xs ih =>
    simp only [List.cons_append,poly,ih,List.length_cons,pow_succ]
    ring

private theorem poly_neg (z : ℂ) (a : List ℂ) :
    poly z (a.map (fun c => -c)) = -poly z a := by
  induction a with
  | nil => simp [poly]
  | cons x xs ih => simp only [List.map_cons,poly,ih]; ring

theorem pair_length (k : ℕ) : (pair k).1.length=2^k ∧ (pair k).2.length=2^k := by
  induction k with
  | zero => simp [pair]
  | succ k ih => simp [pair,ih.1,ih.2,pow_succ,Nat.mul_two]

theorem pair_signs (k : ℕ) :
    (∀ c∈(pair k).1, c=1 ∨ c= -1) ∧ (∀ c∈(pair k).2, c=1 ∨ c= -1) := by
  induction k with
  | zero => simp [pair]
  | succ k ih =>
    constructor
    · intro c hc
      rcases List.mem_append.mp hc with h|h
      · exact ih.1 _ h
      · exact ih.2 _ h
    · intro c hc
      rcases List.mem_append.mp hc with h|h
      · exact ih.1 _ h
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
        rcases ih.2 d hd with rfl|rfl <;> simp

theorem pair_energy (k : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    ‖poly z (pair k).1‖^2+‖poly z (pair k).2‖^2=2*(2:ℝ)^k := by
  induction k with
  | zero => norm_num [poly,pair]
  | succ k ih =>
    change ‖poly z ((pair k).1++(pair k).2)‖^2+
      ‖poly z ((pair k).1++(pair k).2.map (fun c => -c))‖^2=_
    rw [poly_append,poly_append,poly_neg,mul_neg,←sub_eq_add_neg,
      parallelogram_law_with_norm ℝ,norm_mul,norm_pow,hz,one_pow,one_mul,ih,pow_succ]
    ring

private theorem signed_poly (z : ℂ) (a : List ℂ) :
    2*poly z (a.map plus)-flat z a=poly z a ∧
    2*poly z (a.map minus)-flat z a= -poly z a := by
  induction a with
  | nil => simp [poly,flat]
  | cons x xs ih =>
    have hp := ih.1
    have hm := ih.2
    simp only [flat,List.map_cons,poly,plus,minus] at hp hm ⊢
    constructor
    · linear_combination z*hp
    · linear_combination z*hm

theorem complementary_masks (k : ℕ) :
    (∀ c∈(pair k).1, (plus c=1 ∧ minus c=0) ∨ (plus c=0 ∧ minus c=1)) ∧
    ∀ z : ℂ, ‖z‖=1 →
      ‖2*poly z ((pair k).1.map plus)-flat z (pair k).1‖ ≤ Real.sqrt (2*(2:ℝ)^k) ∧
      ‖2*poly z ((pair k).1.map minus)-flat z (pair k).1‖ ≤ Real.sqrt (2*(2:ℝ)^k) := by
  constructor
  · intro c hc
    rcases (pair_signs k).1 c hc with rfl|rfl <;> norm_num [plus,minus]
  · intro z hz
    rw [(signed_poly z _).1,(signed_poly z _).2,norm_neg]
    have h := pair_energy k z hz
    exact ⟨Real.le_sqrt_of_sq_le (by nlinarith only [h,sq_nonneg ‖poly z (pair k).2‖]),
      Real.le_sqrt_of_sq_le (by nlinarith only [h,sq_nonneg ‖poly z (pair k).2‖])⟩

private theorem geometric (z : ℂ) (a : List ℂ) : (1-z)*flat z a=1-z^a.length := by
  induction a with
  | nil => simp [flat,poly]
  | cons x xs ih =>
    change (1-z)*(1+z*flat z xs)=1-z^(xs.length+1)
    rw [pow_succ]
    linear_combination z*ih

theorem flat_bound {z : ℂ} (hz : ‖z‖=1) (hz₁ : z≠1) (a : List ℂ) :
    ‖flat z a‖ ≤ 2/‖1-z‖ := by
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hz₁.symm))).mpr
  calc _ = ‖(1-z)*flat z a‖ := by rw [norm_mul,mul_comm]
       _ = ‖1-z^a.length‖ := by rw [geometric]
       _ ≤ ‖(1:ℂ)‖+‖z^a.length‖ := norm_sub_le _ _
       _ = _ := by norm_num [norm_pow,hz]

theorem minor_bound (k : ℕ) {z : ℂ} (hz : ‖z‖=1) (hz₁ : z≠1) :
    ∀ f ∈ ([plus,minus] : List (ℂ→ℂ)),
      ‖poly z ((pair k).1.map f)‖ ≤ 1/‖1-z‖+Real.sqrt (2*(2:ℝ)^k)/2 := by
  intro f hf
  let S := poly z ((pair k).1.map f)
  let D := flat z (pair k).1
  have hs : ‖2*S-D‖ ≤ Real.sqrt (2*(2:ℝ)^k) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact ((complementary_masks k).2 z hz).1
    · exact ((complementary_masks k).2 z hz).2
  have ht := norm_add_le (2*S-D) D
  rw [sub_add_cancel,norm_mul] at ht
  rw [Complex.norm_two] at ht
  have hd := flat_bound hz hz₁ (pair k).1
  change ‖D‖ ≤ 2/‖1-z‖ at hd
  rw [show (2:ℝ)/‖1-z‖=2*(1/‖1-z‖) by ring] at hd
  change ‖S‖ ≤ _
  linarith only [ht,hs,hd]

def phase (t : ℝ) : ℂ := Complex.exp (Complex.I*((2*Real.pi*t:ℝ):ℂ))

theorem chord {t : ℝ} (ht : 0≤t) (ht₁ : t≤1) : 4*min t (1-t) ≤ ‖1-phase t‖ := by
  rw [norm_sub_rev,phase,Complex.norm_exp_I_mul_ofReal_sub_one,show 2*Real.pi*t/2=Real.pi*t by ring,
    Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le ht) (by nlinarith [Real.pi_pos])))]
  have hhalf {x : ℝ} (hx : 0≤x) (hx' : x≤1/2) : 2*x ≤ Real.sin (Real.pi*x) := by
    have h := Real.le_sin_mul (show 0≤2*x by linarith) (show 2*x≤1 by linarith)
    rwa [show Real.pi/2*(2*x)=Real.pi*x by ring] at h
  by_cases h : t≤1/2
  · rw [min_eq_left (by linarith)]
    linarith only [hhalf ht h]
  · rw [min_eq_right (by linarith)]
    have hh := hhalf (show 0≤1-t by linarith) (show 1-t≤1/2 by linarith)
    rw [show Real.pi*(1-t)=Real.pi-Real.pi*t by ring,Real.sin_pi_sub] at hh
    linarith

theorem away_from_integers (k : ℕ) {t δ : ℝ} (hδ : 0<δ) (ht : δ≤t) (h₁ : δ≤1-t) :
    ∀ f ∈ ([plus,minus] : List (ℂ→ℂ)),
      ‖poly (phase t) ((pair k).1.map f)‖ ≤ 1/(4*δ)+Real.sqrt (2*(2:ℝ)^k)/2 := by
  have hd : 4*δ ≤ ‖1-phase t‖ := (mul_le_mul_of_nonneg_left (le_min ht h₁) (by norm_num : 0≤(4:ℝ))).trans
    (chord (by linarith) (by linarith))
  have hne : phase t≠1 := by
    intro h
    rw [h,sub_self,norm_zero] at hd
    linarith
  have hz : ‖phase t‖=1 := by
    unfold phase
    rw [mul_comm Complex.I]
    exact Complex.norm_exp_ofReal_mul_I _
  intro f hf
  exact ((minor_bound k hz hne) f hf).trans (add_le_add
    (div_le_div_of_nonneg_left zero_le_one (by positivity) hd) le_rfl)

#print axioms pair_energy
#print axioms complementary_masks
#print axioms minor_bound
#print axioms away_from_integers

end
end Chen39MarginalCounterexample
