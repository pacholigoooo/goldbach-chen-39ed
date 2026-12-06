import Chen39TwoMaskedAssembly

/-! Exact finite Fourier transport under multiplication of the physical index. -/
namespace Chen39FiveDilatedFourier

open Finset ChenSquareSample ChenSquareSample.ChenMinor
open scoped Classical BigOperators

open private ChenSquareSample.modes ChenSquareSample.mode ChenSquareSample.mode_add
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.fourier_mask from
  Conjectures.Goldbach.ChenPrescribedProgressions

def lift (d : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ := if d ∣ n then f (n/d) else 0

theorem lift_mul {d : ℕ} (hd : 0 < d) (f : ℕ → ℝ) (n : ℕ) : lift d f (d*n) = f n := by
  rw [lift,ite_eq_left (dvd_mul_right d n),Nat.mul_div_cancel_left n hd]

theorem image_block {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (Ioc N (2*N)).image (fun n => d*n) = ((Ioc (d*N) (2*(d*N))).filter (fun n => d ∣ n)) := by
  ext q
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨h₀,h₁⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_lt_mul_of_pos_left h₀ hd,
      by simpa only [Nat.mul_left_comm] using Nat.mul_le_mul_left d h₁⟩,dvd_mul_right d n⟩
  · intro h
    obtain ⟨hq,hD⟩ := mem_filter.mp h
    obtain ⟨h₀,h₁⟩ := mem_Ioc.mp hq
    have he : d*(q/d) = q := by rw [Nat.mul_comm,Nat.div_mul_cancel hD]
    refine mem_image.mpr ⟨q/d,mem_Ioc.mpr ⟨?_,?_⟩,he⟩
    · exact Nat.lt_of_mul_lt_mul_left (by rwa [he])
    · apply Nat.le_of_mul_le_mul_left _ hd
      rwa [he,Nat.mul_left_comm]

theorem lift_zero_outside {d N n : ℕ} (hd : 0 < d) {f : ℕ → ℝ}
    (h : ∀ q, q ∉ Ioc N (2*N) → f q = 0) (hn : n ∉ Ioc (d*N) (2*(d*N))) : lift d f n = 0 := by
  by_cases hdiv : d ∣ n
  · rw [lift,ite_eq_left hdiv]
    apply h
    intro hq
    apply hn
    have he : d*(n/d) = n := by rw [Nat.mul_comm,Nat.div_mul_cancel hdiv]
    have h' : n ∈ (Ioc N (2*N)).image (fun q => d*q) := mem_image.mpr ⟨_,hq,he⟩
    rw [image_block hd] at h'
    exact (mem_filter.mp h').1
  · exact ite_eq_right hdiv

theorem prime_sum_lift {d : ℕ} (hd : 0 < d) (N : ℕ) (f : ℕ → ℝ) (α : ℝ) :
    primeSum (Ioc (d*N) (2*(d*N))) (lift d f) α = primeSum (Ioc N (2*N)) f ((d : ℝ)*α) := by
  unfold primeSum ChenSquareSample.modes
  have he : (∑ n ∈ Ioc (d*N) (2*(d*N)), (lift d f n : ℂ)*ChenSquareSample.mode (-(n : ℤ)) α) =
      ∑ n ∈ (Ioc N (2*N)).image (fun v => d*v), (lift d f n : ℂ)*ChenSquareSample.mode (-(n : ℤ)) α := by
    rw [image_block hd,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hD : d ∣ n <;> simp [lift,hD]
  rw [he,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h)]
  apply sum_congr rfl
  intro n _
  rw [lift_mul hd f n]
  unfold ChenSquareSample.mode
  congr 2
  push_cast
  ring

theorem fourier_lift {d N : ℕ} {f : ℕ → ℝ} {C : ℝ} (hd : 0 < d)
    (h : FourierBound (Ioc N (2*N)) f C) :
    FourierBound (Ioc (d*N) (2*(d*N))) (lift d f) C := by
  intro α
  rw [prime_sum_lift hd N f α]
  exact h ((d : ℝ)*α)

theorem lift_mul_function (d : ℕ) (f g : ℕ → ℝ) (n : ℕ) :
    lift d (fun v => f v*g v) n = lift d f n * (g (n/d)) := by
  by_cases h : d ∣ n <;> simp [lift,h]

/-- On the shifted dyadic block, the residue row is exactly the image of the
short dyadic block. In particular, `d=5, c=1` keeps both boundary points exact. -/
theorem affine_block {d c : ℕ} (hc : c < d) (N : ℕ) :
    (Ioc N (2*N)).image (fun n => d*n+c) =
      ((Ioc (d*N+c) (2*(d*N+c))).filter (fun q => q%d=c)) := by
  have hd : 0 < d := (Nat.zero_le _).trans_lt hc
  have he : d*(2*N)=2*(d*N) := by ring
  ext q
  constructor
  · intro h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨hL,hU⟩ := mem_Ioc.mp hn
    have hl := Nat.mul_lt_mul_of_pos_left hL hd
    have hu := Nat.mul_le_mul_left d hU
    rw [he] at hu
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    simp [Nat.mul_comm d n,Nat.mod_eq_of_lt hc]
  · intro h
    obtain ⟨hI,hM⟩ := mem_filter.mp h
    obtain ⟨hL,hU⟩ := mem_Ioc.mp hI
    have hQ : d*(q/d)+c=q := by have hh := Nat.mod_add_div q d; rw [hM] at hh; omega
    refine mem_image.mpr ⟨q/d,mem_Ioc.mpr ⟨?_,?_⟩,hQ⟩
    · exact Nat.lt_of_mul_lt_mul_left (show d*N<d*(q/d) by omega)
    · by_contra! h
      have hh := Nat.mul_le_mul_left d (show 2*N+1≤q/d by omega)
      rw [Nat.mul_add,he,Nat.mul_one] at hh
      omega

theorem affine_block_iff {d c N n : ℕ} (hc : c<d) :
    d*n+c ∈ Ioc (d*N+c) (2*(d*N+c)) ↔ n ∈ Ioc N (2*N) := by
  have hd : 0 < d := (Nat.zero_le _).trans_lt hc
  have hEq : Function.Injective (fun n : ℕ => d*n+c) := fun i j h =>
    Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)
  have hRes : (d*n+c)%d = c := by simp [Nat.mul_comm d n,Nat.mod_eq_of_lt hc]
  constructor
  · intro h
    have hI : d*n+c ∈ (Ioc (d*N+c) (2*(d*N+c))).filter (fun q => q%d=c) := mem_filter.mpr ⟨h,hRes⟩
    rw [← affine_block hc] at hI
    obtain ⟨v,hv,h⟩ := mem_image.mp hI
    rwa [hEq h] at hv
  · intro h
    have hI : d*n+c ∈ (Ioc N (2*N)).image (fun v => d*v+c) := mem_image.mpr ⟨n,h,rfl⟩
    rw [affine_block hc] at hI
    exact (mem_filter.mp hI).1

theorem prime_sum_affine {d c : ℕ} (hc : c<d) (N : ℕ) (f : ℕ → ℝ) (ξ : ℝ) :
    primeSum (Ioc N (2*N)) (fun v => f (d*v+c)) ξ =
      primeSum (Ioc (d*N+c) (2*(d*N+c))) (ChenPrescribedProgressions.mask d c f) (ξ/d) *
        ChenSquareSample.mode (c : ℤ) (ξ/d) := by
  have hd : 0 < d := (Nat.zero_le _).trans_lt hc
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold primeSum ChenSquareSample.modes
  have he : (∑ q ∈ Ioc (d*N+c) (2*(d*N+c)),
      (ChenPrescribedProgressions.mask d c f q : ℂ)*ChenSquareSample.mode (-(q : ℤ)) (ξ/d)) =
      ∑ q ∈ (Ioc N (2*N)).image (fun v => d*v+c), (f q : ℂ)*ChenSquareSample.mode (-(q : ℤ)) (ξ/d) := by
    rw [affine_block hc,sum_filter]
    apply sum_congr rfl
    intro q _
    unfold ChenPrescribedProgressions.mask
    by_cases h : q%d=c
    · have hn : Nat.mod q d=c := h
      simp_all
    · have hn : ¬ Nat.mod q d=c := h
      simp_all
  rw [he,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)),sum_mul]
  apply sum_congr rfl
  intro v _
  rw [mul_assoc,← ChenSquareSample.mode_add]
  unfold ChenSquareSample.mode
  congr 2
  push_cast
  field_simp [hdR]
  ring

/-- A genuine array restricted to one congruence class and reindexed by the
quotient inherits the original Fourier bound, without any loss in its constant. -/
theorem fourier_affine {d c N : ℕ} {f : ℕ → ℝ} {C : ℝ} (hc : c<d)
    (h : FourierBound (Ioc (d*N+c) (2*(d*N+c))) f C) :
    FourierBound (Ioc N (2*N)) (fun v => f (d*v+c)) C := by
  intro ξ
  have hM := ChenPrescribedProgressions.fourier_mask ((Nat.zero_le _).trans_lt hc) hc h (ξ/(d : ℝ))
  have hu : ‖ChenSquareSample.mode (c : ℤ) (ξ/(d : ℝ))‖=1 := by
    simp [ChenSquareSample.mode,GoldbachTripleMomentCharacter.E,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [prime_sum_affine hc N f ξ,norm_mul,hu,mul_one]
  exact hM

#print axioms image_block
#print axioms prime_sum_lift
#print axioms fourier_lift
#print axioms affine_block
#print axioms fourier_affine

end Chen39FiveDilatedFourier
