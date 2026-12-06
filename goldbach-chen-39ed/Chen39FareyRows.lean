import Conjectures.Goldbach.QuarticSquareSlice
import Conjectures.Goldbach.RoughFifthMass

namespace Chen39FareyRows

open Finset OAI.LargePrimeGaps
open scoped Classical
noncomputable section

def roots (d : ℕ) := (range d).filter fun u => d ∣ u*(u+2)

/-- Even at the prime two, recording which factors divide the first
linear form gives an injection into the divisors of a squarefree modulus. -/
theorem card_roots_le {d : ℕ} (hs : Squarefree d) : (roots d).card ≤ d.divisors.card := by
  apply card_le_card_of_injOn (Nat.gcd d)
  · intro u hu
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hs.ne_zero⟩
  · intro u hu v hv he
    obtain ⟨hu',huP⟩ := mem_filter.mp hu
    obtain ⟨hv',hvP⟩ := mem_filter.mp hv
    let g := Nat.gcd d u
    let m := d/g
    have hg : g∣d := Nat.gcd_dvd_left _ _
    have hgm : g*m=d := Nat.mul_div_cancel' hg
    have hcop : g.Coprime m := Nat.coprime_of_squarefree_mul (hgm.symm ▸ hs)
    have hgv : g ∣ v := by dsimp [g]; rw [he]; exact Nat.gcd_dvd_right d v
    have h₁ : u ≡ v [MOD g] := (Nat.gcd_dvd_right d u).modEq_zero_nat.trans hgv.zero_modEq_nat
    have other (z : ℕ) (hz : d ∣ z*(z+2)) : d/Nat.gcd d z ∣ z+2 :=
      (Nat.coprime_div_gcd_of_squarefree (n:=z) hs).dvd_of_dvd_mul_left
        ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d z)).trans hz)
    have hv₂ : m ∣ v+2 := by simpa only [m,g,he] using other v hvP
    have h₂ : u ≡ v [MOD m] := Nat.ModEq.add_right_cancel' 2
      ((other u huP).modEq_zero_nat.trans hv₂.zero_modEq_nat)
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h₁,h₂⟩
    rw [hgm] at h
    exact h.eq_of_lt_of_lt (mem_range.mp hu') (mem_range.mp hv')

def multiples (D k : ℕ) := (Icc 1 D).filter fun d => k∣d

theorem harmonic_multiples (D : ℕ) {k : ℕ} (hk : 0<k) :
    (∑ d ∈ multiples D k,1/(d:ℝ)) ≤ (1/(k:ℝ))*(harmonic D:ℝ) := by
  let S := multiples D k
  let F := S.image (fun d => d/k)
  have hprop (d : ℕ) (hd : d∈S) : 0<d/k ∧ d/k≤D ∧ d/k*k=d := by
    obtain ⟨hmem,hkd⟩ := mem_filter.mp hd
    obtain ⟨hd₁,hdD⟩ := mem_Icc.mp hmem
    have he := Nat.div_mul_cancel hkd
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hkd) hk,
      (Nat.div_le_self _ _).trans hdD,he⟩
  have hF : F⊆ Icc 1 D := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨(hprop d hd).1,(hprop d hd).2.1⟩
  have hI : ∑ m ∈ F, 1/(m:ℝ) = ∑ d ∈ S,1/((d/k:ℕ):ℝ) := by
    unfold F
    rw [sum_image]
    intro d hd e he h
    exact (hprop d hd).2.2.symm.trans ((congrArg (fun t : ℕ => t*k) h).trans (hprop e he).2.2)
  have hall : (harmonic D:ℝ) = ∑ m ∈ Icc 1 D, 1/(m:ℝ) := by
    rw [harmonic_eq_sum_Icc,Rat.cast_sum]
    simp only [Rat.cast_inv,Rat.cast_natCast,one_div]
  have hsplit (d : ℕ) (hd : d∈S) :
      1/(d:ℝ) = (1/(k:ℝ))*(1/(d/k:ℕ)) := by
    have he : ((d/k:ℕ):ℝ)*(k:ℝ)=(d:ℝ) := by exact_mod_cast (hprop d hd).2.2
    rw [← he]
    ring
  calc _ = ∑ d ∈ S, (1/(k:ℝ))*(1/(d/k:ℕ)) := sum_congr rfl hsplit
    _ = (1/(k:ℝ))*(∑ m ∈ F,1/(m:ℝ)) := by rw [← mul_sum,hI]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hall ▸ sum_le_sum_of_subset_of_nonneg hF
      (fun m _ _ => by positivity)) (by positivity)

def coefficient (T : Finset ℕ) (w : ℕ → ℂ) (r : ℚ) : ℂ :=
  ∑ d ∈ T,(w d/(d:ℂ))*(∑ u ∈ roots d,bvExp ((u:ℝ)*(r:ℝ)))

/-- The bound applies to any subcollection of moduli actually producing
the reduced frequency. No distribution hypothesis on the right input is used. -/
theorem coefficient_bound {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ, 0<C ∧ ∀ (D : ℕ) (r : ℚ) (T : Finset ℕ) (w : ℕ → ℂ),
      T ⊆ multiples D r.den → (∀ d∈T, ‖w d‖≤1) →
      (∀ d∈T, w d≠0 → Squarefree d) →
      ‖coefficient T w r‖ ≤ (C*(D:ℝ)^η)*(1/(r.den:ℝ))*(harmonic D:ℝ) := by
  obtain ⟨C,hC,hτ⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound η hη
  refine ⟨C,hC,?_⟩
  intro D r T w hT hw hsf
  let K := C*(D:ℝ)^η
  have hK : 0≤K := mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg D) η)
  have hpoint (d : ℕ) (hd : d∈T) :
      ‖(w d/(d:ℂ))*(∑ u ∈ roots d,bvExp ((u:ℝ)*(r:ℝ)))‖ ≤ K*(1/(d:ℝ)) := by
    have hdD := (mem_Icc.mp (mem_filter.mp (hT hd)).1).2
    by_cases hzero : w d=0
    · simpa only [hzero,zero_div,zero_mul,norm_zero] using
        mul_nonneg hK (by positivity : (0:ℝ)≤1/(d:ℝ))
    have hinner : ‖∑ u ∈ roots d,bvExp ((u:ℝ)*(r:ℝ))‖ ≤ K := by
      calc _ ≤ ∑ u ∈ roots d,‖bvExp ((u:ℝ)*(r:ℝ))‖ := norm_sum_le _ _
        _ = ((roots d).card:ℝ) := by simp
        _ ≤ (d.divisors.card:ℝ) := Nat.cast_le.mpr (card_roots_le (hsf d hd hzero))
        _ ≤ C*(d:ℝ)^η := hτ d
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg d) (Nat.cast_le.mpr hdD) hη.le) hC.le
    rw [norm_mul,norm_div,Complex.norm_natCast,mul_comm K]
    exact mul_le_mul (div_le_div_of_nonneg_right (hw d hd) (Nat.cast_nonneg d))
      hinner (norm_nonneg _) (by positivity)
  have hs := (norm_sum_le _ _).trans (sum_le_sum hpoint)
  rw [← mul_sum] at hs
  have hm := (sum_le_sum_of_subset_of_nonneg hT (f:=fun d : ℕ => 1/(d:ℝ))
    (fun d _ _ => by positivity)).trans (harmonic_multiples D r.den_pos)
  exact (hs.trans (mul_le_mul_of_nonneg_left hm hK)).trans_eq (by ring)

#print axioms card_roots_le
#print axioms harmonic_multiples
#print axioms coefficient_bound

end
end Chen39FareyRows
