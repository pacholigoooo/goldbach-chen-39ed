import Chen39ScaledPrimeBands
import Chen39SemiprimeWeight

namespace Chen39SemiprimeInventory

open Finset Filter Chen39ScaledPrimeBands Chen39SemiprimeWeight Chen39SwitchedPrimeInterval
open scoped Topology Classical
noncomputable section

def smaller (X : ℕ) (a b : ℝ) := between ((X:ℝ)^a) ((X:ℝ)^b)

def larger (X : ℕ) (a b : ℝ) := between ((1/2:ℝ)*(X:ℝ)^(1-b)) ((X:ℝ)^(1-a))

def inventory (X : ℕ) (a b : ℝ) := pairsFrom X (smaller X a b)

private theorem split_power {X : ℕ} (hx : 0<X) (a : ℝ) :
    (X:ℝ)^a*(X:ℝ)^(1-a) = X := by
  rw [← Real.rpow_add (Nat.cast_pos.mpr hx),add_sub_cancel,Real.rpow_one]

private theorem lower_half {X : ℕ} (hx : 480≤X) : (X:ℝ) ≤ 2*(lower X:ℝ) := by
  exact_mod_cast (show X ≤ 2*lower X by unfold lower; omega)

private theorem upper_le (X : ℕ) : upper X ≤ X := by unfold upper; omega

theorem swap_mem {X : ℕ} {a b : ℝ} (hx : 480≤X) {z : ℕ × ℕ} (hz : z∈inventory X a b) :
    z.swap ∈ pairsFrom X (larger X a b) := by
  rcases z with ⟨r,s⟩
  obtain ⟨hmem,hl,hu⟩ := mem_filter.mp hz
  obtain ⟨hr,hs⟩ := mem_product.mp hmem
  obtain ⟨hrp,hra,hrb⟩ := (mem_between
    (Real.rpow_nonneg (Nat.cast_nonneg X) a) (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp hr
  obtain ⟨_,hsp⟩ := Nat.mem_primesLE.mp hs
  have hx₀ : 0<X := by omega
  have hprod : (r:ℝ)*s ≤ X := by exact_mod_cast hu.trans (upper_le X)
  have hlprod : (X:ℝ) < 2*((r:ℝ)*s) := by
    have hl' : (lower X:ℝ) < (r:ℝ)*s := by exact_mod_cast hl
    linarith only [lower_half hx,hl']
  have hb := split_power hx₀ b
  have ha := split_power hx₀ a
  have hS₁ : (1/2:ℝ)*(X:ℝ)^(1-b)<s := by
    by_contra! h
    have H := mul_le_mul hrb h (Nat.cast_nonneg s) (Real.rpow_nonneg (Nat.cast_nonneg X) b)
    nlinarith only [H,hlprod,hb]
  have hS₂ : (s:ℝ) ≤ (X:ℝ)^(1-a) := by
    by_contra! h
    have H := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hx₀) a)
    have H' := mul_le_mul_of_nonneg_right hra.le (Nat.cast_nonneg s)
    nlinarith only [ha,H,H',hprod]
  have hss := (mem_between (show 0 ≤ (1/2:ℝ)*(X:ℝ)^(1-b) by positivity)
    (Real.rpow_nonneg (Nat.cast_nonneg X) (1-a))).mpr ⟨hsp,hS₁,hS₂⟩
  have hrr := (Nat.le_mul_of_pos_right r hsp.pos).trans (hu.trans (upper_le X))
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hss,Nat.mem_primesLE.mpr ⟨hrr,hrp⟩⟩,
    by change lower X < s*r; rwa [mul_comm],
    by change s*r ≤ upper X; rwa [mul_comm]⟩

theorem first_log_upper {X : ℕ} {a b : ℝ} (hx : 480≤X) :
    ∑ z ∈ inventory X a b, Real.log (z.1:ℝ) ≤
      ∑ w ∈ pairsFrom X (larger X a b), Real.log (w.2:ℝ) := by
  let S := (inventory X a b).image Prod.swap
  have hi : ∑ w ∈ S, Real.log (w.2:ℝ) = ∑ z ∈ inventory X a b, Real.log (z.1:ℝ) := by
    unfold S
    rw [sum_image]
    · rfl
    · intro u _ v _ h
      exact Prod.swap_injective h
  rw [← hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact swap_mem hx hz
  · intro w hw _
    have hp := (Nat.mem_primesLE.mp (mem_product.mp (mem_filter.mp hw).1).2).2
    exact Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)

private theorem sum_logs_upper {a b δ : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1) (hδ : 0<δ) :
    ∀ᶠ X : ℕ in atTop, (∑ z ∈ inventory X a b, (Real.log (z.1:ℝ)+Real.log (z.2:ℝ))) ≤
      (1/24+δ)*(X:ℝ)*(Real.log (b/a)+Real.log ((1-a)/(1-b))+2*δ) := by
  have h₁ := scaled_limit (a:=a) (b:=b) (c:=1) (d:=1) ha hab zero_lt_one le_rfl
  have h₂ := scaled_limit (a:=1-b) (b:=1-a) (c:=1/2) (d:=1)
    (by linarith) (by linarith) (by norm_num) (by norm_num)
  simp only [one_mul] at h₁ h₂
  have hm₁ := h₁.eventually_le_const (show Real.log (b/a)<Real.log (b/a)+δ by linarith)
  have hm₂ := h₂.eventually_le_const (show Real.log ((1-a)/(1-b))<Real.log ((1-a)/(1-b))+δ by linarith)
  filter_upwards [eventually_ge_atTop (480:ℕ),sum_second_log_upper hb hδ,
    sum_second_log_upper (show 1-a<1 by linarith) hδ,hm₁,hm₂] with X hx hs₁ hs₂ hM₁ hM₂
  have H₁ := hs₁ (smaller X a b) (by
    intro p h
    obtain ⟨hp,_,hU⟩ := (mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
      (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp h
    exact ⟨hp.pos,hU⟩)
  have H₂ := hs₂ (larger X a b) (by
    intro p h
    obtain ⟨hp,_,hU⟩ := (mem_between (show 0 ≤ (1/2:ℝ)*(X:ℝ)^(1-b) by positivity)
      (Real.rpow_nonneg (Nat.cast_nonneg X) (1-a))).mp h
    exact ⟨hp.pos,hU⟩)
  let K := (1/24+δ)*(X:ℝ)
  have hK : 0≤K := by dsimp [K]; positivity
  change ∑ p ∈ smaller X a b, 1/(p:ℝ) ≤ Real.log (b/a)+δ at hM₁
  change ∑ p ∈ larger X a b, 1/(p:ℝ) ≤ Real.log ((1-a)/(1-b))+δ at hM₂
  change (∑ z ∈ inventory X a b, Real.log (z.2:ℝ)) ≤ K*_ at H₁
  rw [sum_add_distrib]
  have HL := (first_log_upper (a:=a) (b:=b) hx).trans H₂
  have H := add_le_add (HL.trans (mul_le_mul_of_nonneg_left hM₂ hK))
    (H₁.trans (mul_le_mul_of_nonneg_left hM₁ hK))
  change _ ≤ K*(Real.log ((1-a)/(1-b))+δ)+K*(Real.log (b/a)+δ) at H
  exact H.trans_eq (by ring)

private theorem choose_error {C ε : ℝ} (hC : 0≤C) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ (1+δ)*(1/24+δ)*(C+2*δ) ≤ C/24+ε := by
  let δ := min 1 (ε/(6*(C+1)))
  have hden : 0<6*(C+1) := by positivity
  have hδ : 0<δ := lt_min zero_lt_one (div_pos hε hden)
  have h₁ : δ≤1 := min_le_left _ _
  have h₂ := (le_div_iff₀ hden).mp (show δ ≤ ε/(6*(C+1)) from min_le_right _ _)
  let F := (1+δ)*(1/24+δ)
  have hF : F ≤ 1/24+3*δ := by
    dsimp only [F]
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr h₁),hδ.le]
  have hF' : F≤3 := by
    dsimp only [F]
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr h₁),h₁]
  refine ⟨δ,hδ,?_⟩
  change F*(C+2*δ) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right hF hC,
    mul_le_mul_of_nonneg_right hF' hδ.le,mul_nonneg hδ.le hC,h₂]

private theorem log_card {a b δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ X : ℕ in atTop, ((inventory X a b).card:ℝ)*Real.log (X:ℝ) ≤
      (1+δ)*(∑ z ∈ inventory X a b, (Real.log (z.1:ℝ)+Real.log (z.2:ℝ))) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (480:ℕ),
    hg.eventually_ge_atTop ((1+δ)*Real.log 2/δ)] with X hx hX
  have hx₀ : 0<(X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hδL := (div_le_iff₀ hδ).mp hX
  change (1+δ)*Real.log 2 ≤ Real.log (X:ℝ)*δ at hδL
  rw [mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z hz
  obtain ⟨hMem,hl,_⟩ := mem_filter.mp hz
  obtain ⟨hr,hs⟩ := mem_product.mp hMem
  obtain ⟨hrp,_,_⟩ := (mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
    (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp hr
  have hsp := (Nat.mem_primesLE.mp hs).2
  have hl' : (lower X:ℝ)<(z.1:ℝ)*(z.2:ℝ) := by exact_mod_cast hl
  have harg : (X:ℝ) ≤ 2*((z.1:ℝ)*(z.2:ℝ)) := by linarith only [lower_half hx,hl']
  have hlog := Real.log_le_log hx₀ harg
  rw [Real.log_mul (by norm_num) (mul_pos (Nat.cast_pos.mpr hrp.pos) (Nat.cast_pos.mpr hsp.pos)).ne',
    Real.log_mul (Nat.cast_pos.mpr hrp.pos).ne' (Nat.cast_pos.mpr hsp.pos).ne'] at hlog
  nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0≤1+δ by linarith),hδL]

/-- The physical, ordered two-prime stock in any fixed factor band. -/
theorem band_upper {a b ε : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ((inventory X a b).card:ℝ) ≤
      ((Real.log (b/a)+Real.log ((1-a)/(1-b)))/24+ε)*(X:ℝ)/Real.log X := by
  let C := Real.log (b/a)+Real.log ((1-a)/(1-b))
  have hC : 0≤C := add_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab))
    (Real.log_nonneg ((one_le_div (by linarith : (0:ℝ)<1-b)).mpr (by linarith)))
  obtain ⟨δ,hδ,hcoef⟩ := choose_error hC hε
  filter_upwards [eventually_ge_atTop (2:ℕ),log_card (a:=a) (b:=b) hδ,
    sum_logs_upper ha hab hb hδ] with X hx h1 h2
  have hx₁ : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  apply (le_div_iff₀ (Real.log_pos hx₁)).mpr
  have H := h1.trans (mul_le_mul_of_nonneg_left h2 (show 0≤1+δ by linarith))
  change _ ≤ (C/24+ε)*(X:ℝ)
  calc _ ≤ (1+δ)*((1/24+δ)*(X:ℝ)*(C+2*δ)) := H
    _ = ((1+δ)*(1/24+δ)*(C+2*δ))*(X:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg X)

#print axioms first_log_upper
#print axioms sum_logs_upper
#print axioms band_upper

end
end Chen39SemiprimeInventory
