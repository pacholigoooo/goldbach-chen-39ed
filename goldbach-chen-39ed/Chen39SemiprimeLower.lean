import Chen39SemiprimeInventory
import Chen39SemiprimeLowerWeight

namespace Chen39SemiprimeLower

open Finset Filter Chen39ScaledPrimeBands Chen39SemiprimeWeight Chen39SwitchedPrimeInterval
open Chen39SemiprimeInventory Chen39SemiprimeLowerWeight
open private Chen39SemiprimeInventory.split_power Chen39SemiprimeInventory.lower_half
  Chen39SemiprimeInventory.upper_le from Chen39SemiprimeInventory
open scoped Topology Classical
noncomputable section

def inner (X : ℕ) (a b : ℝ) := between ((X:ℝ)^(1-b)) ((1/2:ℝ)*(X:ℝ)^(1-a))

theorem inner_swap_mem {X : ℕ} {a b : ℝ} (hx : 480≤X) {z : ℕ × ℕ}
    (hz : z∈pairsFrom X (inner X a b)) : z.swap ∈ inventory X a b := by
  rcases z with ⟨s,r⟩
  obtain ⟨hmem,hl,hu⟩ := mem_filter.mp hz
  obtain ⟨hs,hr⟩ := mem_product.mp hmem
  obtain ⟨hsp,hsL,hsU⟩ := (mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) (1-b))
    (show 0 ≤ (1/2:ℝ)*(X:ℝ)^(1-a) by positivity)).mp hs
  have hrp := (Nat.mem_primesLE.mp hr).2
  have hx₀ : 0<X := by omega
  have hprod : (s:ℝ)*r ≤ X := by exact_mod_cast hu.trans (Chen39SemiprimeInventory.upper_le X)
  have hlprod : (X:ℝ) < 2*((s:ℝ)*r) := by
    have hl' : (lower X:ℝ) < (s:ℝ)*r := by exact_mod_cast hl
    linarith only [Chen39SemiprimeInventory.lower_half hx,hl']
  have hA := Chen39SemiprimeInventory.split_power hx₀ a
  have hB := Chen39SemiprimeInventory.split_power hx₀ b
  have hR₁ : (X:ℝ)^a<r := by
    by_contra! h
    have H := mul_le_mul hsU h (Nat.cast_nonneg r)
      (show 0 ≤ (1/2:ℝ)*(X:ℝ)^(1-a) by positivity)
    nlinarith only [H,hlprod,hA]
  have hR₂ : (r:ℝ) ≤ (X:ℝ)^b := by
    by_contra! h
    have H := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hx₀) (1-b))
    have H' := mul_le_mul_of_nonneg_right hsL.le (Nat.cast_nonneg r)
    nlinarith only [hB,H,H',hprod]
  have hr' := (mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
    (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mpr ⟨hrp,hR₁,hR₂⟩
  have hsX := (Nat.le_mul_of_pos_right s hrp.pos).trans (hu.trans (Chen39SemiprimeInventory.upper_le X))
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hr',Nat.mem_primesLE.mpr ⟨hsX,hsp⟩⟩,
    by change lower X < r*s; rwa [mul_comm],
    by change r*s ≤ upper X; rwa [mul_comm]⟩

theorem first_log_lower {X : ℕ} {a b : ℝ} (hx : 480≤X) :
    ∑ w ∈ pairsFrom X (inner X a b), Real.log (w.2:ℝ) ≤
      ∑ z ∈ inventory X a b, Real.log (z.1:ℝ) := by
  let S := (pairsFrom X (inner X a b)).image Prod.swap
  have hi : ∑ z ∈ S, Real.log (z.1:ℝ) = ∑ w ∈ pairsFrom X (inner X a b), Real.log (w.2:ℝ) := by
    unfold S
    rw [sum_image]
    · rfl
    · intro u _ v _ h
      exact Prod.swap_injective h
  rw [← hi]
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    exact inner_swap_mem hx hz
  · intro w hw _
    have h := (mem_product.mp (mem_filter.mp hw).1).1
    have hp := ((mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
      (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp h).1
    exact Real.log_nonneg (Nat.one_le_cast.mpr hp.one_lt.le)

private theorem sum_logs_lower {a b δ : ℝ} (ha : 0<a) (hab : a<b) (hb : b<1)
    (hδ : 0<δ) (hδ' : δ≤1/24) :
    ∀ᶠ X : ℕ in atTop, (1/24-δ)*(X:ℝ)*(Real.log (b/a)+Real.log ((1-a)/(1-b))-2*δ) ≤
      ∑ z ∈ inventory X a b, (Real.log (z.1:ℝ)+Real.log (z.2:ℝ)) := by
  have h₁ := scaled_limit (a:=a) (b:=b) (c:=1) (d:=1) ha hab.le zero_lt_one le_rfl
  have h₂ := scaled_limit_strict (a:=1-b) (b:=1-a) (c:=1) (d:=1/2)
    (by linarith) (by linarith) zero_lt_one (by norm_num)
  simp only [one_mul] at h₁ h₂
  have hm₁ := h₁.eventually_const_le (show Real.log (b/a)-δ<Real.log (b/a) by linarith)
  have hm₂ := h₂.eventually_const_le (show Real.log ((1-a)/(1-b))-δ<Real.log ((1-a)/(1-b)) by linarith)
  filter_upwards [eventually_ge_atTop (480:ℕ),sum_second_log_lower hb hδ,
    sum_second_log_lower (show 1-a<1 by linarith) hδ,hm₁,hm₂] with X hx hs₁ hs₂ hM₁ hM₂
  have H₁ := hs₁ (smaller X a b) (by
    intro p h
    obtain ⟨hp,_,hU⟩ := (mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
      (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp h
    exact ⟨hp.pos,hU⟩)
  have H₂ := hs₂ (inner X a b) (by
    intro p h
    obtain ⟨hp,_,hU⟩ := (mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) (1-b))
      (show 0 ≤ (1/2:ℝ)*(X:ℝ)^(1-a) by positivity)).mp h
    have hpow := Real.rpow_nonneg (Nat.cast_nonneg X) (1-a)
    exact ⟨hp.pos,by linarith only [hU,hpow]⟩)
  let K := (1/24-δ)*(X:ℝ)
  have hK : 0≤K := mul_nonneg (sub_nonneg.mpr hδ') (Nat.cast_nonneg X)
  change Real.log (b/a)-δ ≤ ∑ p ∈ smaller X a b, 1/(p:ℝ) at hM₁
  change Real.log ((1-a)/(1-b))-δ ≤ ∑ p ∈ inner X a b, 1/(p:ℝ) at hM₂
  change K*_ ≤ (∑ z ∈ inventory X a b, Real.log (z.2:ℝ)) at H₁
  rw [sum_add_distrib]
  have HL := H₂.trans (first_log_lower (a:=a) (b:=b) hx)
  have H := add_le_add ((mul_le_mul_of_nonneg_left hM₂ hK).trans HL)
    ((mul_le_mul_of_nonneg_left hM₁ hK).trans H₁)
  change K*(Real.log ((1-a)/(1-b))-δ)+K*(Real.log (b/a)-δ) ≤ _ at H
  exact (show K*(Real.log (b/a)+Real.log ((1-a)/(1-b))-2*δ) =
    K*(Real.log ((1-a)/(1-b))-δ)+K*(Real.log (b/a)-δ) by ring).le.trans H

/-- The lower bound matches the upper bound with the full two-prime density. -/
theorem band_lower {a b ε : ℝ} (ha : 0<a) (hab : a<b) (hb : b<1) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ((Real.log (b/a)+Real.log ((1-a)/(1-b)))/24-ε)*(X:ℝ)/Real.log X ≤
      ((inventory X a b).card:ℝ) := by
  let C := Real.log (b/a)+Real.log ((1-a)/(1-b))
  have hC : 0≤C := add_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab.le))
    (Real.log_nonneg ((one_le_div (by linarith : (0:ℝ)<1-b)).mpr (by linarith)))
  let δ := min (1/48) (ε/(C+1))
  have hden : 0<C+1 := by positivity
  have hδ : 0<δ := lt_min (by norm_num) (div_pos hε hden)
  have hδ' : δ≤1/24 := (min_le_left _ _).trans (by norm_num)
  have he := (le_div_iff₀ hden).mp (show δ ≤ ε/(C+1) from min_le_right _ _)
  have hc : C/24-ε ≤ (1/24-δ)*(C-2*δ) := by nlinarith only [he,hδ.le,sq_nonneg δ]
  filter_upwards [sum_logs_lower ha hab hb hδ hδ',eventually_ge_atTop (2:ℕ)] with X hS hx
  have hx₁ : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have htotal (z : ℕ × ℕ) (hz : z∈inventory X a b) :
      Real.log (z.1:ℝ)+Real.log (z.2:ℝ)≤Real.log (X:ℝ) := by
    obtain ⟨hmem,_,hprod⟩ := mem_filter.mp hz
    obtain ⟨hr,hs⟩ := mem_product.mp hmem
    have hrp := ((mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
      (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp hr).1
    have hsp := (Nat.mem_primesLE.mp hs).2
    rw [← Real.log_mul (Nat.cast_pos.mpr hrp.pos).ne' (Nat.cast_pos.mpr hsp.pos).ne']
    apply Real.log_le_log (mul_pos (Nat.cast_pos.mpr hrp.pos) (Nat.cast_pos.mpr hsp.pos))
    exact_mod_cast hprod.trans (Chen39SemiprimeInventory.upper_le X)
  apply (div_le_iff₀ (Real.log_pos hx₁)).mpr
  calc _ ≤ ((1/24-δ)*(C-2*δ))*(X:ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg X)
    _ = (1/24-δ)*(X:ℝ)*(C-2*δ) := by ring
    _ ≤ _ := hS
    _ ≤ ∑ _z ∈ inventory X a b, Real.log (X:ℝ) := sum_le_sum htotal
    _ = _ := by rw [sum_const,nsmul_eq_mul]

#print axioms first_log_lower
#print axioms band_lower

end
end Chen39SemiprimeLower
