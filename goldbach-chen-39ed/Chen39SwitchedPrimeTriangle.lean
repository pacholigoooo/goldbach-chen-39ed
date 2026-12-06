import Chen39SwitchedPrimeCover
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Chen39SwitchedPrimeTriangle

open Filter Finset Chen39SwitchedPrimeBands Chen39SwitchedPrimeInterval Chen39SwitchedPrimeCover
open scoped Topology Classical
noncomputable section

def cells (A B : ℕ) : Finset (ℕ × ℕ) :=
  (Icc A B ×ˢ Icc (B-1) (2*B)).filter (fun ij => ij.1+ij.2 < 2*B)

def bin (D : ℕ) (ij : ℕ × ℕ) : Box :=
  ⟨(ij.1:ℝ)/D,((ij.1:ℝ)+1)/D,(ij.2:ℝ)/D,((ij.2:ℝ)+1)/D⟩

def window (X : ℕ) (a : ℝ) : Finset Triple :=
  ((X.primesLE ×ˢ X.primesLE).sigma (fun _ => X.primesLE)).filter fun z =>
    let p := z.1.1
    let r := z.1.2
    let s := z.2
    lower X < p*r*s ∧ p*r*s ≤ upper X ∧ (X:ℝ)^a ≤ p ∧ (p:ℝ) ≤ (X:ℝ)^(1/3:ℝ) ∧
      (X:ℝ)^(1/3:ℝ) ≤ r ∧ (X:ℝ)^(1/3:ℝ) ≤ s

def rank (D : ℕ) (u : ℝ) := ⌈(D:ℝ)*u⌉₊ - 1

private theorem rank_interval {D : ℕ} {u : ℝ} (hD : 0 < D) (hu : 0 < u) :
    (rank D u:ℝ) < (D:ℝ)*u ∧ (D:ℝ)*u ≤ (rank D u:ℝ)+1 := by
  have hp : 0 < (D:ℝ)*u := mul_pos (Nat.cast_pos.mpr hD) hu
  have hn : 0 < ⌈(D:ℝ)*u⌉₊ := Nat.ceil_pos.mpr hp
  have he : rank D u + 1 = ⌈(D:ℝ)*u⌉₊ := by unfold rank; omega
  have hc : (rank D u:ℝ)+1 = (⌈(D:ℝ)*u⌉₊:ℝ) := by exact_mod_cast he
  constructor
  · linarith only [hc,Nat.ceil_lt_add_one hp.le]
  · rw [hc]
    exact Nat.le_ceil _

private theorem factor_in_bin {D X p : ℕ} (hD : 0 < D) (hX : (1:ℝ)<X) (hp : p.Prime) :
    let i := rank D (Real.logb X p)
    p ∈ band X ((i:ℝ)/D) (((i:ℝ)+1)/D) := by
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h := rank_interval hD ((Real.logb_pos_iff hX hp₀).mpr (Nat.one_lt_cast.mpr hp.one_lt))
  have d₀ : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  exact mem_band.mpr ⟨hp,(Real.lt_logb_iff_rpow_lt hX hp₀).mp
    ((div_lt_iff₀ d₀).mpr (by simpa only [mul_comm (Real.logb (X:ℝ) p) _] using h.1)),
    (Real.logb_le_iff_le_rpow hX hp₀).mp ((le_div_iff₀ d₀).mpr
    (by simpa only [mul_comm (Real.logb (X:ℝ) p) _] using h.2))⟩

theorem bin_valid {A B : ℕ} (hA : 0 < A) (hB : 3 ≤ B) {ij : ℕ × ℕ} (hij : ij ∈ cells A B) :
    (bin (3*B) ij).Valid := by
  rcases ij with ⟨i,j⟩
  obtain ⟨hr,hs⟩ := mem_filter.mp hij
  obtain ⟨hi,hj⟩ := mem_product.mp hr
  obtain ⟨hAi,_⟩ := mem_Icc.mp hi
  obtain ⟨hBj,_⟩ := mem_Icc.mp hj
  change i+j<2*B at hs
  have hd : (0:ℝ)<(3*B:ℕ) := by exact_mod_cast (show 0<3*B by omega)
  have hi₀ : 0 < (i:ℝ) := Nat.cast_pos.mpr (hA.trans_le hAi)
  have hj₀ : 0 < (j:ℝ) := Nat.cast_pos.mpr (show 0<j by omega)
  change 0<(i:ℝ)/(3*B:ℕ) ∧ _ ∧ 0<(j:ℝ)/(3*B:ℕ) ∧ _ ∧ _
  refine ⟨div_pos hi₀ hd,div_le_div_of_nonneg_right (by linarith) hd.le,div_pos hj₀ hd,
    div_le_div_of_nonneg_right (by linarith) hd.le,?_⟩
  change ((i:ℝ)+1)/(3*B:ℕ)+((j:ℝ)+1)/(3*B:ℕ)<1
  rw [← add_div,div_lt_one hd]
  have hk : (i:ℝ)+j+2 < (3*B:ℕ) := by exact_mod_cast (show i+j+2<3*B by omega)
  linarith only [hk]

theorem cover {A B X : ℕ} {a : ℝ} (hB : 3 ≤ B) (hX : 2 ≤ X) (hA : (A:ℝ)<(3*B:ℕ)*a) :
    window X a ⊆ (cells A B).biUnion (fun ij => labels X (bin (3*B) ij)) := by
  rintro ⟨⟨p,r⟩,s⟩ hz
  obtain ⟨hBox,hL,hU,hpa,hp3,hr3,hs3⟩ := mem_filter.mp hz
  obtain ⟨hh,hhS⟩ := mem_sigma.mp hBox
  obtain ⟨hhP,hhR⟩ := mem_product.mp hh
  have hp := (Nat.mem_primesLE.mp hhP).2
  have hr := (Nat.mem_primesLE.mp hhR).2
  have hs := (Nat.mem_primesLE.mp hhS).2
  have hx : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hD : 0 < 3*B := by omega
  have hd : 0 < ((3*B:ℕ):ℝ) := Nat.cast_pos.mpr hD
  let x := Real.logb X p
  let y := Real.logb X r
  let z := Real.logb X s
  have hp₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr.pos
  have hs₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr hs.pos
  have hpL : a ≤ x := (Real.le_logb_iff_rpow_le hx hp₀).2 hpa
  have hpH : x ≤ 1/3 := (Real.logb_le_iff_le_rpow hx hp₀).2 hp3
  have hrL : 1/3 ≤ y := (Real.le_logb_iff_rpow_le hx hr₀).2 hr3
  have hsL : 1/3 ≤ z := (Real.le_logb_iff_rpow_le hx hs₀).2 hs3
  have htotal : x+y+z ≤ 1 := by
    apply (Real.rpow_le_rpow_left_iff hx).mp
    dsimp [x,y,z]
    have hx₀ := zero_lt_one.trans hx
    rw [Real.rpow_add hx₀,Real.rpow_add hx₀,Real.rpow_logb hx₀ hx.ne' hp₀,
      Real.rpow_logb hx₀ hx.ne' hr₀,Real.rpow_logb hx₀ hx.ne' hs₀,Real.rpow_one]
    have hu : upper X ≤ X := by unfold upper; omega
    exact_mod_cast (show p*r*s ≤ X from hU.trans hu)
  have h₁ := rank_interval hD ((Real.logb_pos_iff hx hp₀).mpr (Nat.one_lt_cast.mpr hp.one_lt))
  have h₂ := rank_interval hD ((Real.logb_pos_iff hx hr₀).mpr (Nat.one_lt_cast.mpr hr.one_lt))
  let i := rank (3*B) x
  let j := rank (3*B) y
  change (i:ℝ)<(3*B:ℕ)*x ∧ (3*B:ℕ)*x ≤ (i:ℝ)+1 at h₁
  change (j:ℝ)<(3*B:ℕ)*y ∧ (3*B:ℕ)*y ≤ (j:ℝ)+1 at h₂
  have he : ((3*B:ℕ):ℝ) = 3*(B:ℝ) := by norm_cast
  have hd₃ : ((3*B:ℕ):ℝ)*(1/3)=(B:ℝ) := by rw [he]; ring
  have hd₂ : ((3*B:ℕ):ℝ)*(2/3)=2*(B:ℝ) := by rw [he]; ring
  have hi₁ : A < i+1 := by
    exact_mod_cast hA.trans_le ((mul_le_mul_of_nonneg_left hpL hd.le).trans h₁.2)
  have hi₂ : i < B := by exact_mod_cast h₁.1.trans_le ((mul_le_mul_of_nonneg_left hpH hd.le).trans_eq hd₃)
  have hj₁ : B ≤ j+1 := by
    exact_mod_cast hd₃.ge.trans ((mul_le_mul_of_nonneg_left hrL hd.le).trans h₂.2)
  have hsum : i+j < 2*B := by
    have hxy : x+y ≤ 2/3 := by linarith only [htotal,hsL]
    have hto := (mul_le_mul_of_nonneg_left hxy hd.le).trans_eq hd₂
    rw [mul_add] at hto
    exact_mod_cast (add_lt_add h₁.1 h₂.1).trans_le hto
  have hcell : (i,j) ∈ cells A B := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,hi₂.le⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,hsum⟩
  apply mem_biUnion.mpr ⟨(i,j),hcell,?_⟩
  apply mem_labels.mpr
  refine ⟨factor_in_bin hD hx hp,factor_in_bin hD hx hr,?_⟩
  apply (mem_lastPrimes (Nat.mul_pos hp.pos hr.pos)).mpr
  exact ⟨hs,by simpa only [mul_comm s (p*r)] using hL,by simpa only [mul_comm s (p*r)] using hU⟩

theorem window_upper {A B : ℕ} {a ε : ℝ} (hA : 0 < A) (hB : 3 ≤ B)
    (hcut : (A:ℝ)<(3*B:ℕ)*a) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((window X a).card:ℝ) ≤
      ((∑ ij ∈ cells A B,(bin (3*B) ij).coefficient)+ε)*(X:ℝ)/Real.log X :=
  finite_cover_upper (cells A B) (bin (3*B)) (fun X => window X a) (fun _ h => bin_valid hA hB h)
    ((eventually_ge_atTop (2:ℕ)).mono (fun _ h => cover hB h hcut)) hε

#print axioms window_upper

end
end Chen39SwitchedPrimeTriangle
