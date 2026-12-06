import Chen39FareyRightPairs
import Chen39FareyRows
import Mathlib.Data.ZMod.Basic

/-! Root shift collisions for the genuine right coefficient on a full grid. -/

namespace Chen39FareyRootPairs

open Finset OAI.LargePrimeGaps Chen39FareyGrid Chen39FareyDispersion Chen39FareyRows
open Chen39FareyRightPairs
open scoped BigOperators Classical

noncomputable section

def collisionValue (a b : ℕ) : ℤ :=
  ((a:ℤ)-b)*((a:ℤ)-b+2)*((a:ℤ)-b-2)

def collision (a b : ℕ) : ℕ := (collisionValue a b).natAbs

def rootMatches (d a b : ℕ) : Finset (ℕ×ℕ) :=
  (roots d ×ˢ roots d).filter fun z => a+z.1 ≡ b+z.2 [MOD d]

def rootTransform (d : ℕ) (r : ℚ) : ℂ :=
  ∑ u∈roots d, bvExp ((u:ℝ)*(r:ℝ))

theorem collision_zero_iff (a b : ℕ) :
    collision a b=0 ↔ a=b ∨ a+2=b ∨ b+2=a := by
  unfold collision collisionValue
  rw [Int.natAbs_eq_zero]
  simp only [mul_eq_zero]
  omega

theorem roots_match_card_le (d a b : ℕ) :
    (rootMatches d a b).card ≤ (roots d).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    exact (mem_product.mp (mem_filter.mp hz).1).1
  · intro u hu v hv huvl
    have hU := (mem_filter.mp hu).2
    have hV := (mem_filter.mp hv).2
    have he : b+u.2 ≡ b+v.2 [MOD d] :=
      hU.symm.trans (huvl.symm ▸ hV)
    have hRight := he.add_left_cancel' b
    exact Prod.ext huvl (hRight.eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hu).1).2).1)
      (mem_range.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hv).1).2).1))

private theorem collision_dvd_of_roots {d a b u v : ℕ}
    (hu : u∈roots d) (hv : v∈roots d) (hEq : a+u≡b+v [MOD d]) :
    d∣collision a b := by
  have hU : (u:ZMod d)*((u:ZMod d)+2)=0 := by
    rw [←Nat.cast_ofNat,←Nat.cast_add,←Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact (mem_filter.mp hu).2
  have hV : (v:ZMod d)*((v:ZMod d)+2)=0 := by
    rw [←Nat.cast_ofNat,←Nat.cast_add,←Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact (mem_filter.mp hv).2
  have hAdd := (ZMod.natCast_eq_natCast_iff (a+u) (b+v) d).mpr hEq
  push_cast at hAdd
  have hDiff : (a:ZMod d)-(b:ZMod d)=(v:ZMod d)-(u:ZMod d) := by
    linear_combination hAdd
  have hFactor :
      ((v:ZMod d)-u)*((v:ZMod d)-u+2)*((v:ZMod d)-u-2) =
      ((v:ZMod d)-2-3*(u:ZMod d))*((v:ZMod d)*((v:ZMod d)+2))+
        (3*(v:ZMod d)-(u:ZMod d)+2)*((u:ZMod d)*((u:ZMod d)+2)) := by ring
  rw [collision,←Int.natCast_dvd_natCast,Int.dvd_natAbs,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast [collisionValue]
  rw [hDiff,hFactor,hU,hV]
  simp

theorem roots_match_card_supported (d a b : ℕ) :
    (rootMatches d a b).card ≤ if d∣collision a b then (roots d).card else 0 := by
  by_cases h : d∣collision a b
  · simpa only [h,ite_true] using roots_match_card_le d a b
  · have hEmpty : rootMatches d a b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hUV,hEq⟩ := mem_filter.mp hz
      obtain ⟨hU,hV⟩ := mem_product.mp hUV
      exact h (collision_dvd_of_roots hU hV hEq)
    simp [h,hEmpty]

theorem collision_size {a b M : ℕ} (ha : a<M) (hb : b<M) :
    collision a b ≤ (M+2)^3 := by
  have H (r : ℤ) (hr : -2≤r ∧ r≤2) :
      ((a:ℤ)-b+r).natAbs≤M+2 := by
    by_cases h : 0≤(a:ℤ)-b+r
    · have h' := Int.natAbs_of_nonneg h
      omega
    · have h' := Int.natAbs_of_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
      rw [Int.natAbs_neg] at h'
      omega
  have h₀ := H 0 (by decide)
  have h₁ := H 2 (by decide)
  have h₂ := H (-2) (by decide)
  unfold collision collisionValue
  rw [Int.natAbs_mul,Int.natAbs_mul,pow_succ,pow_two]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (by simpa only [add_zero] using h₀) h₁)
    (by simpa only [sub_eq_add_neg] using h₂)

private theorem rooted_phase {M d : ℕ} (B : Fin M→ℂ) (r : ℚ) :
    phaseSum ((univ : Finset (Fin M)) ×ˢ roots d)
      (fun z : Fin M×ℕ => (z.1:ℕ)+z.2) (fun z => B z.1) r =
        rootTransform d r*transform B r := by
  unfold phaseSum rootTransform transform
  rw [mul_comm,sum_mul_sum,sum_product]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro u _
  rw [Nat.cast_add,add_mul,bvExp_add]
  ring

private theorem pair_expansion {M d : ℕ} (B : Fin M→ℂ) :
    (∑ x∈((univ : Finset (Fin M))×ˢroots d),∑ y∈((univ : Finset (Fin M))×ˢroots d),
      if (x.1:ℕ)+x.2 ≡ (y.1:ℕ)+y.2 [MOD d] then ‖B x.1‖*‖B y.1‖ else 0) =
      ∑ q : Fin M,∑ t : Fin M,(‖B q‖*‖B t‖)*((rootMatches d q t).card:ℝ) := by
  simp only [sum_product]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  let F (z : ℕ×ℕ) := if (q:ℕ)+z.1 ≡ (t:ℕ)+z.2 [MOD d] then ‖B q‖*‖B t‖ else 0
  calc
    _ = ∑ z∈roots d×ˢroots d,F z := (sum_product ..).symm
    _ = _ := by
      unfold F
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

/-- The full numerator grid keeps the root multiplicities inside an actual
difference congruence. This applies to arbitrary finite right coefficients. -/
theorem rooted_grid_upper {M d : ℕ} (hd : 0<d) (B : Fin M→ℂ) :
    (∑ r∈grid d,‖rootTransform d r*transform B r‖^2) ≤
      (d:ℝ)*∑ q : Fin M,∑ t : Fin M,(‖B q‖*‖B t‖)*((rootMatches d q t).card:ℝ) := by
  have h := grid_square_upper hd ((univ : Finset (Fin M))×ˢroots d)
    (fun z : Fin M×ℕ => (z.1:ℕ)+z.2) (fun z => B z.1)
  rw [pair_expansion B] at h
  simp_rw [rooted_phase B] at h
  exact h

#print axioms roots_match_card_supported
#print axioms collision_size
#print axioms rooted_grid_upper

end

end Chen39FareyRootPairs

