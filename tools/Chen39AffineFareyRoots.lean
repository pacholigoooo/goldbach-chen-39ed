import Chen39FareyRightPairs
import Chen39FareyRows
import Mathlib.Data.ZMod.Basic

/-! The affine left alphabet of the forced-five B branch. -/

namespace Chen39AffineFareyRoots

open Finset OAI.LargePrimeGaps Chen39FareyGrid Chen39FareyDispersion
open Chen39FareyRightPairs
open scoped BigOperators Classical

noncomputable section

def linear (v : ℕ) : ℕ := 5*v-2

def poly (v : ℕ) : ℕ := v*linear v

def roots (d : ℕ) : Finset ℕ := (range d).filter (fun v => d∣poly v)

private theorem cast_poly (d v : ℕ) :
    (poly v:ZMod d)=(v:ZMod d)*(5*(v:ZMod d)-2) := by
  by_cases hv : v=0
  · subst v
    norm_num [poly,linear]
  · unfold poly linear
    rw [Nat.cast_mul,Nat.cast_sub (show 2≤5*v by omega),Nat.cast_mul]
    norm_num

theorem root_congr {d a b : ℕ} (h : a ≡ b [MOD d]) : d∣poly a ↔ d∣poly b := by
  rw [←ZMod.natCast_eq_zero_iff,←ZMod.natCast_eq_zero_iff,cast_poly,cast_poly]
  rw [(ZMod.natCast_eq_natCast_iff a b d).mpr h]

theorem roots_five : roots 5 = ({0} : Finset ℕ) := by decide

/-- This is the full prime-power statement, including the case of a composite
modulus with arbitrarily high five-adic valuation. -/
theorem five_pow_dvd_iff (r v : ℕ) : 5^r∣poly v ↔ 5^r∣v := by
  by_cases hv : v=0
  · simp [hv,poly]
  have h : Nat.Coprime 5 (linear v) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (by unfold linear; omega)
  exact ⟨(h.pow_left r).dvd_of_dvd_mul_right,fun hv => hv.trans (dvd_mul_right ..)⟩

theorem root_five_factor {d v r : ℕ} (hr : 5^r∣d) (hv : v∈roots d) : 5^r∣v :=
  (five_pow_dvd_iff r v).mp (hr.trans (mem_filter.mp hv).2)

theorem card_roots_le {d : ℕ} (hs : Squarefree d) : (roots d).card ≤ d.divisors.card := by
  apply card_le_card_of_injOn (Nat.gcd d)
  · intro v hv
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hs.ne_zero⟩
  · intro u hu v hv he
    obtain ⟨hu',huP⟩ := mem_filter.mp hu
    obtain ⟨hv',hvP⟩ := mem_filter.mp hv
    let g := Nat.gcd d u
    let m := d/g
    have hg : g∣d := Nat.gcd_dvd_left _ _
    have hgm : g*m=d := Nat.mul_div_cancel' hg
    have hcop : g.Coprime m := Nat.coprime_of_squarefree_mul (hgm.symm ▸ hs)
    have hgv : g∣v := by dsimp [g]; rw [he]; exact Nat.gcd_dvd_right d v
    have h₁ : u ≡ v [MOD g] := (Nat.gcd_dvd_right d u).modEq_zero_nat.trans hgv.zero_modEq_nat
    have other (z : ℕ) (hz : d∣poly z) : d/Nat.gcd d z∣linear z :=
      (Nat.coprime_div_gcd_of_squarefree (n:=z) hs).dvd_of_dvd_mul_left
        ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d z)).trans hz)
    have hU : m∣linear u := other u huP
    have hV : m∣linear v := by simpa only [m,g,he] using other v hvP
    have h₂ : u ≡ v [MOD m] := by
      by_cases hm : m=1
      · simp only [hm,Nat.ModEq,Nat.mod_one]
      have hu₀ : u≠0 := fun h => hm (by
        simpa only [m,g,h,Nat.coprime_zero_right] using Nat.coprime_div_gcd_of_squarefree (n:=u) hs)
      have hv₀ : v≠0 := fun h => hm (by
        have hc : m.Coprime v := by simpa only [m,g,he] using Nat.coprime_div_gcd_of_squarefree (n:=v) hs
        simpa only [h,Nat.coprime_zero_right] using hc)
      have h5 : m.Coprime 5 := ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
        (fun hd => by have hl := hd.trans hU; unfold linear at hl; omega)).symm
      have hp : 5*u ≡ 5*v [MOD m] := by
        simpa only [linear,Nat.sub_add_cancel (show 2≤5*u by omega),
          Nat.sub_add_cancel (show 2≤5*v by omega)] using
          (hU.modEq_zero_nat.trans hV.zero_modEq_nat).add_right 2
      exact Nat.ModEq.cancel_left_of_coprime h5 hp
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h₁,h₂⟩
    rw [hgm] at h
    exact h.eq_of_lt_of_lt (mem_range.mp hu') (mem_range.mp hv')

private theorem reduce_root {h e u : ℕ} (hh : 0<h) (hu : u∈roots (h*e)) : u%h∈roots h := by
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hh),
    (root_congr (Nat.mod_modEq u h)).mpr ((dvd_mul_right h e).trans (mem_filter.mp hu).2)⟩

theorem uniform_fiber {h e : ℕ} (hh : 0<h) (he : 0<e) (hc : h.Coprime e)
    {a : ℕ} (ha : a∈roots h) :
    ((roots (h*e)).filter (fun u : ℕ => u%h=a)).card=(roots e).card := by
  have halt := mem_range.mp (mem_filter.mp ha).1
  have haroot := (mem_filter.mp ha).2
  apply card_bij (fun u _ => u%e)
  · intro u hu
    have hde := (dvd_mul_left e h).trans (mem_filter.mp (mem_filter.mp hu).1).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ he),(root_congr (Nat.mod_modEq u e)).mpr hde⟩
  · intro u hu v hv heq
    have hmod : u ≡ v [MOD h*e] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨(mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm,heq⟩
    exact hmod.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp (mem_filter.mp hu).1).1)
      (mem_range.mp (mem_filter.mp (mem_filter.mp hv).1).1)
  · intro v hv
    let z := Nat.chineseRemainder hc a v
    have hzroot : h*e ∣ poly (z:ℕ) :=
      hc.mul_dvd_of_dvd_of_dvd ((root_congr z.prop.1).mpr haroot)
        ((root_congr z.prop.2).mpr (mem_filter.mp hv).2)
    have hza : (z:ℕ)%h=a := (show (z:ℕ)%h=a%h from z.prop.1).trans (Nat.mod_eq_of_lt halt)
    have hzv : (z:ℕ)%e=v := (show (z:ℕ)%e=v%e from z.prop.2).trans
      (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hv).1))
    exact ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainder_lt_mul hc a v hh.ne' he.ne'),hzroot⟩,hza⟩,hzv⟩

theorem sum_reduced {h e : ℕ} (hh : 0<h) (he : 0<e) (hc : h.Coprime e) (F : ℕ→ℂ) :
    (∑ u∈roots (h*e),F (u%h))=((roots e).card:ℂ)*∑ a∈roots h,F a := by
  have hmaps : ∀ u∈roots (h*e),u%h∈roots h := fun _ hu => reduce_root hh hu
  rw [←sum_fiberwise_of_maps_to hmaps,mul_sum]
  apply sum_congr rfl
  intro a ha
  have H : (∑ u∈(roots (h*e)).filter (fun u : ℕ => u%h=a),F (u%h)) =
      ∑ _u∈(roots (h*e)).filter (fun u : ℕ => u%h=a),F a :=
    sum_congr rfl (fun _ hu => congrArg F (mem_filter.mp hu).2)
  rw [H,sum_const,nsmul_eq_mul,uniform_fiber hh he hc ha]

def collisionValue (a b : ℕ) : ℤ :=
  ((a:ℤ)-b)*(5*((a:ℤ)-b)+2)*(5*((a:ℤ)-b)-2)

def collision (a b : ℕ) : ℕ := (collisionValue a b).natAbs

def rootMatches (d a b : ℕ) : Finset (ℕ×ℕ) :=
  (roots d ×ˢ roots d).filter fun z => a+z.1 ≡ b+z.2 [MOD d]

def rootTransform (d : ℕ) (r : ℚ) : ℂ :=
  ∑ u∈roots d, bvExp ((u:ℝ)*(r:ℝ))

theorem collision_zero_iff (a b : ℕ) :
    collision a b=0 ↔ a=b := by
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
  have hU := (ZMod.natCast_eq_zero_iff (poly u) d).mpr (mem_filter.mp hu).2
  have hV := (ZMod.natCast_eq_zero_iff (poly v) d).mpr (mem_filter.mp hv).2
  rw [cast_poly] at hU hV
  have hAdd := (ZMod.natCast_eq_natCast_iff (a+u) (b+v) d).mpr hEq
  push_cast at hAdd
  have hDiff : (a:ZMod d)-(b:ZMod d)=(v:ZMod d)-(u:ZMod d) := by
    linear_combination hAdd
  have hFactor :
      ((v:ZMod d)-u)*(5*((v:ZMod d)-u)+2)*(5*((v:ZMod d)-u)-2) =
      (5*(v:ZMod d)+2-15*(u:ZMod d))*((v:ZMod d)*(5*(v:ZMod d)-2))+
        (15*(v:ZMod d)-5*(u:ZMod d)-2)*((u:ZMod d)*(5*(u:ZMod d)-2)) := by ring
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
    collision a b ≤ (5*M+2)^3 := by
  have H (c k : ℤ) (hc : 0≤c ∧ c≤5) (hk : -2≤k ∧ k≤2) :
      (c*((a:ℤ)-b)+k).natAbs≤5*M+2 := by
    by_cases h : 0≤c*((a:ℤ)-b)+k
    · have hi := Int.natAbs_of_nonneg h
      have hUp : c*((a:ℤ)-b) ≤ 5*M :=
        calc
          _ ≤ c*(M:ℤ) := mul_le_mul_of_nonneg_left (by omega) hc.1
          _ ≤ 5*(M:ℤ) := mul_le_mul_of_nonneg_right hc.2 (by positivity)
      omega
    · have hi := Int.natAbs_of_nonneg (neg_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
      rw [Int.natAbs_neg] at hi
      have hLo : c*(-(M:ℤ)) ≤ c*((a:ℤ)-b) := mul_le_mul_of_nonneg_left (by omega) hc.1
      have hL : -(5*(M:ℤ))≤c*(-(M:ℤ)) := by
        have := mul_le_mul_of_nonneg_right hc.2 (show 0≤(M:ℤ) by positivity)
        linarith
      omega
  have h₀ := H 1 0 (by decide) (by decide)
  have h₁ := H 5 2 (by decide) (by decide)
  have h₂ := H 5 (-2) (by decide) (by decide)
  unfold collision collisionValue
  rw [Int.natAbs_mul,Int.natAbs_mul,pow_succ,pow_two]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (by simpa only [one_mul,add_zero] using h₀) h₁)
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

#print axioms roots_five
#print axioms five_pow_dvd_iff
#print axioms card_roots_le
#print axioms uniform_fiber
#print axioms roots_match_card_supported
#print axioms collision_size
#print axioms rooted_grid_upper

end

end Chen39AffineFareyRoots

