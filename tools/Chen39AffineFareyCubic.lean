import Chen39AffineFareyFive
import Chen39FareyAliasBound

/-! An averaged, finite collision cost for the physical affine pair. -/

namespace Chen39AffineFareyCubic

open Finset Chen39AffineFareyRoots Chen39FareyAliasBound
open scoped BigOperators Classical

noncomputable section

def cubic (d h : ℕ) : ZMod d :=
  (h:ZMod d)*(5*(h:ZMod d)+2)*(5*(h:ZMod d)-2)

theorem cubic_zero_iff (d h : ℕ) : cubic d h=0 ↔ d∣collision h 0 := by
  unfold cubic collision
  rw [←Int.natCast_dvd_natCast,Int.dvd_natAbs,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [collisionValue,Int.cast_sub,Int.cast_mul,Int.cast_add]

def cubicRoots (d : ℕ) : Finset ℕ := (range d).filter (fun h => d∣collision h 0)

private def tag (p h : ℕ) : Fin 3 :=
  if (h:ZMod p)=0 then 0 else if 5*(h:ZMod p)-2=0 then 1 else 2

private theorem tag_zero (p h : ℕ) : tag p h=0 ↔ (h:ZMod p)=0 := by
  unfold tag
  split_ifs <;> simp_all

private theorem tag_one {p h : ℕ} (h₀ : (h:ZMod p)≠0) :
    tag p h=1 ↔ 5*(h:ZMod p)-2=0 := by
  unfold tag
  simp only [h₀,ite_false]
  split_ifs <;> simp_all

private theorem cancel_five {p : ℕ} (hp : p.Prime) {a b t : ZMod p} (ht : t=2 ∨ t=-2)
    (ha : 5*a=t) (hb : 5*b=t) : a=b := by
  let : Fact p.Prime := ⟨hp⟩
  have hf : (5:ZMod p)≠0 := by
    intro h
    have hzero : (0:ZMod p)=t := by simpa only [h,zero_mul] using ha
    have htwo : (2:ZMod p)=0 := by
      rcases ht with hT|hT <;> rw [hT] at hzero
      · exact hzero.symm
      · linear_combination hzero
    have hh : (1:ZMod p)=0 := by linear_combination 3*htwo-h
    exact one_ne_zero hh
  exact mul_left_cancel₀ hf (ha.trans hb.symm)

private theorem equal_local_of_tag {p a b : ℕ} (hp : p.Prime)
    (ha : cubic p a=0) (hb : cubic p b=0) (hTag : tag p a=tag p b) :
    (a:ZMod p)=(b:ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hZero : (a:ZMod p)=0 ↔ (b:ZMod p)=0 := by
    rw [←tag_zero,←tag_zero,hTag]
  by_cases ha₀ : (a:ZMod p)=0
  · exact ha₀.trans (hZero.mp ha₀).symm
  have hb₀ : (b:ZMod p)≠0 := fun h => ha₀ (hZero.mpr h)
  have hOne : 5*(a:ZMod p)-2=0 ↔ 5*(b:ZMod p)-2=0 := by
    rw [←tag_one ha₀,←tag_one hb₀,hTag]
  by_cases hA : 5*(a:ZMod p)-2=0
  · exact cancel_five hp (Or.inl rfl) (sub_eq_zero.mp hA) (sub_eq_zero.mp (hOne.mp hA))
  have hB : 5*(b:ZMod p)-2≠0 := fun h => hA (hOne.mpr h)
  unfold cubic at ha hb
  have ha' : 5*(a:ZMod p)+2=0 := by
    rcases mul_eq_zero.mp ha with h | h
    · exact (mul_eq_zero.mp h).resolve_left ha₀
    · exact (hA h).elim
  have hb' : 5*(b:ZMod p)+2=0 := by
    rcases mul_eq_zero.mp hb with h | h
    · exact (mul_eq_zero.mp h).resolve_left hb₀
    · exact (hB h).elim
  exact cancel_five hp (Or.inr rfl) (eq_neg_of_add_eq_zero_left ha') (eq_neg_of_add_eq_zero_left hb')

/-- The three line choices at each prime determine an actual CRT class. -/
theorem card_cubic_roots {d : ℕ} (hs : Squarefree d) :
    (cubicRoots d).card≤3^d.primeFactors.card := by
  let f (h : ℕ) (p : {p // p∈d.primeFactors}) := tag p h
  have hInj : Set.InjOn f (cubicRoots d : Set ℕ) := by
    intro a ha b hb he
    let diff := ((b:ℤ)-a).natAbs
    have hA := (mem_filter.mp ha).2
    have hB := (mem_filter.mp hb).2
    have hDiv (p : ℕ) (hp : p∈d.primeFactors) : p∣diff := by
      have hpD := Nat.dvd_of_mem_primeFactors hp
      have h := equal_local_of_tag (Nat.prime_of_mem_primeFactors hp)
        ((cubic_zero_iff p a).mpr (hpD.trans hA))
        ((cubic_zero_iff p b).mpr (hpD.trans hB)) (congrFun he ⟨p,hp⟩)
      have hm := (ZMod.natCast_eq_natCast_iff a b p).mp h
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp hm))
    have hd : d∣diff := by
      by_cases h₀ : diff=0
      · simp [h₀]
      rw [←Nat.prod_primeFactors_of_squarefree hs]
      apply (Nat.prod_primeFactors_dvd_iff h₀).mpr
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hDiv p hp,h₀⟩
    have hM : a≡b [MOD d] := Nat.modEq_iff_dvd.mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
    exact hM.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  have hs' := card_le_card_of_injOn f (t:=Finset.univ) (fun _ _ => mem_univ _) hInj
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hs'

theorem count_collision_divisors {d : ℕ} (hd : 0<d) (T : ℕ) :
    ((Icc 1 T).filter (fun h => d∣collision h 0)).card≤(T/d+1)*(cubicRoots d).card := by
  let S := (Icc 1 T).filter (fun h => d∣collision h 0)
  have h : S.card≤((range (T/d+1))×ˢcubicRoots d).card := by
    apply card_le_card_of_injOn (fun h : ℕ => (h/d,h%d))
    · intro h hh
      apply mem_product.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_iff.mpr
        (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hh).1).2)),?_⟩
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),?_⟩
      rw [←cubic_zero_iff]
      unfold cubic
      rw [(ZMod.natCast_eq_natCast_iff (h%d) h d).mpr (Nat.mod_modEq h d)]
      exact (cubic_zero_iff d h).mpr (mem_filter.mp hh).2
    · intro h _ h' _ he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      exact (Nat.mod_add_div h d).symm.trans (h₁.symm ▸ h₂.symm ▸ Nat.mod_add_div h' d)
  simpa only [card_product,card_range] using h

theorem averaged_finite_cost (D Y T : ℕ) :
    (∑ h∈Icc 1 T,aliasCost D Y (collision h 0)) ≤
      ∑ k∈(Ioc Y D).filter Squarefree,
        ((k.divisors.card:ℝ)/(k:ℝ))*((T/k+1:ℕ):ℝ)*(3:ℝ)^k.primeFactors.card := by
  unfold aliasCost
  rw [sum_comm]
  apply sum_le_sum
  intro k hk
  have hp : 0<k := lt_of_le_of_lt (Nat.zero_le Y) (mem_Ioc.mp (mem_filter.mp hk).1).1
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have h := (count_collision_divisors hp T).trans
    (Nat.mul_le_mul_left _ (card_cubic_roots (mem_filter.mp hk).2))
  have h' : ((((Icc 1 T).filter (fun h => k∣collision h 0)).card:ℕ):ℝ) ≤
      ((T/k+1:ℕ):ℝ)*(3:ℝ)^k.primeFactors.card := by exact_mod_cast h
  rw [mul_assoc,mul_comm _ (((k.divisors.card:ℕ):ℝ)/(k:ℝ))]
  exact mul_le_mul_of_nonneg_left h' (by positivity)

#print axioms card_cubic_roots
#print axioms averaged_finite_cost

end

end Chen39AffineFareyCubic

