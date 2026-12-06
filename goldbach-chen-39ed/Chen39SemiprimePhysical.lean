import Chen39SemiprimeInventory

namespace Chen39SemiprimePhysical

open Finset Filter Chen39ScaledPrimeBands Chen39SemiprimeWeight Chen39SemiprimeInventory
open Chen39SwitchedPrimeInterval
open scoped Topology Classical
noncomputable section

/-- Label the smaller prime first, include both edges of its band, and keep
the integer endpoints of the actual shifted prime window. -/
def sorted (X : ℕ) (a b : ℝ) : Finset (ℕ × ℕ) :=
  (X.primesLE ×ˢ X.primesLE).filter fun z =>
    z.1≤z.2 ∧ (X:ℝ)^a≤z.1 ∧ (z.1:ℝ)≤(X:ℝ)^b ∧
      5*X/6+6<z.1*z.2 ∧ z.1*z.2≤7*X/8+6

private theorem sorted_unique {r s u v : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hu : u.Prime) (hv : v.Prime) (hrs : r ≤ s) (huv : u ≤ v) (he : r*s=u*v) :
    (r,s)=(u,v) := by
  have first_factor_bound (a b c d : ℕ) (ha : a.Prime) (hc : c.Prime) (hd : d.Prime) (hcd : c ≤ d)
      (heq : a*b=c*d) : c≤a := by
    have h : a ∣ c*d := heq ▸ dvd_mul_right a b
    rcases ha.dvd_mul.mp h with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq ha hc).mp h).ge
    · exact hcd.trans_eq ((Nat.prime_dvd_prime_iff_eq ha hd).mp h).symm
  have hru := le_antisymm (first_factor_bound u v r s hu hr hs hrs he.symm)
    (first_factor_bound r s u v hr hu hv huv he)
  subst u
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hr.pos he)

/-- The shifted upper endpoint contributes at most twelve distinct integers
and each of those admits at most one sorted pair of primes. -/
theorem card_le_unshifted {X : ℕ} (hx : 2≤X) {a' a b : ℝ} (h'a : a'<a) :
    (sorted X a b).card ≤ (inventory X a' b).card+12 := by
  let S := sorted X a b
  let good (z : ℕ × ℕ) := z.1*z.2≤upper X
  have hpart := card_filter_add_card_filter_not (s:=S) good
  have hx₁ : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hgood : S.filter good ⊆ inventory X a' b := by
    intro z hz
    obtain ⟨hS,hU⟩ := mem_filter.mp hz
    obtain ⟨hbox,_,hL,hR,hprod,_⟩ := mem_filter.mp hS
    obtain ⟨hr,hs⟩ := mem_product.mp hbox
    have hr' := (mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a')
      (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mpr
      ⟨(Nat.mem_primesLE.mp hr).2,(Real.rpow_lt_rpow_of_exponent_lt hx₁ h'a).trans_le hL,hR⟩
    have hlow : lower X ≤ 5*X/6+6 := by unfold lower; omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hr',hs⟩,hlow.trans_lt hprod,hU⟩
  have hbad : (S.filter fun z => ¬good z).card ≤ (Ioc (upper X) (upper X+12)).card := by
    apply card_le_card_of_injOn (fun z => z.1*z.2)
    · intro z hz
      obtain ⟨hS,hn⟩ := mem_filter.mp hz
      obtain ⟨_,_,_,_,_,hU⟩ := mem_filter.mp hS
      have hu : 7*X/8+6 ≤ upper X+12 := by unfold upper; omega
      exact mem_Ioc.mpr ⟨lt_of_not_ge hn,hU.trans hu⟩
    · rintro ⟨r,s⟩ hx' ⟨u,v⟩ hy' he
      obtain ⟨hb₁,hrs,_⟩ := mem_filter.mp (mem_filter.mp hx').1
      obtain ⟨hb₂,huv,_⟩ := mem_filter.mp (mem_filter.mp hy').1
      obtain ⟨hr,hs⟩ := mem_product.mp hb₁
      obtain ⟨hu,hv⟩ := mem_product.mp hb₂
      exact sorted_unique (Nat.mem_primesLE.mp hr).2 (Nat.mem_primesLE.mp hs).2
        (Nat.mem_primesLE.mp hu).2 (Nat.mem_primesLE.mp hv).2 hrs huv he
  have hb : (S.filter fun z => ¬good z).card ≤ 12 := by simpa using hbad
  exact hpart ▸ Nat.add_le_add (card_le_card hgood) hb

private theorem loosen {a b ε : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1) (hε : 0<ε) :
    ∃ t : ℝ, t<a ∧ 0<t ∧ (Real.log (b/t)+Real.log ((1-t)/(1-b)))/24 ≤
      (Real.log (b/a)+Real.log ((1-a)/(1-b)))/24+ε := by
  let f := fun t : ℝ => (Real.log (b/t)+Real.log ((1-t)/(1-b)))/24
  have hba := (div_pos (ha.trans_le hab) ha).ne'
  have hab' := (div_pos (show 0<1-a by linarith) (show 0<1-b by linarith)).ne'
  have hf : ContinuousAt f a := by
    dsimp only [f]
    fun_prop (disch := first | exact hba | exact hab' | exact ha.ne' | positivity)
  have h := (frequently_lt_nhds a).and_eventually
    ((eventually_gt_nhds ha).and (hf.tendsto.eventually_lt_const (show f a<f a+ε by linarith)))
  obtain ⟨t,ht,ht₀,hf'⟩ := h.exists
  exact ⟨t,ht,ht₀,hf'.le⟩

/-- Raw two-prime stock on the same shifted interval used to bound the
semiprime contribution. Both endpoints of the exponent band are included. -/
theorem sorted_band_upper {a b ε : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ((sorted X a b).card:ℝ) ≤
      ((Real.log (b/a)+Real.log ((1-a)/(1-b)))/24+ε)*(X:ℝ)/Real.log X := by
  let δ := ε/3
  have hδ : 0<δ := div_pos hε (by norm_num)
  obtain ⟨t,ht,ht₀,htC⟩ := loosen ha hab hb hδ
  have hsmall := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0<δ/12 by positivity)
  filter_upwards [band_upper ht₀ (ht.le.trans hab) hb hδ,hsmall,
    eventually_ge_atTop (2:ℕ)] with X hraw hL hx
  have hx₁ : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hlog := Real.log_pos hx₁
  have hx₀ : (0:ℝ) ≤ X := Nat.cast_nonneg X
  have hL' : Real.log (X:ℝ) ≤ δ/12*(X:ℝ) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg hlog.le,
      abs_of_nonneg hx₀] using hL
  have h12 : (12:ℝ)≤δ*(X:ℝ)/Real.log X := (le_div_iff₀ hlog).mpr (by nlinarith only [hL'])
  have hc : ((sorted X a b).card:ℝ) ≤ ((inventory X t b).card:ℝ)+12 := by
    exact_mod_cast card_le_unshifted hx (b:=b) ht
  have hfactor : (Real.log (b/t)+Real.log ((1-t)/(1-b)))/24+δ+δ ≤
      (Real.log (b/a)+Real.log ((1-a)/(1-b)))/24+ε := by
    dsimp only [δ] at htC ⊢
    linarith only [htC]
  calc _ ≤ _ := hc.trans (add_le_add hraw h12)
    _ = ((Real.log (b/t)+Real.log ((1-t)/(1-b)))/24+δ+δ)*(X:ℝ)/Real.log X := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg X)) hlog.le

#print axioms card_le_unshifted
#print axioms sorted_band_upper

end
end Chen39SemiprimePhysical
