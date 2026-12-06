import Chen39SemiprimeLogMoment
import Chen39SemiprimePhysical

namespace Chen39PhysicalLogMoment

open Finset Filter Chen39ScaledPrimeBands Chen39SwitchedPrimeInterval Chen39SemiprimeWeight
open Chen39SemiprimeInventory Chen39SemiprimeLogMoment
open private Chen39SemiprimePhysical.sorted_unique from Chen39SemiprimePhysical
open scoped Topology Classical
noncomputable section

def stock (X : ℕ) (a b : ℝ) : Finset (ℕ×ℕ) :=
  (smaller X a b ×ˢ X.primesLE).filter fun z =>
    5*X/6+6<z.1*z.2 ∧ z.1*z.2≤7*X/8+6

def weight (z : ℕ×ℕ) : ℝ := Real.log z.1*Real.log z.2

private theorem weight_nonneg (z : ℕ×ℕ) : 0≤weight z :=
  mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

private theorem key_inj {r s u v : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hu : u.Prime) (hv : v.Prime) (he : r*s=u*v)
    (ht : (if r ≤ s then (0:ℕ) else 1)=(if u ≤ v then 0 else 1)) : (r,s)=(u,v) := by
  by_cases h : r ≤ s
  · by_cases k : u ≤ v
    · exact Chen39SemiprimePhysical.sorted_unique hr hs hu hv h k he
    · simp [h,k] at ht
  · by_cases k : u ≤ v
    · simp [h,k] at ht
    · have he' : s*r=v*u := (Nat.mul_comm ..).trans (he.trans (Nat.mul_comm ..))
      exact congrArg Prod.swap (Chen39SemiprimePhysical.sorted_unique hs hr hv hu
        (le_of_not_ge h) (le_of_not_ge k) he')

private theorem stripe_card {X : ℕ} {a b : ℝ} (m : ℕ) {F : Finset (ℕ×ℕ)}
    (h : ∀ z∈F, z∈smaller X a b ×ˢ X.primesLE ∧ m < z.1*z.2 ∧ z.1*z.2 ≤ m+12) :
    F.card≤24 := by
  let f (z : ℕ×ℕ) := (z.1*z.2, if z.1≤z.2 then (0:ℕ) else 1)
  let G := Ioc m (m+12) ×ˢ range 2
  have primes {z : ℕ×ℕ} (hz : z∈F) : z.1.Prime ∧ z.2.Prime := by
    obtain ⟨hp,hq⟩ := mem_product.mp (h z hz).1
    exact ⟨((mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
      (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp hp).1,(Nat.mem_primesLE.mp hq).2⟩
  have hc : F.card≤G.card := by
    apply card_le_card_of_injOn f
    · intro z hz
      exact mem_product.mpr ⟨mem_Ioc.mpr (h z hz).2,mem_range.mpr (by dsimp [f]; split <;> decide)⟩
    · rintro ⟨r,s⟩ hr ⟨u,v⟩ hu he
      exact key_inj (primes hr).1 (primes hr).2 (primes hu).1 (primes hu).2
        (congrArg Prod.fst he) (congrArg Prod.snd he)
  simpa [G] using hc

private theorem compare {A B : Finset (ℕ×ℕ)} {X : ℕ}
    (hcount : (A.filter (fun z => z∉B)).card≤24)
    (hwt : ∀ z∈A, weight z≤(Real.log X)^2) :
    ∑ z∈A, weight z ≤ ∑ z∈B, weight z + 24*(Real.log X)^2 := by
  rw [←sum_filter_add_sum_filter_not A (fun z => z∈B) weight]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.mp hz).2)
      (fun z _ _ => weight_nonneg z)
  · calc _ ≤ ∑ _z ∈ A.filter (fun z => z∉B), (Real.log X)^2 :=
          sum_le_sum (fun z hz => hwt z (mem_filter.mp hz).1)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (sq_nonneg _)

theorem shift_error {X : ℕ} (hX : 120≤X) (a b : ℝ) :
    |(∑ z∈stock X a b, weight z)-logMass X a b| ≤ 24*(Real.log X)^2 := by
  let A := inventory X a b
  let B := stock X a b
  let L := lower X
  let U := upper X
  have hL : L≤5*X/6+6 ∧ 5*X/6+6≤L+12 := by dsimp [L,lower]; omega
  have hU : U≤7*X/8+6 ∧ 7*X/8+6≤U+12 := by dsimp [U,upper]; omega
  have hwt {z : ℕ×ℕ} (hbox : z∈smaller X a b ×ˢ X.primesLE) (hprod : z.1*z.2≤X) :
      weight z≤(Real.log X)^2 := by
    obtain ⟨hp,hq⟩ := mem_product.mp hbox
    have hr := ((mem_between (Real.rpow_nonneg (Nat.cast_nonneg X) a)
      (Real.rpow_nonneg (Nat.cast_nonneg X) b)).mp hp).1
    obtain ⟨hsX,hs⟩ := Nat.mem_primesLE.mp hq
    have hrX := (Nat.le_mul_of_pos_right z.1 hs.pos).trans hprod
    rw [pow_two]
    exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hr.pos) (Nat.cast_le.mpr hrX))
      (Real.log_le_log (Nat.cast_pos.mpr hs.pos) (Nat.cast_le.mpr hsX)) (Real.log_natCast_nonneg _)
      (Real.log_natCast_nonneg _)
  have ha : (A.filter (fun z => z∉B)).card≤24 := by
    apply stripe_card (X:=X) (a:=a) (b:=b) L
    intro z hz
    obtain ⟨hzA,hzB⟩ := mem_filter.mp hz
    obtain ⟨hb,hl,hu⟩ := mem_filter.mp hzA
    have hn : ¬5*X/6+6<z.1*z.2 := fun ht => hzB (mem_filter.mpr ⟨hb,ht,hu.trans hU.1⟩)
    exact ⟨hb,hl,(le_of_not_gt hn).trans hL.2⟩
  have hb : (B.filter (fun z => z∉A)).card≤24 := by
    apply stripe_card (X:=X) (a:=a) (b:=b) U
    intro z hz
    obtain ⟨hzB,hzA⟩ := mem_filter.mp hz
    obtain ⟨hb,hl,hu⟩ := mem_filter.mp hzB
    have hn : ¬z.1*z.2≤U := fun ht => hzA (mem_filter.mpr ⟨hb,hL.1.trans_lt hl,ht⟩)
    exact ⟨hb,lt_of_not_ge hn,hu.trans hU.2⟩
  have H₁ := compare ha (fun z hz => hwt (mem_filter.mp hz).1
    ((mem_filter.mp hz).2.2.trans (by unfold upper; omega : upper X≤X)))
  have H₂ := compare hb (fun z hz => hwt (mem_filter.mp hz).1
    ((mem_filter.mp hz).2.2.trans (by omega : 7*X/8+6≤X)))
  change |(∑ z∈B,weight z)-(∑ z∈A,weight z)| ≤ _
  exact abs_le.mpr ⟨by linarith only [H₁],by linarith only [H₂]⟩

/-- Both factors are genuine primes. The test retains the exact +6 physical
window and the half-open first-factor band from the divisor moment. -/
theorem physical_weight_limit {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1) :
    Tendsto (fun X : ℕ => (∑ z∈stock X a b,weight z)/((X:ℝ)*Real.log X)) atTop
      (𝓝 ((b-a)/24)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm := Metric.tendsto_nhds.mp (log_mass_limit ha hab hb) (ε/2) (half_pos hε)
  have he := (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_natCast_atTop_atTop (R:=ℝ))).bound
    (show 0<ε/48 by positivity)
  filter_upwards [hm,he,eventually_ge_atTop (120:ℕ)] with X hmass herr hX
  have hx : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hx₀ := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  have hl : Real.log X ≤ ε/48*(X:ℝ) := by
    simpa only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg hlog.le,
      abs_of_nonneg hx₀.le] using herr
  have ht := (abs_le.mp (shift_error hX a b))
  rw [Real.dist_eq,abs_lt] at hmass ⊢
  have habs := (lt_div_iff₀ (mul_pos hx₀ hlog)).mp ((lt_sub_iff_add_lt.mp hmass.1))
  have habs' := (div_lt_iff₀ (mul_pos hx₀ hlog)).mp ((sub_lt_iff_lt_add.mp hmass.2))
  rw [lt_sub_iff_add_lt,sub_lt_iff_lt_add]
  constructor
  · apply (lt_div_iff₀ (mul_pos hx₀ hlog)).mpr
    nlinarith only [ht.1,habs,mul_le_mul_of_nonneg_right hl hlog.le]
  · apply (div_lt_iff₀ (mul_pos hx₀ hlog)).mpr
    nlinarith only [ht.2,habs',mul_le_mul_of_nonneg_right hl hlog.le]

#print axioms shift_error
#print axioms physical_weight_limit

end
end Chen39PhysicalLogMoment
