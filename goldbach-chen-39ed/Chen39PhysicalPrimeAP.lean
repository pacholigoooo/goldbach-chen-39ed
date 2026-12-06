import Chen39PhysicalLogMoment
import Mathlib.NumberTheory.LSeries.WeakPNT

namespace Chen39PhysicalPrimeAP

open Finset Filter Chen39ScaledPrimeBands Chen39SemiprimeInventory Chen39SemiprimeLogMoment
open scoped Topology Classical
noncomputable section

def lo (X : ℕ) := 5*X/6+6
def hi (X : ℕ) := 7*X/8+6

def primePrefix (W c N : ℕ) : Finset ℕ := (Ioc 0 N).filter fun p => p.Prime ∧ p≡c [MOD W]

def primeLog (W c : ℕ) (y : ℝ) := ∑ s∈primePrefix W c ⌊y⌋₊,Real.log s

def row (W c X r : ℕ) : Finset ℕ := primePrefix W c (hi X/r) \ primePrefix W c (lo X/r)

theorem mem_row {W c X r s : ℕ} (hr : 0<r) :
    s∈row W c X r ↔ s.Prime ∧ s≡c [MOD W] ∧ lo X<r*s ∧ r*s≤hi X := by
  unfold row
  rw [Finset.mem_sdiff]
  simp only [primePrefix,mem_filter,mem_Ioc,Nat.le_div_iff_mul_le hr,Nat.mul_comm s r]
  constructor
  · rintro ⟨⟨⟨hs,hhi⟩,hp,hc⟩,hn⟩
    exact ⟨hp,hc,lt_of_not_ge (fun h => hn ⟨⟨hs,h⟩,hp,hc⟩),hhi⟩
  · rintro ⟨hp,hc,hl,hu⟩
    exact ⟨⟨⟨hp.pos,hu⟩,hp,hc⟩,fun h => hl.not_ge h.1.2⟩

private theorem row_sum (W c X r : ℕ) :
    (∑ s∈row W c X r, Real.log s) =
      primeLog W c ((hi X:ℝ)/r)-primeLog W c ((lo X:ℝ)/r) := by
  have h : lo X≤hi X := by unfold lo hi; omega
  have hs : primePrefix W c (lo X/r) ⊆ primePrefix W c (hi X/r) := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans
      (Nat.div_le_div_right h)⟩,hp⟩
  unfold primeLog
  rw [Nat.floor_div_natCast,Nat.floor_div_natCast,Nat.floor_natCast,Nat.floor_natCast]
  exact eq_sub_of_add_eq (sum_sdiff hs)

private theorem prefix_uniform (W : ℕ) [NeZero W] {δ : ℝ} (hδ : 0<δ) :
    ∃ H : ℝ, 1≤H ∧ ∀ y≥H, ∀ c<W, c.Coprime W →
      (1-δ)*y ≤ (W.totient:ℝ)*primeLog W c y ∧
      (W.totient:ℝ)*primeLog W c y ≤ (1+δ)*y := by
  let R := (range W).filter (fun c => c.Coprime W)
  have hW : (W.totient:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos W)).ne'
  have each (c : ℕ) (hc : c∈R) : ∀ᶠ y : ℝ in atTop,
      (1-δ)*y≤(W.totient:ℝ)*primeLog W c y ∧ (W.totient:ℝ)*primeLog W c y≤(1+δ)*y := by
    have h := (tendsto_const_nhds (x:=(W.totient:ℝ))).mul
      (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (mem_filter.mp hc).2)
    rw [mul_inv_cancel₀ hW] at h
    filter_upwards [Metric.tendsto_nhds.mp h δ hδ,eventually_gt_atTop (0:ℝ)] with y hy hy₀
    change |(W.totient:ℝ)*(primeLog W c y/y)-1|<δ at hy
    rw [←mul_div_assoc,abs_lt] at hy
    exact ⟨(le_div_iff₀ hy₀).mp (by linarith only [hy.1]),
      (div_le_iff₀ hy₀).mp (by linarith only [hy.2])⟩
  obtain ⟨H,h⟩ := eventually_atTop.mp ((eventually_all_finset R).2 each)
  exact ⟨max 1 H,le_max_left ..,fun y hy c hc hcp =>
    h y ((le_max_right ..).trans hy) c (mem_filter.mpr ⟨mem_range.mpr hc,hcp⟩)⟩

/-- The residue of the larger prime may depend on the smaller prime.
The same tail cutoff works for every reduced residue of a fixed W. -/
theorem uniform_row (W : ℕ) [NeZero W] {σ ε : ℝ} (hσ : 0<σ) (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (r c : ℕ), 0<r → (X:ℝ)^σ≤(X:ℝ)/r → c<W → c.Coprime W →
      (1/24-ε)*(X:ℝ)/r ≤ (W.totient:ℝ)*∑ s∈row W c X r,Real.log s ∧
      (W.totient:ℝ)*(∑ s∈row W c X r,Real.log s) ≤ (1/24+ε)*(X:ℝ)/r := by
  let δ := ε/4
  obtain ⟨H,hH,hh⟩ := prefix_uniform W (show 0<δ by dsimp [δ]; positivity)
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hg := (tendsto_rpow_atTop hσ).comp ht
  filter_upwards [eventually_ge_atTop (120:ℕ),ht.eventually_ge_atTop (2/ε),
    hg.eventually_ge_atTop (2*H)] with X hX hsmall hbig r c hr hyr hc hcp
  have hr₀ : (0:ℝ)<r := Nat.cast_pos.mpr hr
  have hXL : (X:ℝ)≤2*(lo X:ℝ) := by exact_mod_cast (show X≤2*lo X by unfold lo; omega)
  have hLU : lo X≤hi X := by unfold lo hi; omega
  have hUX : (hi X:ℝ)≤X := by exact_mod_cast (show hi X≤X by unfold hi; omega)
  have hLX : (lo X:ℝ)≤X := (Nat.cast_le.mpr hLU).trans hUX
  have hdiff₁ : (X:ℝ)-24≤24*(hi X:ℝ)-24*(lo X:ℝ) := by
    have h : X+24*lo X ≤ 24*hi X+24 := by unfold lo hi; omega
    have h' : (X:ℝ)+24*(lo X:ℝ)≤24*(hi X:ℝ)+24 := by exact_mod_cast h
    linarith
  have hdiff₂ : 24*(hi X:ℝ)-24*(lo X:ℝ)≤(X:ℝ)+24 := by
    have h : 24*hi X ≤ X+24*lo X+24 := by unfold lo hi; omega
    have h' : 24*(hi X:ℝ)≤(X:ℝ)+24*(lo X:ℝ)+24 := by exact_mod_cast h
    linarith
  have hsz : 2≤(X:ℝ)*ε := (div_le_iff₀ hε).mp hsmall
  have hbase : 2*H≤(X:ℝ)/r := hbig.trans hyr
  have hHr : H≤(lo X:ℝ)/r := (le_div_iff₀ hr₀).mpr
    (by nlinarith only [(le_div_iff₀ hr₀).mp hbase,hXL])
  have get {N : ℕ} (hN : lo X≤N) :
      (1-δ)*(N:ℝ) ≤ ((W.totient:ℝ)*primeLog W c ((N:ℝ)/r))*r ∧
      ((W.totient:ℝ)*primeLog W c ((N:ℝ)/r))*r ≤ (1+δ)*(N:ℝ) := by
    have p := hh ((N:ℝ)/r) (hHr.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hN) hr₀.le)) c hc hcp
    rw [←mul_div_assoc,←mul_div_assoc] at p
    exact ⟨(div_le_iff₀ hr₀).mp p.1,(le_div_iff₀ hr₀).mp p.2⟩
  obtain ⟨hl,hl'⟩ := get (le_refl (lo X))
  obtain ⟨hu,hu'⟩ := get hLU
  rw [row_sum]
  dsimp only [δ] at hl hl' hu hu'
  constructor
  · apply (div_le_iff₀ hr₀).mpr
    nlinarith only [hu,hl',hdiff₁,hsz,mul_le_mul_of_nonneg_left hUX hε.le,
      mul_le_mul_of_nonneg_left hLX hε.le]
  · apply (le_div_iff₀ hr₀).mpr
    nlinarith only [hu',hl,hdiff₂,hsz,mul_le_mul_of_nonneg_left hUX hε.le,
      mul_le_mul_of_nonneg_left hLX hε.le]

def weightedAP (W : ℕ) (res : ℕ→ℕ) (X : ℕ) (a b : ℝ) : ℝ :=
  ∑ r∈smaller X a b,Real.log r*∑ s∈row W (res r) X r,Real.log s

theorem weighted_limit (W : ℕ) [NeZero W] (res : ℕ→ℕ) (hres : ∀ r, res r<W ∧ (res r).Coprime W)
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1) :
    Tendsto (fun X : ℕ => ((W.totient:ℝ)*weightedAP W res X a b)/((X:ℝ)*Real.log X)) atTop
      (𝓝 ((b-a)/24)) := by
  apply mass_limit_of_sandwich ha hab
  intro ε hε
  filter_upwards [uniform_row W (sub_pos.mpr hb) hε,eventually_ge_atTop (1:ℕ)] with X h hX
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  have each (r : ℕ) (hr : r∈smaller X a b) :
      (1/24-ε)*(X:ℝ)/r ≤ (W.totient:ℝ)*∑ s∈row W (res r) X r,Real.log s ∧
      (W.totient:ℝ)*(∑ s∈row W (res r) X r,Real.log s) ≤ (1/24+ε)*(X:ℝ)/r := by
    obtain ⟨hp,_,hu⟩ := (mem_between (Real.rpow_nonneg hx.le a) (Real.rpow_nonneg hx.le b)).mp hr
    apply h r (res r) hp.pos _ (hres r).1 (hres r).2
    apply (le_div_iff₀ (Nat.cast_pos.mpr hp.pos)).mpr
    calc _ ≤ (X:ℝ)^(1-b)*(X:ℝ)^b := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [←Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  unfold weightedAP firstMass
  rw [mul_sum,mul_sum,mul_sum]
  constructor <;> apply sum_le_sum <;> intro r hr
  · have hh := mul_le_mul_of_nonneg_left (each r hr).1 (Real.log_natCast_nonneg r)
    convert hh using 1 <;> ring
  · have hh := mul_le_mul_of_nonneg_left (each r hr).2 (Real.log_natCast_nonneg r)
    convert hh using 1 <;> ring

#print axioms uniform_row
#print axioms weighted_limit

end
end Chen39PhysicalPrimeAP
