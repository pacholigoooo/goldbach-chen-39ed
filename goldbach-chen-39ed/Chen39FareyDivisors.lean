import Chen39FareyGrid
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Chen39FareyDivisors

open Finset Chen39FareyGrid ArithmeticFunction
open scoped Classical
noncomputable section

theorem grid_iff {d : ℕ} (hd : 0<d) (r : ℚ) :
    r∈grid d ↔ 0≤r ∧ r<1 ∧ r.den∣d := by
  refine ⟨grid_spec,?_⟩
  rintro ⟨hr₀,hr₁,hdiv⟩
  let j := r.num.toNat
  have hn : ((j:ℕ):ℤ)=r.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr₀)
  have hj : (j:ℚ)/(r.den:ℚ)=r := by
    conv_rhs => rw [←r.num_div_den]
    rw [←hn,Int.cast_natCast]
  have hlt : j<r.den := by
    have h := (div_lt_one (Nat.cast_pos.mpr r.den_pos : (0:ℚ)<r.den)).mp (hj ▸ hr₁)
    exact_mod_cast h
  let e := d/r.den
  have hm : r.den*e=d := Nat.mul_div_cancel' hdiv
  have he : 0<e := Nat.div_pos (Nat.le_of_dvd hd hdiv) r.den_pos
  refine mem_image.mpr ⟨j*e,mem_range.mpr (hm ▸ Nat.mul_lt_mul_of_pos_right hlt he),?_⟩
  rw [←hm,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr he.ne')]
  exact hj

theorem moduli_exact {r : ℚ} (h0 : 0≤r) (h1 : r<1) (D : ℕ) :
    moduli D r = (Icc 1 D).filter (fun d => r.den∣d) := by
  apply filter_congr
  intro d hd
  simp [grid_iff (mem_Icc.mp hd).1,h0,h1]

def primitive (d : ℕ) := (grid d).filter (fun r => r.den=d)

def full (f : ℚ→ℂ) (d : ℕ) := ∑ r ∈ grid d,f r

def exactDen (f : ℚ→ℂ) (k : ℕ) := ∑ r ∈ primitive k,f r

theorem full_eq_divisors (f : ℚ→ℂ) {d : ℕ} (hd : d≠0) :
    ∑ k ∈ d.divisors, exactDen f k = full f d := by
  have maps : ∀ r∈grid d, r.den∈d.divisors := fun _ hr =>
    Nat.mem_divisors.mpr ⟨(grid_spec hr).2.2,hd⟩
  unfold full
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hkd,_⟩ := Nat.mem_divisors.mp hk
  have hk₀ := Nat.pos_of_mem_divisors hk
  unfold exactDen primitive
  congr 1
  ext r
  simp only [mem_filter,grid_iff hk₀,grid_iff (Nat.pos_of_ne_zero hd)]
  constructor
  · rintro ⟨⟨h0,h1,h⟩,hr⟩
    exact ⟨⟨h0,h1,h.trans hkd⟩,hr⟩
  · rintro ⟨⟨h0,h1,_⟩,hr⟩
    exact ⟨⟨h0,h1,hr ▸ dvd_refl k⟩,hr⟩

theorem primitive_inversion (f : ℚ→ℂ) {k : ℕ} (hk : k≠0) :
    exactDen f k = ∑ h ∈ k.divisors,(moebius (k/h):ℂ)*full f h := by
  have H := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f:=exactDen f) (g:=full f)).mp (fun _ h => full_eq_divisors f h.ne') k (Nat.pos_of_ne_zero hk)
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (moebius a:ℂ)*full f b)] at H
  exact H.symm

/-- The small-frequency sum is an exact finite combination of the
single-grid sums. This keeps the signs of the Möbius coefficients. -/
theorem truncate_inversion {D Y : ℕ} (f : ℚ→ℂ) :
    (∑ r ∈ (allFrequencies D).filter (fun r => r.den≤Y), f r) =
      ∑ k ∈ Icc 1 (min D Y), ∑ h ∈ k.divisors,(moebius (k/h):ℂ)*full f h := by
  let F := (allFrequencies D).filter (fun r => r.den≤Y)
  have hmap : ∀ r∈F, r.den∈Icc 1 (min D Y) := fun r hr =>
    mem_Icc.mpr ⟨r.den_pos,le_min (frequency_spec (mem_filter.mp hr).1).2.2 (mem_filter.mp hr).2⟩
  rw [← sum_fiberwise_of_maps_to hmap f]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hk₁,hkM⟩ := mem_Icc.mp hk
  rw [← primitive_inversion f (by omega : k≠0)]
  have he : F.filter (fun r => r.den=k) = primitive k := by
    ext r
    simp only [F,primitive,mem_filter]
    constructor
    · rintro ⟨⟨hr,_⟩,he⟩
      obtain ⟨h0,h1,_⟩ := frequency_spec hr
      exact ⟨(grid_iff hk₁ r).mpr ⟨h0,h1,he ▸ dvd_refl k⟩,he⟩
    · rintro ⟨hr,he⟩
      exact ⟨⟨mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk₁,(le_min_iff.mp hkM).1⟩,hr⟩,
        he ▸ (le_min_iff.mp hkM).2⟩,he⟩
  rw [he]
  rfl

theorem truncate_grid {d Y : ℕ} (hd : 0<d) (f : ℚ→ℂ) :
    (∑ r ∈ (grid d).filter (fun r => r.den≤Y), f r) =
      ∑ k ∈ d.divisors.filter (fun k => k≤Y),
        ∑ h ∈ k.divisors,(moebius (k/h):ℂ)*full f h := by
  let F := (grid d).filter (fun r => r.den≤Y)
  let T := d.divisors.filter (fun k => k≤Y)
  have maps : ∀ r∈F, r.den∈T := fun r hr => mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨(grid_spec (mem_filter.mp hr).1).2.2,hd.ne'⟩,(mem_filter.mp hr).2⟩
  rw [← sum_fiberwise_of_maps_to maps f]
  apply sum_congr rfl
  intro k hk
  obtain ⟨hkd',hkY⟩ := mem_filter.mp hk
  have hkd := (Nat.mem_divisors.mp hkd').1
  have hk₀ := Nat.pos_of_mem_divisors hkd'
  rw [← primitive_inversion f hk₀.ne']
  have H : F.filter (fun r => r.den=k) = primitive k := by
    ext r
    simp only [F,primitive,mem_filter,grid_iff hd,grid_iff hk₀]
    constructor
    · rintro ⟨⟨⟨h0,h1,_⟩,_⟩,h⟩
      exact ⟨⟨h0,h1,h ▸ dvd_refl k⟩,h⟩
    · rintro ⟨⟨h0,h1,_⟩,h⟩
      exact ⟨⟨⟨h0,h1,h ▸ hkd⟩,h ▸ hkY⟩,h⟩
  rw [H]
  rfl

#print axioms primitive_inversion
#print axioms truncate_inversion

end
end Chen39FareyDivisors
