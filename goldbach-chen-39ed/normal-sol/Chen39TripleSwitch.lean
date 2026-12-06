import Chen39CofactorRightWeight
import Chen39FixedCofactor

/-! Exact three-prime switching on the physical fixed-five row. -/

namespace Chen39TripleSwitch

open Finset
open Chen39CofactorPrimeSieve (rightOf cofactorWindow cofactor_physical)
open Chen39CofactorRightWeight (rightProduct primeCofactorP3)
open ChenSquareSample.BrunCut (Clean)
open scoped Classical

structure FactorTriple where
  r : ℕ
  s : ℕ
  v : ℕ
  deriving DecidableEq

def product (x : FactorTriple) : ℕ := x.r * x.s * x.v

def factors (x : FactorTriple) : List ℕ := [x.r, x.s, x.v]

def PrimeTriple (x : FactorTriple) : Prop := x.r.Prime ∧ x.s.Prime ∧ x.v.Prime

def OrderedThree (x : FactorTriple) : Prop :=
  PrimeTriple x ∧ x.r ≤ x.s ∧ x.s ≤ x.v

theorem factors_perm {x : FactorTriple} (h : PrimeTriple x) :
    List.Perm (factors x) (product x).primeFactorsList := by
  obtain ⟨hr, hs, hv⟩ := h
  apply Nat.primeFactorsList_unique
  · simp [factors, product, Nat.mul_assoc]
  · intro p hp
    simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hr
    · exact hs
    · exact hv

private theorem factors_eq_list {x : FactorTriple} (h : OrderedThree x) :
    factors x = (product x).primeFactorsList := by
  have hSort : (factors x).SortedLE := by
    rw [List.sortedLE_iff_pairwise]
    simp [factors, h.2.1, h.2.2, h.2.1.trans h.2.2]
  exact List.Perm.eq_of_sortedLE hSort (Nat.primeFactorsList_sorted _) (factors_perm h.1)

theorem ordered_product_unique {x y : FactorTriple} (hx : OrderedThree x) (hy : OrderedThree y)
    (he : product x = product y) : x = y := by
  have h := (factors_eq_list hx).trans ((congrArg Nat.primeFactorsList he).trans (factors_eq_list hy).symm)
  cases x
  cases y
  simp [factors] at h
  simpa [FactorTriple.mk.injEq] using h

/-- This factorization uses the list length and hence counts repeated primes. -/
theorem length_three_iff_unique_ordered {t : ℕ} :
    t.primeFactorsList.length = 3 ↔ ∃! x : FactorTriple, OrderedThree x ∧ product x = t := by
  constructor
  · intro ht
    obtain ⟨r, s, v, hEq⟩ := List.length_eq_three.mp ht
    have ht₀ : t ≠ 0 := by rintro rfl; simp at ht
    have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (n := t) (by simp [hEq])
    have hs : s.Prime := Nat.prime_of_mem_primeFactorsList (n := t) (by simp [hEq])
    have hv : v.Prime := Nat.prime_of_mem_primeFactorsList (n := t) (by simp [hEq])
    have hSort := (Nat.primeFactorsList_sorted t).pairwise
    rw [hEq] at hSort
    have hPair : (r ≤ s ∧ r ≤ v) ∧ s ≤ v := by simpa using hSort
    let x : FactorTriple := ⟨r, s, v⟩
    have hO : OrderedThree x := ⟨⟨hr, hs, hv⟩, hPair.1.1, hPair.2⟩
    have hx : product x = t := by
      simpa [x, product, hEq, Nat.mul_assoc] using Nat.prod_primeFactorsList ht₀
    exact ⟨x, ⟨hO, hx⟩, fun y hy => ordered_product_unique hy.1 hO (hy.2.trans hx.symm)⟩
  · rintro ⟨x, ⟨hO, hx⟩, _⟩
    have he := factors_eq_list hO
    rw [hx] at he
    rw [← he]
    rfl

theorem squarefree_order_strict {x : FactorTriple} (hx : OrderedThree x)
    (hSf : Squarefree (product x)) : x.r < x.s ∧ x.s < x.v := by
  have hn := hSf.nodup_primeFactorsList
  rw [← factors_eq_list hx] at hn
  have hne : (x.r ≠ x.s ∧ x.r ≠ x.v) ∧ x.s ≠ x.v := by simpa [factors] using hn
  exact ⟨lt_of_le_of_ne hx.2.1 hne.1.1, lt_of_le_of_ne hx.2.2 hne.2⟩

def firstSwitch (x : FactorTriple) : ℕ := (product x + 2) / 5

def lowerShift (X : ℕ) : ℕ := 5 * (X / 6) - 2

def upperShift (X : ℕ) : ℕ := 5 * (7 * X / 40) - 2

theorem switch_modEq {t u A M : ℕ} (ht : t + 2 = 5 * u) (hA : 2 ≤ 5 * A) :
    u ≡ A [MOD M] ↔ t ≡ 5 * A - 2 [MOD 5 * M] := by
  have he : 5 * u - 2 = t := by omega
  constructor
  · intro h
    have hm := Nat.ModEq.mul_left' 5 h
    exact he ▸ (Nat.ModEq.sub_right (by omega : 2 ≤ 5 * u) hA hm)
  · intro h
    apply Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0)
    have hm := h.add_right 2
    rwa [ht, Nat.sub_add_cancel hA] at hm

theorem window_after_switch {X t : ℕ} (hX : 480 ≤ X) (ht : t % 150 = 53) :
    (t + 2) / 5 ∈ cofactorWindow X ↔ lowerShift X < t ∧ t ≤ upperShift X := by
  have hd : 5 ∣ t + 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have he := Nat.mul_div_cancel' hd
  rw [cofactorWindow, mem_Ioc, lowerShift, upperShift]
  omega

theorem largest_factor_window {X : ℕ} (x : FactorTriple) (hx : PrimeTriple x) :
    (lowerShift X < product x ∧ product x ≤ upperShift X ∧ x.s ≤ x.v) ↔
      max x.s (lowerShift X / (x.r * x.s) + 1) ≤ x.v ∧
        x.v ≤ upperShift X / (x.r * x.s) := by
  have hd : 0 < x.r * x.s := Nat.mul_pos hx.1.pos hx.2.1.pos
  have hLo : lowerShift X / (x.r * x.s) < x.v ↔ lowerShift X < product x := by
    rw [Nat.div_lt_iff_lt_mul hd, product, mul_comm x.v]
  rw [max_le_iff, Nat.le_div_iff_mul_le hd, mul_comm x.v]
  change (lowerShift X < product x ∧ product x ≤ upperShift X ∧ x.s ≤ x.v) ↔
    (x.s ≤ x.v ∧ lowerShift X / (x.r * x.s) + 1 ≤ x.v) ∧ product x ≤ upperShift X
  omega

theorem ordered_factor_bounds {X : ℕ} {x : FactorTriple} (hx : OrderedThree x)
    (hHi : product x ≤ upperShift X) :
    x.r ^ 3 ≤ upperShift X ∧ x.r * (x.s ^ 2) ≤ upperShift X ∧
      product x ≤ x.v ^ 3 := by
  have hrs := hx.2.1
  have hsv := hx.2.2
  have hrsv := hrs.trans hsv
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_succ, pow_two]
    exact (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hrs) hrsv).trans hHi
  · rw [pow_two, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left (x.r * x.s) hsv).trans hHi
  · rw [product, pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul hrsv hsv) le_rfl

theorem switched_product_unit {x : FactorTriple} (ht : product x % 150 = 53) :
    (x.r * x.s).Coprime 150 ∧ x.v.Coprime 150 := by
  have hc : (product x).Coprime 150 := by
    rw [Nat.Coprime, Nat.gcd_comm (product x) 150, Nat.gcd_rec, ht]
    decide
  exact Nat.coprime_mul_iff_left.mp hc

theorem same_switched_modulus {r s v v' : ℕ}
    (h : (r * s * v) % 150 = 53) (h' : (r * s * v') % 150 = 53) :
    v ≡ v' [MOD 150] :=
  Nat.ModEq.cancel_left_of_coprime
    (switched_product_unit (x := ⟨r, s, v⟩) h).1.symm (h.trans h'.symm)

def sixRoots (n l : ℕ) : Finset (ZMod l) := {0, -2, 4, 6, (n : ZMod l) + 6, (n : ZMod l) + 8}

def forwardUnitRoots (n l : ℕ) : Finset (ZMod l) := (sixRoots n l).erase (-2)

def switchedUnitRoots (n l : ℕ) : Finset (ZMod l) := (sixRoots n l).erase 0

theorem shared_small_root_count (n l : ℕ) :
    (forwardUnitRoots n l).card + 1 = (sixRoots n l).card ∧
      (switchedUnitRoots n l).card + 1 = (sixRoots n l).card := by
  constructor
  · exact card_erase_add_one (by simp [sixRoots])
  · exact card_erase_add_one (by simp [sixRoots])

theorem small_root_switch_equivalence {l n : ℕ} (hL : l.Prime) (h₇ : 7 ≤ l) (u : ZMod l) :
    (u ≠ 0 ∧
      5 * u - 2 ≠ 0 ∧ 5 * u - 8 ≠ 0 ∧ 5 * u - 6 ≠ 0 ∧
      (n : ZMod l) + 8 - 5 * u ≠ 0 ∧ (n : ZMod l) + 10 - 5 * u ≠ 0) ↔
      5 * u - 2 ∉ sixRoots n l := by
  let : Fact l.Prime := ⟨hL⟩
  have h5 : (5 : ZMod l) ≠ 0 := by
    intro hz
    have hd := Nat.le_of_dvd (by decide : 0 < 5) ((ZMod.natCast_eq_zero_iff 5 l).mp hz)
    omega
  have hU : 5 * u - 2 ≠ -2 ↔ u ≠ 0 := by
    have hE : 5 * u - 2 = (-2 : ZMod l) ↔ 5 * u = 0 := by
      constructor <;> intro hh <;> linear_combination hh
    have hzero : 5 * u = 0 ↔ u = 0 := by
      exact ⟨fun hz => (mul_eq_zero.mp hz).resolve_left h5, fun hu => by rw [hu, mul_zero]⟩
    exact not_congr (hE.trans hzero)
  have hQ : 5 * u - 2 ≠ 6 ↔ 5 * u - 8 ≠ 0 := by
    apply not_congr
    constructor <;> intro hh <;> linear_combination hh
  have hQ₂ : 5 * u - 2 ≠ 4 ↔ 5 * u - 6 ≠ 0 := by
    apply not_congr
    constructor <;> intro hh <;> linear_combination hh
  have hP : 5 * u - 2 ≠ (n : ZMod l) + 6 ↔ (n : ZMod l) + 8 - 5 * u ≠ 0 := by
    apply not_congr
    constructor <;> intro hh <;> linear_combination -hh
  have hP₂ : 5 * u - 2 ≠ (n : ZMod l) + 8 ↔ (n : ZMod l) + 10 - 5 * u ≠ 0 := by
    apply not_congr
    constructor <;> intro hh <;> linear_combination -hh
  simp only [sixRoots, mem_insert, mem_singleton, not_or, hU, hQ, hQ₂, hP, hP₂]
  tauto

noncomputable def candidates (X n : ℕ) (κ a : ℝ) (keep : ℕ → Prop) : Finset ℕ :=
  (primeCofactorP3 X κ a).filter fun u =>
    Clean ⌊(X : ℝ) ^ κ⌋₊ (n - rightOf u) ∧
      Clean ⌊(X : ℝ) ^ κ⌋₊ (n - rightOf u + 2) ∧ keep u

noncomputable def threePart (X n : ℕ) (κ a : ℝ) (keep : ℕ → Prop) : Finset ℕ :=
  (candidates X n κ a keep).filter fun u => (rightOf u + 6).primeFactorsList.length = 3

private def boundedTriples (X : ℕ) : Finset FactorTriple :=
  ((range (X + 1)) ×ˢ ((range (X + 1)) ×ˢ (range (X + 1)))).image
    (fun x => ⟨x.1, x.2.1, x.2.2⟩)

noncomputable def switchedTriples (X n : ℕ) (κ a : ℝ) (keep : ℕ → Prop) : Finset FactorTriple :=
  (boundedTriples X).filter fun x => OrderedThree x ∧ product x % 150 = 53 ∧
    firstSwitch x ∈ candidates X n κ a keep

private theorem member_cofactor_geometry {X n u : ℕ} {κ a : ℝ} {keep : ℕ → Prop}
    (hX : 480 ≤ X) (hu : u ∈ candidates X n κ a keep) :
    u ∈ cofactorWindow X ∧ u % 30 = 11 ∧
      rightOf u + 8 = 5 * u ∧ rightOf u + 6 = 5 * u - 2 ∧ rightOf u + 6 ≤ X := by
  obtain ⟨hU, _, hMod, _⟩ := mem_filter.mp (mem_filter.mp hu).1
  exact ⟨hU, hMod, (Chen39NonuniformCofactor.cofactor_shift_geometry hX hU).2⟩

theorem switched_product_eq {X n : ℕ} {κ a : ℝ} {keep : ℕ → Prop}
    (hX : 480 ≤ X) {x : FactorTriple} (hx : x ∈ switchedTriples X n κ a keep) :
    product x = rightOf (firstSwitch x) + 6 := by
  obtain ⟨_, _, hm, hu⟩ := mem_filter.mp hx
  have hDiv : 5 ∣ product x + 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have he := Nat.mul_div_cancel' hDiv
  change 5 * firstSwitch x = product x + 2 at he
  have ht := (member_cofactor_geometry hX hu).2.2.2.1
  omega

/-- Each true three-factor candidate is reconstructed from one switched triple. -/
theorem switched_set_exact {X n : ℕ} {κ a : ℝ} (hX : 480 ≤ X) (keep : ℕ → Prop) :
    threePart X n κ a keep = (switchedTriples X n κ a keep).image firstSwitch := by
  ext u
  constructor
  · intro hu
    obtain ⟨huC, hThree⟩ := mem_filter.mp hu
    obtain ⟨_, hMod, h8, h6, hUpper⟩ := member_cofactor_geometry hX huC
    obtain ⟨x, ⟨hx, hT⟩, _⟩ := length_three_iff_unique_ordered.mp hThree
    have hEq : firstSwitch x = u := by
      rw [firstSwitch, hT]
      omega
    have htd : product x + 2 = 5 * u := by omega
    have htMod : product x % 150 = 53 :=
      (switch_modEq (M := 30) (A := 11) htd (by decide)).mp hMod
    have hBound : x ∈ boundedTriples X := by
      have hp := factors_eq_list hx
      have hr : x.r ≤ product x := Nat.le_of_mem_primeFactorsList (by rw [← hp]; simp [factors])
      have hs : x.s ≤ product x := Nat.le_of_mem_primeFactorsList (by rw [← hp]; simp [factors])
      have hv : x.v ≤ product x := Nat.le_of_mem_primeFactorsList (by rw [← hp]; simp [factors])
      exact mem_image.mpr ⟨⟨x.r, x.s, x.v⟩,
        mem_product.mpr ⟨mem_range.mpr (by omega),
          mem_product.mpr ⟨mem_range.mpr (by change x.s < X + 1; omega),
            mem_range.mpr (by change x.v < X + 1; omega)⟩⟩, by cases x; rfl⟩
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hBound, hx, htMod, hEq.symm ▸ huC⟩, hEq⟩
  · intro hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    obtain ⟨_, hOrd, _, hU⟩ := mem_filter.mp hx
    have hS := switched_product_eq hX hx
    have hLen : (product x).primeFactorsList.length = 3 := by rw [← factors_eq_list hOrd]; rfl
    rw [hS] at hLen
    exact mem_filter.mpr ⟨hU, hLen⟩

theorem switched_weight_exact {X n : ℕ} {κ a : ℝ} (hX : 480 ≤ X)
    (keep : ℕ → Prop) (f : ℕ → ℝ) :
    (∑ u ∈ threePart X n κ a keep, f u) =
      ∑ x ∈ switchedTriples X n κ a keep, f (firstSwitch x) := by
  rw [switched_set_exact hX keep]
  apply sum_image
  intro x hx y hy he
  apply ordered_product_unique (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
  rw [switched_product_eq hX hx, switched_product_eq hX hy, he]

#print axioms length_three_iff_unique_ordered
#print axioms squarefree_order_strict
#print axioms switch_modEq
#print axioms largest_factor_window
#print axioms shared_small_root_count
#print axioms small_root_switch_equivalence
#print axioms switched_weight_exact

end Chen39TripleSwitch
