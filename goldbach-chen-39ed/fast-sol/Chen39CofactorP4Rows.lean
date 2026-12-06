import Chen39CofactorJointBV
import Chen39CofactorP4Hybrid

namespace Chen39CofactorP4Rows

open Finset FareyBrun ErdosStraus.BrunHooley GoldbachRoughFifth
open Chen39CofactorBrunWeights Chen39CofactorBVRows Chen39CofactorBVWeight
open Chen39CofactorJointBV Chen39CofactorP4Hybrid Chen39LinearSieveAudit
open scoped Classical
noncomputable section

def largeRoots (p : ℕ) : Finset (ZMod p) :=
  if h : p.Prime ∧ 7 < p then
    let _ : Fact p.Prime := ⟨h.1⟩
    {(2 : ZMod p) / (5 : ZMod p)}
  else ∅

def splitRoots (low : (p : ℕ) → Finset (ZMod p)) (y p : ℕ) : Finset (ZMod p) :=
  if p ≤ y then low p else largeRoots p

theorem five_ne_zero {p : ℕ} (hp : 7 < p) : (5 : ZMod p) ≠ 0 :=
  fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < p)
    ((ZMod.natCast_eq_zero_iff 5 p).mp h)

theorem large_roots_card (p : ℕ) : (largeRoots p).card ≤ 1 := by
  unfold largeRoots
  split_ifs <;> simp

theorem large_roots_nonzero {p : ℕ} {v : ZMod p} (hv : v ∈ largeRoots p) : v ≠ 0 := by
  unfold largeRoots at hv
  split_ifs at hv with hp
  · let _ : Fact p.Prime := ⟨hp.1⟩
    have h₂ : (2 : ZMod p) ≠ 0 := fun h =>
      Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
        ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    rw [mem_singleton.mp hv]
    exact div_ne_zero h₂ (five_ne_zero hp.2)
  · simp at hv

theorem large_roots_iff {p u : ℕ} (hp : p.Prime) (h7 : 7 < p) (hu : 1 ≤ u) :
    (u : ZMod p) ∈ largeRoots p ↔ p ∣ 5 * u - 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [largeRoots, dite_eq_left ⟨hp, h7⟩, mem_singleton,
    ← ZMod.natCast_eq_zero_iff (5 * u - 2) p, Nat.cast_sub (by omega : 2 ≤ 5 * u), Nat.cast_mul]
  simp only [Nat.cast_ofNat, sub_eq_zero]
  rw [eq_div_iff (five_ne_zero h7), mul_comm (5 : ZMod p) (u : ZMod p)]

theorem large_roots_mass {p : ℕ} (hp : p.Prime) (h7 : 7 < p) :
    primeLocalMass largeRoots p = progressionDensity p := by
  rw [primeLocalMass, largeRoots, dite_eq_left ⟨hp, h7⟩, card_singleton, Nat.cast_one, progressionDensity_prime hp]

set_option maxHeartbeats 3000000 in
/-- Instantiate the disjoint-modulus sum with the actual remainders of
the high sieve on `5*u-2`, after inserting the low Brun upper product. -/
theorem cofactor_band_remainder_le_joint {m W a L U y base : ℕ} (ha : a < W) (haC : a.Coprime W)
    (hLU : L ≤ U) (hL : 1 ≤ L) (hy : 7 ≤ y)
    (P : Fin m → Finset ℕ) (k : Fin m → ℕ) (S G : Finset ℕ)
    (low : (p : ℕ) → Finset (ZMod p))
    (hLow : ∀ p, (low p).card ≤ 5 ∧ ∀ v ∈ low p, v ≠ 0)
    (hP : ∀ j p, p ∈ P j → p.Prime ∧ W.Coprime p ∧ p ≤ y)
    (hLarge : ∀ p ∈ bandPrimes y (base ^ 5), W.Coprime p)
    (hSep : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hSupp : ∀ f ∈ choices P k, selectedProduct f ∈ S)
    (hS₀ : ∀ d ∈ S, 0 < d)
    (hSP : ∀ d ∈ S, ∀ p ∈ d.primeFactors, p ≤ y)
    (hG : ∀ d ∈ S, ∀ e ∈ (bandProduct y (base ^ 5)).divisors,
      e < base ^ 11 → d * e ∈ G) :
    let A := wheelRow W a L U
    let upper := fun u : ℕ => FareyBrun.box P (fun p => if (u : ZMod p) ∈ low p then 1 else 0) k
    let model := ((U : ℝ) - L) / W.totient * FareyBrun.box P (primeLocalMass low) k
    bandRemainder y base A (fun u => bvPrimeWeight u * upper u) model ≤
      ∑ d ∈ G, (5 : ℝ) ^ d.primeFactors.card * classError L U (W * d) := by
  intro A upper model
  let T := (bandProduct y (base ^ 5)).divisors.filter (fun d => d < base ^ 11)
  let R := splitRoots low y
  let g := primeLocalMass R
  let H := ((U : ℝ) - L) / W.totient
  have hR (p : ℕ) : (R p).card ≤ 5 ∧ ∀ v ∈ R p, v ≠ 0 := by
    by_cases hp : p ≤ y
    · simpa only [R, splitRoots, ite_eq_left hp] using hLow p
    · rw [show R p = largeRoots p from ite_eq_right hp]
      exact ⟨(large_roots_card p).trans (by decide), fun v hv => large_roots_nonzero hv⟩
  have hSq (e : ℕ) (he : e ∈ T) : Squarefree e :=
    (bandProduct_squarefree y (base ^ 5)).squarefree_of_dvd
      (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
  have hBand (e : ℕ) (he : e ∈ T) (p : ℕ) (hp : p ∈ e.primeFactors) : p ∈ bandPrimes y (base ^ 5) := by
    rw [← bandProduct_primeFactors]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
      (bandProduct_squarefree y (base ^ 5)).ne_zero hp
  have hT (e : ℕ) (he : e ∈ T) : Squarefree e ∧ ∀ p ∈ e.primeFactors, W.Coprime p :=
    ⟨hSq e he, fun p hp => hLarge p (hBand e he p hp)⟩
  have hST (d : ℕ) (hd : d ∈ S) (e : ℕ) (he : e ∈ T) : d.Coprime e := by
    by_contra hBad
    obtain ⟨p, hp, hpd, hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hBad
    have hpD := Nat.mem_primeFactors.mpr ⟨hp, hpd, (hS₀ d hd).ne'⟩
    have hpE := Nat.mem_primeFactors.mpr ⟨hp, hpe, (hSq e he).ne_zero⟩
    exact ((le_max_right 2 y).trans_lt (mem_bandPrimes.mp (hBand e he p hpE)).2.1).not_ge (hSP d hd p hpD)
  have hA (u : ℕ) (hu : u ∈ A) : 1 ≤ u := hL.trans ((mem_Ioc.mp (mem_filter.mp hu).1).1.le)
  have hHit (e : ℕ) (he : e ∈ T) (u : ℕ) (hu : u ∈ A) :
      (∀ p ∈ e.primeFactors, (u : ZMod p) ∈ R p) ↔ e ∣ 5 * u - 2 := by
    have hThis (p : ℕ) (hp : p ∈ e.primeFactors) : (u : ZMod p) ∈ R p ↔ p ∣ 5 * u - 2 := by
      obtain ⟨hpP, hl, _⟩ := mem_bandPrimes.mp (hBand e he p hp)
      have hpy := (le_max_right 2 y).trans_lt hl
      simpa only [R, splitRoots, ite_eq_right hpy.not_ge] using large_roots_iff hpP (hy.trans_lt hpy) (hA u hu)
    have hNe : 5 * u - 2 ≠ 0 := by have := hA u hu; omega
    have hDiv := Nat.prod_primeFactors_dvd_iff (n := e) hNe
    rw [Nat.prod_primeFactors_of_squarefree (hSq e he)] at hDiv
    rw [hDiv]
    constructor
    · intro h p hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, (hThis p hp).mp (h p hp), hNe⟩
    · intro h p hp
      exact (hThis p hp).mpr (Nat.dvd_of_mem_primeFactors (h hp))
  have hDensity (e : ℕ) (he : e ∈ T) : (∏ p ∈ e.primeFactors, g p) = ((e.totient : ℝ))⁻¹ := by
    calc
      _ = ∏ p ∈ e.primeFactors, progressionDensity p := by
        apply prod_congr rfl
        intro p hp
        obtain ⟨hpP, hpy, _⟩ := mem_bandPrimes.mp (hBand e he p hp)
        have hl := (le_max_right 2 y).trans_lt hpy
        change ((R p).card : ℝ) / ((p : ℝ) - 1) = progressionDensity p
        have hpRoot : R p = largeRoots p := ite_eq_right hl.not_ge
        rw [hpRoot]
        exact large_roots_mass hpP (hy.trans_lt hl)
      _ = _ := progressionDensity_mult.prod_primeFactors (hSq e he)
  have hBox {w₁ w₂ : ℕ → ℝ} (h : ∀ j p, p ∈ P j → w₁ p = w₂ p) :
      FareyBrun.box P w₁ k = FareyBrun.box P w₂ k := by
    rw [FareyBrun.box, FareyBrun.box, prod_truncation_eq_sum_choices, prod_truncation_eq_sum_choices]
    apply sum_congr rfl
    intro f hf
    congr 1
    apply prod_congr rfl
    intro j _
    exact prod_congr rfl (fun p hp => h j p ((mem_choices.mp hf j).1 hp))
  have hRootLow (j : Fin m) (p : ℕ) (hp : p ∈ P j) : R p = low p :=
    ite_eq_left (hP j p hp).2.2
  have hBoxG : FareyBrun.box P g k = FareyBrun.box P (primeLocalMass low) k := by
    apply hBox
    intro j p hp
    change ((R p).card : ℝ) / ((p : ℝ) - 1) = ((low p).card : ℝ) / ((p : ℝ) - 1)
    rw [hRootLow j p hp]
  let rightIndicator := fun (p u : ℕ) =>
    @ite ℝ ((u : ZMod p) ∈ R p) (Classical.propDecidable ((u : ZMod p) ∈ R p)) 1 0
  have hBoxU (u : ℕ) : FareyBrun.box P (fun p => rightIndicator p u) k = upper u := by
    apply hBox
    intro j p hp
    have hIff : (u : ZMod p) ∈ R p ↔ (u : ZMod p) ∈ low p := by rw [hRootLow j p hp]
    by_cases hMem : (u : ZMod p) ∈ low p
    · simp only [rightIndicator, ite_eq_left (hIff.mpr hMem), ite_eq_left hMem]
    · have hNot : (u : ZMod p) ∉ R p := fun h => hMem (hIff.mp h)
      simp only [rightIndicator, ite_eq_right hNot, ite_eq_right hMem]
  have hMass (e : ℕ) (he : e ∈ T) :
      (∑ u ∈ A.filter (fun u => ∀ p ∈ e.primeFactors, (u : ZMod p) ∈ R p),
        bvPrimeWeight u * FareyBrun.box P (fun p => rightIndicator p u) k) =
      ∑ u ∈ A, if e ∣ 5 * u - 2 then bvPrimeWeight u * upper u else 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro u hu
    by_cases hDiv : e ∣ 5 * u - 2
    · rw [ite_eq_left ((hHit e he u hu).mpr hDiv), ite_eq_left hDiv, hBoxU u]
    · have hNot : ¬ ∀ p ∈ e.primeFactors, (u : ZMod p) ∈ R p :=
        fun h => hDiv ((hHit e he u hu).mp h)
      rw [ite_eq_right hNot, ite_eq_right hDiv]
  have hModel (e : ℕ) (he : e ∈ T) :
      H * FareyBrun.box P g k * (∏ p ∈ e.primeFactors, g p) = model / (e.totient : ℝ) := by
    rw [hBoxG, hDensity e he, div_eq_mul_inv]
  have hExact :
      (∑ e ∈ T, |(∑ u ∈ A.filter (fun u => ∀ p ∈ e.primeFactors, (u : ZMod p) ∈ R p),
        bvPrimeWeight u * FareyBrun.box P (fun p => rightIndicator p u) k) -
        H * FareyBrun.box P g k * ∏ p ∈ e.primeFactors, g p|) =
      bandRemainder y base A (fun u => bvPrimeWeight u * upper u) model := by
    unfold bandRemainder
    apply sum_congr rfl
    intro e he
    rw [hMass e he, hModel e he]
  have hJoint := @joint_box_remainders m W a L U ha haC hLU P k S T G R hR
    (fun j p hp => ⟨(hP j p hp).1, (hP j p hp).2.1⟩)
    hSep hSupp hST hS₀ hT (fun d hd e he => hG d hd e (mem_filter.mp he).1 (mem_filter.mp he).2)
  exact hExact.ge.trans hJoint

#print axioms cofactor_band_remainder_le_joint

end
end Chen39CofactorP4Rows
