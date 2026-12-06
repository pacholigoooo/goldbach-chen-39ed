import Chen39AffineFareyBHigh
import Chen39AffineFareyKernel

/-! Exact low rows for the physical B branch and its small wheel. -/

namespace Chen39AffineFareyB

open Finset ArithmeticFunction Chen39AffineFareyBGeometry Chen39AffineFareyBHigh
open Chen39AffineFareyDetector Chen39AffineFareyRoots Chen39AffineFareyLowRows
open Chen39AffineFareyKernel Chen39FareyDispersion
open scoped BigOperators Classical

noncomputable section

def leftValue (D : ℕ) (w : ℕ→ℝ) (v : ℕ) : ℝ :=
  ∑ d∈Icc 1 D, if d∣poly v then w d else 0

def affineRough (Z v : ℕ) : Prop := ∀ p∈Z.primesLE, ¬p∣poly v

def reduceWeights (w : ℕ→ℝ) (d : ℕ) : ℝ := if d.Coprime 30 then w d else 0

def rows (X c n h : ℕ) : ℕ :=
  ((rightFin X c).filter (fun u : Fin (dim X) => h∣poly (target n-u))).card

private theorem geom_right {X c n : ℕ} (hX : 120≤X) (hn : n∈hardTargets X)
    (u : Fin (dim X)) (hu : u∈rightFin X c) : (u:ℕ)≤target n := by
  have hs : (u:ℕ)∈rightStockCut X c := (mem_filter.mp hu).2
  exact (physical hX hn (mem_filter.mp (mem_filter.mp hs).1).1).1

theorem exact_sieve {X n : ℕ} (hX : 120≤X) (hn : n∈hardTargets X)
    (c D : ℕ) (w : ℕ→ℝ) :
    (sieveSum D (fun d => (w d:ℂ)) (data X c) (target n)).re =
      ∑ u∈rightFin X c,leftValue D w (target n-u) := by
  have hS : sieveSum D (fun d => (w d:ℂ)) (data X c) (target n) =
      ∑ u : Fin (dim X),if u∈rightFin X c then (leftValue D w (target n-u):ℂ) else 0 := by
    unfold sieveSum
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    by_cases hu : u∈rightFin X c
    · simp only [data,ite_eq_left hu,one_mul]
      unfold leftValue
      push_cast
      apply sum_congr rfl
      intro d hd
      rw [←mul_sum,physical_indicator (mem_Icc.mp hd).1 (geom_right hX hn u hu)]
      split <;> simp_all
    · simp [data,hu]
  rw [hS,←sum_filter,Complex.re_sum]
  simp

theorem physical_reduce {X n : ℕ} (hX : 120≤X) (hn : n∈hardTargets X)
    (D : ℕ) (w : ℕ→ℝ) :
    let c := target n%5
    (sieveSum D (fun d => (w d:ℂ)) (data X c) (target n)).re =
      (sieveSum D (fun d => (reduceWeights w d:ℂ)) (data X c) (target n)).re := by
  dsimp only
  rw [exact_sieve hX hn,exact_sieve hX hn]
  apply sum_congr rfl
  intro u hu
  have hC := clean_wheel hX hn (mem_filter.mp hu).2
  unfold leftValue
  apply sum_congr rfl
  intro d _
  by_cases hd : d∣poly (target n-u)
  · simp only [hd,ite_true,reduceWeights,ite_eq_left (hC.coprime_dvd_left hd)]
  · simp only [hd,ite_false]

theorem untouched_rows_zero {X n h : ℕ} (hX : 120≤X) (hn : n∈hardTargets X)
    (hh : ¬h.Coprime 30) : rows X (target n%5) n h=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hu,hDiv⟩ := mem_filter.mp hu
  exact hh ((clean_wheel hX hn (mem_filter.mp hu).2).coprime_dvd_left hDiv)

private theorem row_identity {X c n h : ℕ} (hX : 120≤X) (hn : n∈hardTargets X) (hh : 0<h) :
    congruenceMass h (data X c) (target n)=(rows X c n h:ℂ) := by
  have hB (u : Fin (dim X)) (hu : data X c u≠0) : (u:ℕ)≤target n := by
    have hmem : u∈rightFin X c := by
      by_contra h
      exact hu (by simp [data,h])
    exact geom_right hX hn u hmem
  rw [congruence_physical hh (data X c) hB]
  let S := (rightFin X c).filter (fun u : Fin (dim X) => h∣poly (target n-u))
  have hC : (S.card:ℂ)=∑ u : Fin (dim X),if u∈S then (1:ℂ) else 0 := by
    rw [←sum_filter]
    simp
  change _=(S.card:ℂ)
  rw [hC]
  apply sum_congr rfl
  intro u _
  by_cases hu : u∈rightFin X c <;> simp [S,data,hu]

def low (X c D Y n : ℕ) (w : ℕ→ℝ) : ℝ :=
  (contribution (small D Y) (grouped D (fun d => (w d:ℂ))) (data X c) (target n)).re

theorem low_eq_mix {X n : ℕ} (hX : 120≤X) (hn : n∈hardTargets X)
    (c D Y : ℕ) (w : ℕ→ℝ) (hsf : ∀ d∈Icc 1 D,w d≠0 → Squarefree d) :
    low X c D Y n w = mix D Y w (fun h => (rows X c n h:ℝ)) := by
  have h := low_ap_identity D Y (fun d => (w d:ℂ)) (data X c) (target n)
    (fun d hd hz => hsf d hd (fun hu => hz (by simp [hu])))
  have eq :
      (∑ d ∈ Icc 1 D, ((w d:ℂ)/(d:ℂ))*∑ k ∈ d.divisors.filter (fun k => k≤Y),
        ∑ h ∈ k.divisors, (moebius (k/h):ℂ)*
          (((h:ℂ)*((roots (d/h)).card:ℂ))*congruenceMass h (data X c) (target n)))=
        (mix D Y w (fun h => (rows X c n h:ℝ)):ℂ) := by
    unfold mix
    push_cast
    apply sum_congr rfl
    intro d _
    congr 1
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro h hh
    rw [row_identity hX hn (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hh).1
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hh).2))]
  exact congrArg Complex.re (h.trans eq)

theorem low_comparison {X n : ℕ} (hX : 120≤X) (hn : n∈hardTargets X)
    (c D Y : ℕ) (w A : ℕ→ℝ)
    (hw : ∀ d∈Icc 1 D, |w d|≤1)
    (hsf : ∀ d∈Icc 1 D,w d≠0 → Squarefree d)
    (hC : ∀ d∈Icc 1 D,w d≠0 → d.Coprime 30) :
    |low X c D Y n w - mix D Y w A| ≤
      ∑ h∈(Icc 1 Y).filter (fun h => h.Coprime 30),
        (harmonic (D/h):ℝ)^4 * |(rows X c n h:ℝ)-A h| := by
  rw [low_eq_mix hX hn c D Y w hsf]
  exact reduced_row_error D Y w _ A hw hsf hC

/-- The hypothesis specifies the desired left predicate on the same
summands. It may express roughness or the true affine prime pair. -/
theorem profile_lower {X n : ℕ} (hX : 120≤X) (hn : n∈hardTargets X)
    (c D : ℕ) (w : ℕ→ℝ) (P : ℕ→Prop)
    (hW : ∀ u ∈ rightStockCut X c, leftValue D w (target n-u) ≤ if P (target n-u) then 1 else 0) :
    (sieveSum D (fun d => (w d:ℂ)) (data X c) (target n)).re ≤
      (((rightFin X c).filter (fun u : Fin (dim X) => P (target n-u))).card:ℝ) := by
  rw [exact_sieve hX hn]
  calc
    _ ≤ ∑ u∈rightFin X c,if P (target n-u) then (1:ℝ) else 0 :=
      sum_le_sum (fun u hu => hW u (mem_filter.mp hu).2)
    _ = _ := by rw [←sum_filter]; simp

theorem true_B_of_low {X n D Y : ℕ} {w : ℕ→ℝ} {H : ℝ} (hX : 120≤X)
    (hn : n∈hardTargets X) (hH : 0<H) (hLow : 2*H≤low X (target n%5) D Y n w)
    (hGood : n∉originalExceptions X (target n%5) D Y (fun d => (w d:ℂ)) H)
    (hLeft : ∀ u∈rightStockCut X (target n%5), leftValue D w (target n-u)≤
      if leftTrue (target n-u) then 1 else 0) :
    ∃ p q : ℕ, Chen39HardUnion.rawWitness X n p q ∧ q%5=3 := by
  let c := target n%5
  have hN : ‖error X c D Y (fun d => (w d:ℂ)) (target n)‖ < H :=
    lt_of_not_ge (fun h => hGood (mem_filter.mpr ⟨hn,rfl,h⟩))
  have h := (abs_le.mp (Complex.abs_re_le_norm
    (error X c D Y (fun d => (w d:ℂ)) (target n)))).1
  change -‖error X c D Y (fun d => (w d:ℂ)) (target n)‖ ≤
    (sieveSum D (fun d => (w d:ℂ)) (data X c) (target n)).re - low X c D Y n w at h
  have hlo : 2*H≤low X c D Y n w := hLow
  have hP : 0<(sieveSum D (fun d => (w d:ℂ)) (data X c) (target n)).re :=
    by linarith only [hN,h,hlo,hH]
  have hCount := hP.trans_le (profile_lower hX hn c D w leftTrue hLeft)
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.cast_pos.mp hCount)
  exact (physical_B_iff hX hn).mpr ⟨u,(mem_filter.mp (mem_filter.mp hu).1).2,(mem_filter.mp hu).2⟩

theorem true_B_of_row_model {X n D Y : ℕ} {w A : ℕ→ℝ} {H : ℝ} (hX : 120≤X)
    (hn : n∈hardTargets X) (hH : 0<H)
    (hw : ∀ d∈Icc 1 D, |w d|≤1)
    (hsf : ∀ d∈Icc 1 D,w d≠0 → Squarefree d)
    (hC : ∀ d∈Icc 1 D,w d≠0 → d.Coprime 30)
    (hMain : 3*H ≤ mix D Y w A)
    (hModel : ∑ h∈(Icc 1 Y).filter (fun h => h.Coprime 30),
      (harmonic (D/h):ℝ)^4 * |(rows X (target n%5) n h:ℝ)-A h| ≤ H)
    (hGood : n∉originalExceptions X (target n%5) D Y (fun d => (w d:ℂ)) H)
    (hLeft : ∀ u∈rightStockCut X (target n%5), leftValue D w (target n-u)≤
      if leftTrue (target n-u) then 1 else 0) :
    ∃ p q : ℕ, Chen39HardUnion.rawWitness X n p q ∧ q%5=3 := by
  apply true_B_of_low hX hn hH _ hGood hLeft
  have hh := (abs_le.mp ((low_comparison hX hn (target n%5) D Y w A hw hsf hC).trans hModel)).1
  linarith only [hMain,hh]

#print axioms true_B_of_row_model
#print axioms physical_reduce
#print axioms untouched_rows_zero
#print axioms low_eq_mix
#print axioms low_comparison
#print axioms profile_lower
#print axioms true_B_of_low

end

end Chen39AffineFareyB

