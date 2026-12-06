import Chen39P2MarkerIntegerLevel
import Chen39ReverseFareyBrun
import Chen39CofactorP3RowContext
import Chen39MarkedBandUpper
import Chen39MixedBV

/-! The actual positive marked rows share a single prime progression error budget. -/

set_option autoImplicit false

namespace Chen39P2MarkedRowBudget

open Finset Filter FareyBrun ErdosStraus.BrunHooley GoldbachRoughFifth
open Chen39CofactorBrunWeights Chen39CofactorBVRows Chen39CofactorBVWeight
open Chen39CofactorMarkedBV Chen39LinearSieveAudit Chen39ReverseFareyBrun
open Chen39P2MarkerIntegerLevel
open Chen39TripleSwitch (sevenClass seven_class_units)
open Chen39TripleSwitchBV (lowPrimes)
open scoped Classical Topology

noncomputable section

open private Chen39ReverseFareyBrun.farey_blocks_subset
  Chen39ReverseFareyBrun.farey_blocks_disjoint Chen39ReverseFareyBrun.farey_selected_subset
  Chen39ReverseFareyBrun.farey_selected_level from Chen39ReverseFareyBrun
open private Chen39CofactorRoughSupply.roots Chen39CofactorRoughSupply.roots_card_le
  Chen39CofactorRoughSupply.roots_nonzero from Chen39CofactorRoughSupply
open private Chen39CofactorP4Supply.prime_coprime_wheel from Chen39CofactorP4Supply
open private Chen39CofactorP3RowContext.band_divisor_properties
  Chen39CofactorP3RowContext.mem_bvModuli_of_squarefree from Chen39CofactorP3RowContext

def fwdFareyWeight (n K w u : ℕ) : ℝ :=
  FareyBrun.box (fareyBlocks w)
    (fun p => if (u : ZMod p) ∈ Chen39CofactorRoughSupply.roots n p then 1 else 0)
    (evenRank K w)

def windowMass (X : ℕ) : ℝ :=
  (((7 * X / 40 : ℕ) : ℝ) - (X / 6 : ℕ)) / (Nat.totient 210 : ℝ)

def markedRowError (X n K w Z Y : ℕ) (D : ℕ → ℕ) : ℝ :=
  ∑ r ∈ lowPrimes Z Y,
    Chen39MarkedBandUpper.error w Z (D r)
      ((wheelRow 210 (sevenClass n) (X / 6) (7 * X / 40)).filter (fun u => r ∣ 5 * u - 2))
      (fun u => bvPrimeWeight u * fwdFareyWeight n K w u)
      (windowMass X * forwardFareyModel n K w * progressionDensity r)

set_option maxHeartbeats 2500000 in
/-- All marked row errors fit into one sum of reduced-class errors on combined moduli. -/
theorem marked_row_budget (X n K w Z Y Q : ℕ) (D : ℕ → ℕ) (hX : 480 ≤ X)
    (hw : 7 ≤ w) (hwZ : w < Z) (hYX : Y ≤ X)
    (hBlock : ∀ r ∈ lowPrimes Z Y, 210 * fareyLevel K w * (r * D r) ≤ Q) :
    markedRowError X n K w Z Y D ≤
      ∑ d ∈ bvModuli X Q 210,
        (5 : ℝ) ^ d.primeFactors.card * classError (X / 6) (7 * X / 40) (210 * d) := by
  let P := fareyBlocks w
  let k := evenRank K w
  let low := Chen39CofactorRoughSupply.roots n
  let S := ((w.primesLE.prod id).divisors).filter (fun d => d ≤ fareyLevel K w)
  let rows := fun r => (bandProduct w Z).divisors.filter (fun e => e < D r)
  have hTwo : 2 ≤ w := by omega
  have hClass : sevenClass n < 210 := by unfold sevenClass; split <;> decide
  have hWindow : X / 6 ≤ 7 * X / 40 := by omega
  have hLeft : 1 ≤ X / 6 := by omega
  have hSep : Pairwise (fun i j => Disjoint (P i) (P j)) := Chen39ReverseFareyBrun.farey_blocks_disjoint hTwo
  have hP (j : Fin (blockCount w)) (p : ℕ) (hp : p ∈ P j) :
      p.Prime ∧ Nat.Coprime 210 p ∧ p ≤ w := by
    have hp' := Chen39ReverseFareyBrun.farey_blocks_subset j hp
    obtain ⟨hpPrimes, hp₇⟩ := mem_filter.mp hp'
    have hpPrime := Nat.prime_of_mem_primesLE hpPrimes
    exact ⟨hpPrime, Chen39CofactorP4Supply.prime_coprime_wheel hpPrime hp₇, Nat.le_of_mem_primesLE hpPrimes⟩
  have hLow (p : ℕ) : (low p).card ≤ 5 ∧ ∀ v ∈ low p, v ≠ 0 :=
    ⟨Chen39CofactorRoughSupply.roots_card_le n p,
      fun _ hv => Chen39CofactorRoughSupply.roots_nonzero hv⟩
  have hPrimorial : Squarefree (w.primesLE.prod id) := by
    rw [show w.primesLE.prod id = ∏ p ∈ w.primesLE, p from rfl, ← primorial_eq_prod_primesLE]
    exact squarefree_primorial w
  have hSupp (f : Fin (blockCount w) → Finset ℕ) (hf : f ∈ choices P k) :
      selectedProduct f ∈ S := by
    have hSub : selected f ⊆ w.primesLE := fun p hp =>
      (mem_filter.mp (Chen39ReverseFareyBrun.farey_selected_subset (K := K) hf hp)).1
    exact mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ id hSub, hPrimorial.ne_zero⟩,
       Chen39ReverseFareyBrun.farey_selected_level hTwo hf⟩
  have hSmallPos (d : ℕ) (hd : d ∈ S) : 0 < d :=
    Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have hSmall (d : ℕ) (hd : d ∈ S) : Squarefree d ∧ ∀ p ∈ d.primeFactors, p ≤ w := by
    have hdDiv := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    refine ⟨hPrimorial.squarefree_of_dvd hdDiv, ?_⟩
    intro p hp
    have hpMem := Nat.primeFactors_mono hdDiv hPrimorial.ne_zero hp
    have hPfull : (w.primesLE.prod id).primeFactors = w.primesLE :=
      Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primesLE hp)
    rw [hPfull] at hpMem
    exact Nat.le_of_mem_primesLE hpMem
  have hMark (r : ℕ) (hr : r ∈ lowPrimes Z Y) :
      r.Prime ∧ w < r ∧ r ≤ X ∧ Nat.Coprime 210 r := by
    obtain ⟨hrBand, hrPrime⟩ := mem_filter.mp hr
    obtain ⟨hrZ, hrY⟩ := mem_Ico.mp hrBand
    have hrW := hwZ.trans_le hrZ
    exact ⟨hrPrime, hrW, hrY.le.trans hYX, Chen39CofactorP4Supply.prime_coprime_wheel hrPrime (hw.trans_lt hrW)⟩
  have hRows (r : ℕ) (hr : r ∈ lowPrimes Z Y) (e : ℕ) (he : e ∈ rows r) :
      Squarefree e ∧ ∀ p ∈ e.primeFactors, w < p ∧ p < r ∧ Nat.Coprime 210 p := by
    obtain ⟨heSq, hPrime⟩ := Chen39CofactorP3RowContext.band_divisor_properties (mem_filter.mp he).1
    refine ⟨heSq, ?_⟩
    intro p hp
    obtain ⟨hpPrime, hpW, hpZ⟩ := hPrime p hp
    have hrZ := (mem_Ico.mp (mem_filter.mp hr).1).1
    exact ⟨hpW, hpZ.trans_le hrZ, Chen39CofactorP4Supply.prime_coprime_wheel hpPrime (hw.trans_lt hpW)⟩
  have hJoin (d : ℕ) (hd : d ∈ S) (r : ℕ) (hr : r ∈ lowPrimes Z Y)
      (e : ℕ) (he : e ∈ rows r) : d * e * r ∈ bvModuli X Q 210 := by
    obtain ⟨hdSq, hdP⟩ := hSmall d hd
    obtain ⟨hrP, hrW, hrX, _⟩ := hMark r hr
    obtain ⟨heSq, heP⟩ := hRows r hr e he
    have her : e.Coprime r := by
      apply Nat.Coprime.symm
      exact hrP.coprime_iff_not_dvd.mpr
        (fun hrDiv => (heP r (hrP.mem_primeFactors hrDiv heSq.ne_zero)).2.1.false)
    have hSq : Squarefree (e * r) := (Nat.squarefree_mul her).mpr ⟨heSq, hrP.squarefree⟩
    have hEr (p : ℕ) (hp : p ∈ (e * r).primeFactors) : w < p ∧ p ≤ X := by
      rw [Nat.primeFactors_mul heSq.ne_zero hrP.ne_zero] at hp
      rcases mem_union.mp hp with hp | hp
      · exact ⟨(heP p hp).1, ((heP p hp).2.1.le).trans hrX⟩
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hrP).mp
          (Nat.dvd_of_mem_primeFactors hp)
        exact ⟨hrW, hrX⟩
    have hC : d.Coprime (e * r) := by
      by_contra hNot
      obtain ⟨p, hp, hpd, hpEr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hNot
      exact ((hEr p (hp.mem_primeFactors hpEr hSq.ne_zero)).1).not_ge
        (hdP p (hp.mem_primeFactors hpd hdSq.ne_zero))
    rw [Nat.mul_assoc]
    apply Chen39CofactorP3RowContext.mem_bvModuli_of_squarefree ((Nat.squarefree_mul hC).mpr ⟨hdSq, hSq⟩)
    · intro p hp
      rw [Nat.primeFactors_mul hdSq.ne_zero hSq.ne_zero] at hp
      rcases mem_union.mp hp with hp | hp
      · exact (hdP p hp).trans (hrW.le.trans hrX)
      · exact (hEr p hp).2
    · have hdLev : d ≤ fareyLevel K w := (mem_filter.mp hd).2
      have heLev : e ≤ D r := (mem_filter.mp he).2.le
      calc
        210 * (d * (e * r)) = 210 * d * (r * e) := by ring
        _ ≤ 210 * fareyLevel K w * (r * D r) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hdLev) (Nat.mul_le_mul_left _ heLev)
        _ ≤ Q := hBlock r hr
  have h := @marked_box_remainders (blockCount w) 210 (sevenClass n) (X / 6) (7 * X / 40)
    w hClass (seven_class_units n).1 hWindow hLeft hw P k S (bvModuli X Q 210) (lowPrimes Z Y)
    rows low hLow hP hSep hSupp hSmallPos (fun d hd => (hSmall d hd).2)
    (fun r hr => ⟨(hMark r hr).1, (hMark r hr).2.1, (hMark r hr).2.2.2⟩) hRows hJoin
  simpa only [markedRowError, Chen39MarkedBandUpper.error, rows, P, k, low, fwdFareyWeight,
    windowMass, forwardFareyModel, marked_divisor_sum_eq_ite] using h

theorem eventually_marked_block_budget (K : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ r ∈ lowPrimes (markCut X) (markUpper X),
      210 * fareyLevel K (sharedCut K X) * (r * markLevel X r) ≤
        ⌊(X : ℝ) ^ (999 / 2000 : ℝ)⌋₊ := by
  have hPower := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1 : ℕ), eventually_marked_modulus_le,
    hPower.eventually_ge_atTop 210] with X hX hMark hSlack
  intro r hr
  obtain ⟨hrZ, hrY⟩ := mem_Ico.mp (mem_filter.mp hr).1
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  apply Nat.le_floor
  push_cast
  calc
    210 * (fareyLevel K (sharedCut K X) : ℝ) * ((r : ℝ) * (markLevel X r : ℝ)) ≤
        210 * (X : ℝ) ^ (1 / 2000 : ℝ) * (X : ℝ) ^ (249 / 500 : ℝ) := by
      have h := hMark r hrZ hrY
      push_cast at h
      exact mul_le_mul (mul_le_mul_of_nonneg_left (shared_cut_level K X) (by norm_num))
        h (by positivity) (by positivity)
    _ = 210 * (X : ℝ) ^ (997 / 2000 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hXpos]
      norm_num
    _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (997 / 2000 : ℝ) :=
      mul_le_mul_of_nonneg_right hSlack (Real.rpow_nonneg hXpos.le _)
    _ = (X : ℝ) ^ (999 / 2000 : ℝ) := by
      rw [← Real.rpow_add hXpos]
      norm_num

/-- The actual rounded layers give one BV saving uniform over every target on the wheel. -/
theorem actual_marked_row_budget_uniform (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      markedRowError X n K (sharedCut K X) (markCut X) (markUpper X) (markLevel X) ≤
        C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  obtain ⟨C, hC, hBV⟩ := Chen39MixedBV.weighted_class_error (θ := (999 / 2000 : ℝ))
    (by norm_num) (by norm_num) 5 A
  refine ⟨C, hC, ?_⟩
  intro K
  filter_upwards [eventually_ge_atTop (480 : ℕ), hBV, shared_cut_eventually K,
    eventually_marked_block_budget K] with X hX hBV hSmall hBlock
  intro n
  have hXone : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hwZ : sharedCut K X < markCut X := by
    apply hSmall.2.1.trans_le
    exact Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hXone (by norm_num))
  have hYX : markUpper X ≤ X := by
    apply Nat.ceil_le.mpr
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hXone (show (1 / 3 : ℝ) ≤ 1 by norm_num))
  have hFinite := marked_row_budget X n K (sharedCut K X) (markCut X) (markUpper X)
    ⌊(X : ℝ) ^ (999 / 2000 : ℝ)⌋₊ (markLevel X) hX hSmall.1 hwZ hYX hBlock
  exact hFinite.trans (hBV X le_rfl 210 (by norm_num))

theorem actual_marked_row_budget (K A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ n : ℕ,
      markedRowError X n K (sharedCut K X) (markCut X) (markUpper X) (markLevel X) ≤
        C * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  obtain ⟨C, hC, hBudget⟩ := actual_marked_row_budget_uniform A
  exact ⟨C, hC, hBudget K⟩

end

end Chen39P2MarkedRowBudget

#print axioms Chen39P2MarkedRowBudget.marked_row_budget
#print axioms Chen39P2MarkedRowBudget.eventually_marked_block_budget
#print axioms Chen39P2MarkedRowBudget.actual_marked_row_budget_uniform
#print axioms Chen39P2MarkedRowBudget.actual_marked_row_budget
