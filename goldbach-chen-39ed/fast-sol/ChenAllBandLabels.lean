import Chen39SmallCofactorCandidates
import Chen39SmallCofactorRows

namespace ChenAllBandLabels

open Finset
open ChenSquareSample.BrunCut
open Chen39SmallCofactorSupport Chen39SmallCofactorRows Chen39SmallCofactorCandidates
open Chen39SymmetricSquareSieve
open scoped Classical

open private Chen39SmallCofactorSupport.clean_except_prime
  Chen39SmallCofactorSupport.labels_coprime from Chen39SmallCofactorSupport
open private Chen39SymmetricSquareSieve.lambdaTwo_nonneg
  Chen39SymmetricSquareSieve.log_mono_nat from Chen39SymmetricSquareSieve

/-- The label is one if the form is clean at the cutoff, and otherwise
records its least prime divisor. -/
def allCoFactorTag (w t : ℕ) : ℕ :=
  if t.minFac ≤ w then t.minFac else 1

theorem minFac_complement_above_cutoff {t w : ℕ} (ht : 1 < t) (hSize : w ^ 2 < t)
    (hTwo : t.primeFactorsList.length = 2) :
    ∃ v : ℕ, v.Prime ∧ t = t.minFac * v ∧ t.minFac ≤ v ∧ w < v := by
  obtain ⟨v, hv, hProd⟩ := two_factors_at_prime (by omega : 0 < t) hTwo
    (Nat.minFac_prime (by omega)) (Nat.minFac_dvd t)
  have hOrder : t.minFac ≤ v := Nat.minFac_le_of_dvd hv.two_le (by
    rw [hProd]
    exact dvd_mul_left v t.minFac)
  refine ⟨v, hv, hProd, hOrder, ?_⟩
  by_cases hw : t.minFac ≤ w
  · by_contra! hvw
    apply hSize.not_ge
    rw [hProd, pow_two]
    exact Nat.mul_le_mul hw hvw
  · exact (lt_of_not_ge hw).trans_le hOrder

private theorem tag_eq_of_cover {w t s : ℕ} (ht : 1 < t) (hs : s ∈ tags w) (hsD : s ∣ t)
    (hClean : ∀ ℓ ∈ w.primesLE, ¬ ℓ ∣ s → ¬ ℓ ∣ t) : s = allCoFactorTag w t := by
  unfold allCoFactorTag
  by_cases hSmall : t.minFac ≤ w
  · rw [ite_eq_left hSmall]
    have hp : t.minFac.Prime := Nat.minFac_prime (by omega)
    have hMem : t.minFac ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hSmall, hp⟩
    have hDiv : t.minFac ∣ s := Decidable.byContradiction
      (fun h => hClean t.minFac hMem h (Nat.minFac_dvd t))
    rcases mem_insert.mp hs with hOne | hSPrime
    · exact False.elim (hp.ne_one (Nat.dvd_one.mp (hOne ▸ hDiv)))
    · exact (((Nat.dvd_prime (Nat.prime_of_mem_primesLE hSPrime)).mp hDiv).resolve_left hp.ne_one).symm
  · rw [ite_eq_right hSmall]
    rcases mem_insert.mp hs with hOne | hSPrime
    · exact hOne
    · obtain ⟨hw, hp⟩ := Nat.mem_primesLE.mp hSPrime
      exact False.elim (hSmall ((Nat.minFac_le_of_dvd hp.two_le hsD).trans hw))

theorem mem_allCoFactorTag {n q w : ℕ} (hqn : q ≤ n) (hSize : w ^ 2 < q + 8)
    (hSF : Squarefree (q + 8)) (hW : 0 < lambdaTwo (q + 8)) :
    let s := allCoFactorTag w (q + 8)
    s ∈ tags w ∧ s ∣ q + 8 ∧
      (∀ ℓ ∈ w.primesLE, ¬ ℓ ∣ s → ¬ ℓ ∣ q + 8) ∧
      lambdaTwo (q + 8) ≤ 2 * Real.log ((n + 8 : ℕ) : ℝ) * tagWeight (n + 8) s := by
  obtain ⟨s, hs, hsD, hClean, hBound⟩ := eighth_form_label hqn hSize hSF hW
  have hTag : s = allCoFactorTag w (q + 8) := tag_eq_of_cover (by omega) hs hsD hClean
  subst s
  exact ⟨hs, hsD, hClean, by simpa only [tagWeight, cofactorLog] using hBound⟩

/-- The same tagged row and pointwise price work across the whole band of
smaller factors of the sixth form. -/
theorem all_cofactor_pointwise {n w q : ℕ} (hqn : q ≤ n) (hMod : q % 6 = 5)
    (hSize : w ^ 2 < q + 6)
    (hAnchor : Clean w (n - q) ∧ Clean w (n - q + 2) ∧ Clean w q ∧ Clean w (q + 2))
    (hSixSF : Squarefree (q + 6)) (hEightSF : Squarefree (q + 8))
    (hTwo : (q + 6).primeFactorsList.length = 2) :
    lambdaTwo (q + 8) = 0 ∨
      let r := (q + 6).minFac
      let s := allCoFactorTag w (q + 8)
      r ∈ (n + 6).sqrt.primesLE ∧ s ∈ tags w ∧ r.Coprime s ∧ q ∈ tagRow n w r s ∧
        lambdaTwo (q + 6) * lambdaTwo (q + 8) ≤
          4 * Real.log ((n + 8 : ℕ) : ℝ) ^ 2 * Real.log (r : ℝ) * tagWeight (n + 8) s := by
  by_cases hZero : lambdaTwo (q + 8) = 0
  · exact Or.inl hZero
  right
  let r := (q + 6).minFac
  let s := allCoFactorTag w (q + 8)
  let B := Real.log ((n + 8 : ℕ) : ℝ)
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrD : r ∣ q + 6 := Nat.minFac_dvd _
  obtain ⟨v, hv, hProd, hOrder, hvw⟩ := minFac_complement_above_cutoff
    (by omega : 1 < q + 6) hSize hTwo
  have hrSqrt : r ≤ (n + 6).sqrt := Nat.le_sqrt.mpr (calc
    r * r ≤ r * v := Nat.mul_le_mul_left r hOrder
    _ = q + 6 := hProd.symm
    _ ≤ n + 6 := by omega)
  have hW : 0 < lambdaTwo (q + 8) := lt_of_le_of_ne
    (Chen39SymmetricSquareSieve.lambdaTwo_nonneg _) (Ne.symm hZero)
  obtain ⟨hs, hsD, hEightClean, hsBound⟩ := mem_allCoFactorTag hqn
    (by omega : w ^ 2 < q + 8) hEightSF hW
  have hSixClean := Chen39SmallCofactorSupport.clean_except_prime hProd hv hvw
  refine ⟨Nat.mem_primesLE.mpr ⟨hrSqrt, hr⟩, hs,
    Chen39SmallCofactorSupport.labels_coprime hMod hr hrD hsD, ?_, ?_⟩
  · apply mem_tagRow hqn hrD hsD
    intro ℓ hℓ _ hNot
    have hrNo : ¬ ℓ ∣ r := fun h => hNot (dvd_mul_of_dvd_left h s)
    have hsNo : ¬ ℓ ∣ s := fun h => hNot (dvd_mul_of_dvd_right h r)
    exact ⟨hAnchor.2.2.1 ℓ hℓ, hAnchor.2.2.2 ℓ hℓ, hSixClean ℓ hℓ hrNo,
      hEightClean ℓ hℓ hsNo, hAnchor.1 ℓ hℓ, hAnchor.2.1 ℓ hℓ⟩
  · have hvD : v ∣ q + 6 := by rw [hProd]; exact dvd_mul_left v r
    have hvBound : v ≤ n + 8 := (Nat.le_of_dvd (by omega : 0 < q + 6) hvD).trans (by omega)
    have hlog := Chen39SymmetricSquareSieve.log_mono_nat hvBound
    have hEqu := lambdaTwo_mul_distinct_primes hr hv (hProd ▸ hSixSF)
    have hrBound : lambdaTwo (q + 6) ≤ 2 * Real.log (r : ℝ) * B := by
      rw [show lambdaTwo (q + 6) = lambdaTwo (r * v) from congrArg _ hProd, hEqu]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    exact (mul_le_mul hrBound hsBound hW.le (by positivity)).trans_eq (by dsimp [B]; ring)

theorem all_cofactor_of_candidate {X n q w : ℕ} (h : CandidateData X n q w)
    (hTwo : (q + 6).primeFactorsList.length = 2) :
    lambdaTwo (q + 8) = 0 ∨
      let r := (q + 6).minFac
      let s := allCoFactorTag w (q + 8)
      r ∈ (n + 6).sqrt.primesLE ∧ s ∈ tags w ∧ r.Coprime s ∧ q ∈ tagRow n w r s ∧
        lambdaTwo (q + 6) * lambdaTwo (q + 8) ≤
          4 * Real.log ((n + 8 : ℕ) : ℝ) ^ 2 * Real.log (r : ℝ) * tagWeight (n + 8) s :=
  all_cofactor_pointwise h.le_target h.mod_six h.square_cut h.anchor_clean
    h.shift_squarefree.1 h.shift_squarefree.2 hTwo

#print axioms minFac_complement_above_cutoff
#print axioms mem_allCoFactorTag
#print axioms all_cofactor_pointwise
#print axioms all_cofactor_of_candidate

end ChenAllBandLabels
