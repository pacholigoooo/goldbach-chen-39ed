import Chen39CaiCRT
import Chen39MarkedModuli
import Chen39TrueChenShiftTransfer

/-! From reduced-residue endpoint errors to a sum of signed CRT row errors.
The stock is indexed by its representations, and the labels record the
divisors in the combined physical modulus. -/

namespace Chen39CaiSwitchedRows

open Finset Chen39SwitchedStock Chen39CaiCRT
open scoped Classical
noncomputable section

theorem right_wheel_reduced (n j : ℕ) (hj : j = 0 ∨ j = 2 ∨ j = 6) :
    let a := Chen39TrueChenShiftTransfer.rightWheel n + j
    a < 1050 ∧ a.Coprime 1050 := by
  rcases hj with rfl | rfl | rfl <;>
    simp only [Chen39TrueChenShiftTransfer.rightWheel] <;> split <;> split <;> decide

theorem strip_five_dvd_iff {q ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 < ℓ) :
    ℓ ∣ ChenAllResidueRows.stripFive (q + 8) ↔ ℓ ∣ q + 8 := by
  unfold ChenAllResidueRows.stripFive
  split
  · rename_i h5
    have hq : q + 8 = 5 * ((q + 8) / 5) := by omega
    have hn : ¬ ℓ ∣ 5 := fun hd => (not_le_of_gt h7)
      ((Nat.le_of_dvd (by decide : 0 < 5) hd).trans (by decide))
    constructor
    · intro hd
      rw [hq]
      exact hℓ.dvd_mul.mpr (Or.inr hd)
    · intro hd
      rw [hq] at hd
      exact (hℓ.dvd_mul.mp hd).resolve_left hn
  · rfl

variable {α β : Type*}

def modulus (W : β → ℕ) (s : β → Finset ℕ) (x : β) : ℕ := W x * ∏ p ∈ s x, p

def rootCount (R : (x : β) → (p : ℕ) → Finset (ZMod p)) (s : β → Finset ℕ)
    (x : β) : ℕ := ∏ p ∈ s x, (R x p).card

def rowError (A : Finset α) (t : α → ℕ) (W a : β → ℕ) (s : β → Finset ℕ)
    (R : (x : β) → (p : ℕ) → Finset (ZMod p)) (x : β) : ℝ :=
  mass A (fun y => t y % W x = a x ∧ ∀ p ∈ s x, (t y : ZMod p) ∈ R x p) -
    (rootCount R s x : ℝ) * ((A.card : ℝ) / (modulus W s x).totient)

def endpointAndNonunitError (U Y C m : ℕ) (low high : ℕ → ℝ) : ℝ :=
  low m + high m + ((m.primeFactors.card * (C * (U / Y)) : ℕ) : ℝ) / m.totient

theorem abs_sum_marked_interval_rows_le (A : Finset α) (t : α → ℕ) {L U Y C : ℕ}
    (hLU : L ≤ U) (hY : 0 < Y)
    (hSmall : ∀ y ∈ interval A t L U, ∀ p : ℕ, p.Prime → p ∣ t y → Y ≤ p)
    (hMult : ∀ m : ℕ, (A.filter (fun y => t y = m)).card ≤ C)
    (Γ : Finset β) (G : Finset ℕ) (W a : β → ℕ) (s : β → Finset ℕ)
    (R : (x : β) → (p : ℕ) → Finset (ZMod p))
    (hWheel : ∀ x ∈ Γ, a x < W x ∧ (a x).Coprime (W x))
    (hPrimes : ∀ x ∈ Γ, ∀ p ∈ s x, p.Prime ∧ (W x).Coprime p)
    (hReduced : ∀ x ∈ Γ, ∀ p ∈ s x, ∀ v ∈ R x p, v ≠ 0)
    (hRange : ∀ x ∈ Γ, modulus W s x ∈ G) (hPos : ∀ m ∈ G, 0 < m)
    (k : ℕ) (labels : β → Fin k → ℕ) (hInj : Set.InjOn labels Γ)
    (hDvd : ∀ x ∈ Γ, ∀ i : Fin k, labels x i ∣ modulus W s x)
    (weight : β → ℝ) (weightBound rootBound low high : ℕ → ℝ)
    (hWeightBound : ∀ m ∈ G, 0 ≤ weightBound m)
    (hRootBound : ∀ m ∈ G, 0 ≤ rootBound m)
    (hLow : ∀ m ∈ G, 0 ≤ low m) (hHigh : ∀ m ∈ G, 0 ≤ high m)
    (hWeight : ∀ x ∈ Γ, |weight x| ≤ weightBound (modulus W s x))
    (hRoot : ∀ x ∈ Γ, (rootCount R s x : ℝ) ≤ rootBound (modulus W s x))
    (hLowErr : ∀ m ∈ G, ∀ b : ℕ, b.Coprime m → |unitError (through A t L) t m b| ≤ low m)
    (hHighErr : ∀ m ∈ G, ∀ b : ℕ, b.Coprime m → |unitError (through A t U) t m b| ≤ high m) :
    |∑ x ∈ Γ, weight x * rowError (interval A t L U) t W a s R x| ≤
      ∑ m ∈ G, ((m.divisors.card : ℝ) ^ k) *
        (weightBound m * (rootBound m * endpointAndNonunitError U Y C m low high)) := by
  have hEndNN (m : ℕ) (hm : m ∈ G) : 0 ≤ endpointAndNonunitError U Y C m low high := by
    unfold endpointAndNonunitError
    exact add_nonneg (add_nonneg (hLow m hm) (hHigh m hm)) (by positivity)
  apply Chen39MarkedModuli.abs_sum_marked_errors_le Γ G (modulus W s) (k := k) labels
    hInj hRange hPos hDvd weight (rowError (interval A t L U) t W a s R) weightBound
    (fun m => rootBound m * endpointAndNonunitError U Y C m low high)
    hWeightBound (fun m hm => mul_nonneg (hRootBound m hm) (hEndNN m hm)) hWeight
  intro x hx
  let m := modulus W s x
  have hm : m ∈ G := hRange x hx
  have hErr (b : ℕ) (hb : b.Coprime m) :
      |fullError (interval A t L U) t m b| ≤ endpointAndNonunitError U Y C m low high :=
    (full_interval_error_le A t hLU (hPos m hm) hY hSmall hMult).trans
      (add_le_add (add_le_add (hLowErr m hm b hb) (hHighErr m hm b hb)) le_rfl)
  have hRow : |rowError (interval A t L U) t W a s R x| ≤
      (rootCount R s x : ℝ) * endpointAndNonunitError U Y C m low high :=
    abs_class_row_le (interval A t L U) t (R x) (s x)
      (hWheel x hx).1 (hWheel x hx).2 (hPrimes x hx) (hReduced x hx) hErr
  exact hRow.trans (mul_le_mul_of_nonneg_right (hRoot x hx) (hEndNN m hm))

#print axioms right_wheel_reduced
#print axioms strip_five_dvd_iff
#print axioms abs_sum_marked_interval_rows_le

end
end Chen39CaiSwitchedRows
