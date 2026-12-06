import Chen39SwitchedStock
import Mathlib.Algebra.BigOperators.Associated

/-! Prime product boxes for the switched terms. The index is the tuple of
factors, so equal products keep their actual labelled multiplicities. -/

namespace Chen39CaiProductStock

open Finset Chen39SwitchedStock
open scoped Classical
noncomputable section

def box {k : ℕ} (P : Fin k → Finset ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset P

def product {k : ℕ} (t : Fin k → ℕ) : ℕ := ∏ i, t i

theorem mem_shifted_interval {k j L U : ℕ} {P : Fin k → Finset ℕ} {t : Fin k → ℕ}
    (hj : j ≤ product t) :
    t ∈ interval (box P) product (L + j) (U + j) ↔
      (∀ i, t i ∈ P i) ∧ L < product t - j ∧ product t - j ≤ U := by
  change t ∈ (box P).filter _ ↔ _
  simp only [box, mem_filter, Fintype.mem_piFinset]
  constructor <;> rintro ⟨hBox, hLo, hHi⟩ <;> exact ⟨hBox, by omega, by omega⟩

private theorem product_pos {k : ℕ} {P : Fin k → Finset ℕ}
    (hP : ∀ i p, p ∈ P i → p.Prime) {t : Fin k → ℕ} (ht : t ∈ box P) : 0 < product t :=
  prod_pos fun i _ => (hP i (t i) (Fintype.mem_piFinset.mp ht i)).pos

theorem prime_factor_of_box {k r : ℕ} {P : Fin k → Finset ℕ}
    (hP : ∀ i p, p ∈ P i → p.Prime) {t : Fin k → ℕ} (ht : t ∈ box P)
    (hr : r.Prime) (hd : r ∣ product t) : ∃ i, t i = r := by
  obtain ⟨i, _, hi⟩ := (hr.prime.dvd_finsetProd_iff t).mp hd
  exact ⟨i, ((Nat.dvd_prime_two_le (hP i (t i) (Fintype.mem_piFinset.mp ht i)) hr.two_le).mp hi).symm⟩

theorem factors_ge {k Y : ℕ} {P : Fin k → Finset ℕ}
    (hP : ∀ i p, p ∈ P i → p.Prime ∧ Y ≤ p) {S : Finset (Fin k → ℕ)} (hS : S ⊆ box P) :
    ∀ t ∈ S, ∀ r : ℕ, r.Prime → r ∣ product t → Y ≤ r := by
  intro t ht r hr hd
  obtain ⟨i, hi⟩ := prime_factor_of_box (fun i p hp => (hP i p hp).1) (hS ht) hr hd
  exact hi ▸ (hP i (t i) (Fintype.mem_piFinset.mp (hS ht) i)).2

theorem fiber_card_le {k : ℕ} {P : Fin k → Finset ℕ}
    (hP : ∀ i p, p ∈ P i → p.Prime) {S : Finset (Fin k → ℕ)} (hS : S ⊆ box P)
    (m : ℕ) : (S.filter (fun t => product t = m)).card ≤ k ^ k := by
  let F := S.filter (fun t => product t = m)
  change F.card ≤ k ^ k
  by_cases hF : F.Nonempty
  · obtain ⟨t, ht⟩ := hF
    obtain ⟨htS, htM⟩ := mem_filter.mp ht
    have hm : m ≠ 0 := (htM ▸ product_pos hP (hS htS)).ne'
    have hFactors : m.primeFactors ⊆ Finset.univ.image t := by
      intro r hr
      have hd : r ∣ product t := htM.symm ▸ Nat.dvd_of_mem_primeFactors hr
      obtain ⟨i, hi⟩ := prime_factor_of_box hP (hS htS) (Nat.prime_of_mem_primeFactors hr) hd
      exact mem_image.mpr ⟨i, mem_univ _, hi⟩
    have hCard : m.primeFactors.card ≤ k := by
      calc
        _ ≤ (Finset.univ.image t).card := card_le_card hFactors
        _ ≤ (Finset.univ : Finset (Fin k)).card := card_image_le
        _ = k := by simp
    have hSub : F ⊆ box (fun _ => m.primeFactors) := by
      intro f hf
      obtain ⟨hfS, hfM⟩ := mem_filter.mp hf
      apply Fintype.mem_piFinset.mpr
      intro i
      have hp := hP i (f i) (Fintype.mem_piFinset.mp (hS hfS) i)
      have hd : f i ∣ product f := dvd_prod_of_mem f (mem_univ i)
      exact hp.mem_primeFactors (hfM ▸ hd) hm
    calc
      F.card ≤ (box (fun _ : Fin k => m.primeFactors)).card := card_le_card hSub
      _ = m.primeFactors.card ^ k := by simp [box, Fintype.card_piFinset]
      _ ≤ _ := Nat.pow_le_pow_left hCard k
  · simp [not_nonempty_iff_eq_empty.mp hF]

/-- Uniform stock multiplicity for every switched term in the P11 budget. -/
theorem cai_fiber_card_le {k : ℕ} (hk : k ≤ 199) {P : Fin k → Finset ℕ}
    (hP : ∀ i p, p ∈ P i → p.Prime) {S : Finset (Fin k → ℕ)} (hS : S ⊆ box P)
    (m : ℕ) : (S.filter (fun t => product t = m)).card ≤ 199 ^ 199 :=
  (fiber_card_le hP hS m).trans
    ((Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right (by decide) hk))

#print axioms mem_shifted_interval
#print axioms factors_ge
#print axioms cai_fiber_card_le

end
end Chen39CaiProductStock
