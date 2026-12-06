import Chen39CaiProductStock
import Chen39SwitchedPrimeInterval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sigma

/-! The final-prime section of an arbitrary fixed-length labelled tuple.
The mother window, the prime cutoffs, and the empty-section convention are
kept as exact integer quantities. -/

namespace Chen39CaiLastFactor

open Finset Filter Chen39CaiProductStock
open scoped Topology
noncomputable section

def sectionPrimes (P L U lo hi : ℕ) : Finset ℕ :=
  (min hi (U / P)).primesLE \ (max lo (L / P)).primesLE

theorem mem_sectionPrimes {P L U lo hi r : ℕ} (hP : 0 < P) :
    r ∈ sectionPrimes P L U lo hi ↔
      r.Prime ∧ lo < r ∧ r ≤ hi ∧ L < P*r ∧ P*r ≤ U := by
  unfold sectionPrimes
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, le_min_iff]
  constructor
  · rintro ⟨⟨⟨hHi,hU⟩, hp⟩, hNot⟩
    have hLo : max lo (L / P) < r := lt_of_not_ge (fun h => hNot ⟨h,hp⟩)
    obtain ⟨hlo,hL⟩ := max_lt_iff.mp hLo
    refine ⟨hp,hlo,hHi,?_,?_⟩
    · simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hP).mp hL
    · simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hP).mp hU
  · rintro ⟨hp,hlo,hHi,hL,hU⟩
    have hR : L / P < r := (Nat.div_lt_iff_lt_mul hP).mpr (by simpa only [Nat.mul_comm] using hL)
    refine ⟨⟨⟨hHi,(Nat.le_div_iff_mul_le hP).mpr (by simpa only [Nat.mul_comm] using hU)⟩,hp⟩,?_⟩
    exact fun hn => (max_lt_iff.mpr ⟨hlo,hR⟩).not_ge hn.1

private theorem primes_sdiff_card (a b : ℕ) :
    (b.primesLE \ a.primesLE).card = b.primeCounting - a.primeCounting := by
  have hSub (h : a ≤ b) : a.primesLE ⊆ b.primesLE := by
    intro p hp
    obtain ⟨hpA,hpPrime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpA.trans h,hpPrime⟩
  rcases le_total a b with hab | hba
  · rw [card_sdiff_of_subset (hSub hab), Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  · have hs : b.primesLE ⊆ a.primesLE := by
      intro p hp
      obtain ⟨hpB,hpPrime⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpB.trans hba,hpPrime⟩
    rw [sdiff_eq_empty_iff_subset.mpr hs, card_empty,
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting hba)]

theorem card_sectionPrimes (P L U lo hi : ℕ) :
    (sectionPrimes P L U lo hi).card =
      (min hi (U / P)).primeCounting - (max lo (L / P)).primeCounting :=
  primes_sdiff_card .. 

private def snocEmbedding (k : ℕ) : (Σ _p : Fin k → ℕ, ℕ) ↪ (Fin (k+1) → ℕ) where
  toFun t := Fin.snoc t.1 t.2
  inj' := by
    rintro ⟨p,r⟩ ⟨s,t⟩ he
    change Fin.snoc (α := fun _ : Fin (k+1) => ℕ) p r = Fin.snoc s t at he
    have hp : p = s := by simpa only [Fin.init_snoc] using congrArg Fin.init he
    have hr : r = t := by simpa only [Fin.snoc_last] using congrFun he (Fin.last k)
    subst s
    subst t
    rfl

private theorem product_snoc {k : ℕ} (p : Fin k → ℕ) (r : ℕ) :
    product (Fin.snoc p r) = product p * r := by
  rw [product, Fin.prod_univ_castSucc, Fin.snoc_last]
  simp only [Fin.snoc_castSucc, product]

/-- Append a prime to each prefix, keeping its own final coordinate range. -/
def sectionedStock {k : ℕ} (A : Finset (Fin k → ℕ)) (L U : ℕ)
    (lo hi : (Fin k → ℕ) → ℕ) : Finset (Fin (k+1) → ℕ) :=
  (A.sigma (fun p => sectionPrimes (product p) L U (lo p) (hi p))).map (snocEmbedding k)

theorem mem_sectionedStock {k L U : ℕ} {A : Finset (Fin k → ℕ)} {lo hi : (Fin k → ℕ) → ℕ}
    (hA : ∀ p ∈ A, 0 < product p) {t : Fin (k+1) → ℕ} :
    t ∈ sectionedStock A L U lo hi ↔
      let p := Fin.init t
      let r := t (Fin.last k)
      p ∈ A ∧ r.Prime ∧ lo p < r ∧ r ≤ hi p ∧ L < product t ∧ product t ≤ U := by
  unfold sectionedStock
  constructor
  · intro ht
    obtain ⟨⟨p,r⟩, hs, he⟩ := mem_map.mp ht
    change Fin.snoc p r = t at he
    subst t
    obtain ⟨hp,hr⟩ := mem_sigma.mp hs
    obtain ⟨hPrime,hlo,hhi,hL,hU⟩ := (mem_sectionPrimes (hA p hp)).mp hr
    simpa only [Fin.init_snoc, Fin.snoc_last, product_snoc] using
      (show p ∈ A ∧ r.Prime ∧ lo p < r ∧ r ≤ hi p ∧
        L < product p * r ∧ product p * r ≤ U from ⟨hp,hPrime,hlo,hhi,hL,hU⟩)
  · intro ht
    dsimp only at ht
    obtain ⟨hp,hPrime,hlo,hhi,hL,hU⟩ := ht
    have hProduct : product (Fin.init t) * t (Fin.last k) = product t := by
      rw [← product_snoc, Fin.snoc_init_self]
    refine mem_map.mpr ⟨⟨Fin.init t,t (Fin.last k)⟩, mem_sigma.mpr ⟨hp,?_⟩, Fin.snoc_init_self t⟩
    exact (mem_sectionPrimes (hA _ hp)).mpr ⟨hPrime,hlo,hhi,
      by simpa only [hProduct] using hL,by simpa only [hProduct] using hU⟩

theorem card_sectionedStock {k : ℕ} (A : Finset (Fin k → ℕ)) (L U : ℕ)
    (lo hi : (Fin k → ℕ) → ℕ) :
    (sectionedStock A L U lo hi).card =
      ∑ p ∈ A, ((min (hi p) (U / product p)).primeCounting -
        (max (lo p) (L / product p)).primeCounting) := by
  simp only [sectionedStock, card_map, card_sigma, card_sectionPrimes]

/-- Disjoint boxes can all lose their last coordinate restrictions for the
upper mass only after they have been joined over their common prefixes. -/
theorem disjoint_boxes_card_le_unclipped {ι : Type*} {k L U : ℕ}
    (I : Finset ι) (T : ι → Finset (Fin (k+1) → ℕ)) (A : Finset (Fin k → ℕ))
    (hA : ∀ p ∈ A, 0 < product p)
    (hDisj : (I : Set ι).PairwiseDisjoint T)
    (hMem : ∀ i ∈ I, ∀ t ∈ T i, Fin.init t ∈ A ∧ (t (Fin.last k)).Prime ∧
      L < product t ∧ product t ≤ U) :
    (∑ i ∈ I, (T i).card) ≤ ∑ p ∈ A, ((U / product p).primeCounting -
      (L / product p).primeCounting) := by
  classical
  have hSub : I.biUnion T ⊆ sectionedStock A L U (fun _ => 0) (fun _ => U) := by
    intro t ht
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
    obtain ⟨hp,hr,hL,hU⟩ := hMem i hi t ht
    have hProduct : product (Fin.init t) * t (Fin.last k) = product t := by
      rw [← product_snoc, Fin.snoc_init_self]
    have hLast : t (Fin.last k) ≤ U := calc
      _ = 1 * t (Fin.last k) := (one_mul _).symm
      _ ≤ product (Fin.init t) * t (Fin.last k) := Nat.mul_le_mul_right _ (hA _ hp)
      _ = product t := hProduct
      _ ≤ U := hU
    exact (mem_sectionedStock hA).mpr ⟨hp,hr,hr.pos,hLast,hL,hU⟩
  rw [← card_biUnion hDisj]
  exact (card_le_card hSub).trans_eq (by
    rw [card_sectionedStock]
    apply sum_congr rfl
    intro p _
    rw [max_eq_right (Nat.zero_le _), min_eq_right (Nat.div_le_self U _)])

def lower (X j : ℕ) : ℕ := 5*X/6+j
def upper (X j : ℕ) : ℕ := 7*X/8+j

theorem card_unclipped_eq_pi (P X j : ℕ) :
    ((sectionPrimes P (lower X j) (upper X j) 0 (upper X j)).card : ℝ) =
      Chen39SwitchedPrimeInterval.pi ((upper X j : ℝ)/P) -
      Chen39SwitchedPrimeInterval.pi ((lower X j : ℝ)/P) := by
  have hLU : lower X j ≤ upper X j := by unfold lower upper; omega
  have hP := Nat.div_le_div_right (c:=P) hLU
  rw [card_sectionPrimes, max_eq_right (Nat.zero_le _),
    min_eq_right (Nat.div_le_self _ _), Nat.cast_sub (Nat.monotone_primeCounting hP)]
  simp only [Chen39SwitchedPrimeInterval.pi, Nat.floor_div_natCast, Nat.floor_natCast]

set_option maxHeartbeats 600000 in
/-- A uniform PNT for the literal Cai mother windows. It applies to the
product of any number of prefix factors once the last scale grows. -/
theorem last_prime_at_cai_endpoints {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ P j : ℕ, 0 < P → j ≤ 6 → (X : ℝ)^σ ≤ (X : ℝ)/P →
      |(Chen39SwitchedPrimeInterval.pi ((upper X j : ℝ)/P) -
        Chen39SwitchedPrimeInterval.pi ((lower X j : ℝ)/P)) *
        Real.log ((X : ℝ)/P)/((X : ℝ)/P) - 1/24| ≤ ε := by
  let δ := min (ε/8) (1/100)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ ε/8 := min_le_left _ _
  have hδ₂ : δ ≤ 1/100 := min_le_right _ _
  have hUp := Chen39SwitchedPrimeInterval.interval_limit
    (a:=5/6-δ) (b:=7/8+δ) (by linarith) (by linarith)
  have hLo := Chen39SwitchedPrimeInterval.interval_limit
    (a:=5/6+δ) (b:=7/8-δ) (by linarith) (by linarith)
  obtain ⟨B₁,h₁⟩ := eventually_atTop.mp (hUp.eventually_lt_const
    (show (7/8+δ)-(5/6-δ) < 1/24+ε by linarith))
  obtain ⟨B₂,h₂⟩ := eventually_atTop.mp (hLo.eventually_const_lt
    (show 1/24-ε < (7/8-δ)-(5/6+δ) by linarith))
  have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hGrow := (tendsto_rpow_atTop hσ).comp hCast
  filter_upwards [hCast.eventually_ge_atTop (6/δ),
    hGrow.eventually_ge_atTop (max 2 (max B₁ B₂))] with X hX hGrow P j hP hj hPre
  let y := (X : ℝ)/P
  have hy : max 2 (max B₁ B₂) ≤ y := hGrow.trans hPre
  have hy₂ : 2 ≤ y := (le_max_left ..).trans hy
  have hy₀ : 0 < y := by linarith only [hy₂]
  have hLog : 0 < Real.log y := Real.log_pos (by linarith only [hy₂])
  have hErr : (6 : ℝ) ≤ δ*X := by
    simpa only [mul_comm (X:ℝ) δ] using (div_le_iff₀ hδ).mp hX
  have hLlo : (5/6-δ)*(X:ℝ) ≤ (lower X j : ℝ) := by
    have h : (5 : ℝ)*X ≤ 6*(lower X j : ℝ)+6 := by
      exact_mod_cast (show 5*X ≤ 6*lower X j+6 by unfold lower; omega)
    linarith only [h,hErr]
  have hLhi : (lower X j : ℝ) ≤ (5/6+δ)*(X:ℝ) := by
    have h : (6 : ℝ)*(lower X j : ℝ) ≤ 5*(X:ℝ)+36 := by
      exact_mod_cast (show 6*lower X j ≤ 5*X+36 by unfold lower; omega)
    linarith only [h,hErr]
  have hUlo : (7/8-δ)*(X:ℝ) ≤ (upper X j : ℝ) := by
    have h : (7 : ℝ)*X ≤ 8*(upper X j : ℝ)+8 := by
      exact_mod_cast (show 7*X ≤ 8*upper X j+8 by unfold upper; omega)
    linarith only [h,hErr]
  have hUhi : (upper X j : ℝ) ≤ (7/8+δ)*(X:ℝ) := by
    have h : (8 : ℝ)*(upper X j : ℝ) ≤ 7*(X:ℝ)+48 := by
      exact_mod_cast (show 8*upper X j ≤ 7*X+48 by unfold upper; omega)
    linarith only [h,hErr]
  have hMono : Monotone Chen39SwitchedPrimeInterval.pi := fun _ _ h =>
    Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))
  have hLower (a : ℝ) (u : ℕ) (h : a*(X:ℝ) ≤ u) : a*y ≤ (u:ℝ)/P := by
    rw [show a*y = (a*X)/P by dsimp [y]; ring]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg P)
  have hUpper (u : ℕ) (a : ℝ) (h : (u:ℝ) ≤ a*X) : (u:ℝ)/P ≤ a*y := by
    rw [show a*y = (a*X)/P by dsimp [y]; ring]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg P)
  have hi₀ := sub_le_sub (hMono (hUpper _ _ hUhi)) (hMono (hLower _ _ hLlo))
  have lo₀ := sub_le_sub (hMono (hLower _ _ hUlo)) (hMono (hUpper _ _ hLhi))
  have hi₁ := h₁ y ((le_max_left B₁ B₂).trans ((le_max_right 2 (max B₁ B₂)).trans hy))
  have lo₁ := h₂ y ((le_max_right B₁ B₂).trans ((le_max_right 2 (max B₁ B₂)).trans hy))
  have hi := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi₀ hLog.le) hy₀.le).trans hi₁.le
  have lo := lo₁.le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lo₀ hLog.le) hy₀.le)
  change |(Chen39SwitchedPrimeInterval.pi ((upper X j : ℝ)/P) -
    Chen39SwitchedPrimeInterval.pi ((lower X j : ℝ)/P))*Real.log y/y - 1/24| ≤ ε
  exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩

theorem unclipped_card_at_cai_endpoints {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ P j : ℕ, 0 < P → j ≤ 6 → (X : ℝ)^σ ≤ (X : ℝ)/P →
      |((sectionPrimes P (lower X j) (upper X j) 0 (upper X j)).card : ℝ) *
        Real.log ((X : ℝ)/P)/((X : ℝ)/P) - 1/24| ≤ ε := by
  simpa only [card_unclipped_eq_pi] using last_prime_at_cai_endpoints hσ hε

#print axioms mem_sectionedStock
#print axioms card_sectionedStock
#print axioms disjoint_boxes_card_le_unclipped
#print axioms last_prime_at_cai_endpoints
#print axioms unclipped_card_at_cai_endpoints

end
end Chen39CaiLastFactor

