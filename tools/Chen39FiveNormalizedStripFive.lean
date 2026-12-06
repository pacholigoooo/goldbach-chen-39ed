import Chen39FiveNormalizedOriginal
import QuantRowsToJoint39Squarefree

/-! The two forced factors of five in the second residue branch. -/
namespace Chen39FiveNormalizedStripFive

open Finset ChenSquareSample ChenSquareSample.ChenMinor
open Chen39FiveNormalized Chen39FiveNormalizedMask Chen39FiveNormalizedOriginal
open scoped Classical

def leftCofactor (T q : ℕ) : ℕ := (T-q+2)/5
def rightCofactor (q : ℕ) : ℕ := (q+2)/5

def strippedProduct (T q : ℕ) : ℕ :=
  ((T-q)*leftCofactor T q)*((q*rightCofactor q)*((q+6)*(q+8)))

theorem member_coordinates {X T q : ℕ} {γ : ℝ} (hq : q ∈ originalRight X T γ) :
    let v := leftCofactor T q
    let u := rightCofactor q
    q ≤ T ∧ IsChen v ∧ IsChen u ∧ v+u = normalizedTarget T ∧
      T-q = restored v ∧ q = restored u ∧
      branchClean false (powerFloor X γ) v ∧ branchClean true (powerFloor X γ) u := by
  intro v u
  obtain ⟨_,hQ,_,_,_,hP₂,hQ₂,hCv,hCu,hL,hR⟩ := mem_filter.mp hq
  change T-q+2 = 5*v at hP₂
  change q+2 = 5*u at hQ₂
  exact ⟨hQ,hCv,hCu,by unfold normalizedTarget; omega,by unfold restored; omega,
    by unfold restored; omega,hL,hR⟩

theorem raw_is_25_times_stripped {X T q : ℕ} {γ : ℝ} (hq : q ∈ originalRight X T γ) :
    ChenNearRightProductSquarefree.fullProduct T q = 25*strippedProduct T q := by
  obtain ⟨_,_,_,_,_,hP₂,hQ₂,_,_,_,_⟩ := mem_filter.mp hq
  change T-q+2 = 5*leftCofactor T q at hP₂
  change q+2 = 5*rightCofactor q at hQ₂
  rw [ChenNearRightProductSquarefree.fullProduct,strippedProduct,hP₂,hQ₂]
  ring

theorem twentyfive_dvd_adjacent_product {X T q : ℕ} {γ : ℝ} (hq : q ∈ originalRight X T γ) :
    25 ∣ (T-q+2)*(q+2) := by
  obtain ⟨_,_,_,_,_,hP₂,hQ₂,_,_,_,_⟩ := mem_filter.mp hq
  change T-q+2 = 5*leftCofactor T q at hP₂
  change q+2 = 5*rightCofactor q at hQ₂
  refine ⟨leftCofactor T q*rightCofactor q,?_⟩
  rw [hP₂,hQ₂]
  ring

theorem disjoint_old_squarefree {X T : ℕ} {γ δ : ℝ} :
    Disjoint (originalRight X T γ) (QuantRowsToJoint39Squarefree.squarefreeFixedPowerRight X T δ) := by
  apply Finset.disjoint_left.mpr
  intro q hq hOld
  have hSq := (mem_filter.mp hOld).2
  apply (Nat.squarefree_iff_prime_squarefree.mp hSq 5 (by decide))
  refine ⟨strippedProduct T q,?_⟩
  rw [raw_is_25_times_stripped hq]

/-- After stripping one five from each adjacent shift, squarefreeness of
the remaining product gives squarefreeness of each of the six raw forms. -/
theorem individual_squarefree {X T q : ℕ} {γ : ℝ} (hCut : 5 ≤ powerFloor X γ)
    (hq : q ∈ originalRight X T γ) (hSF : Squarefree (strippedProduct T q)) :
    Squarefree (T-q) ∧ Squarefree (T-q+2) ∧ Squarefree q ∧ Squarefree (q+2) ∧
      Squarefree (q+6) ∧ Squarefree (q+8) := by
  obtain ⟨_,_,_,_,_,hP₂,hQ₂,hCv,hCu,hL,hR⟩ := mem_filter.mp hq
  change T-q+2 = 5*leftCofactor T q at hP₂
  change q+2 = 5*rightCofactor q at hQ₂
  have hp5 : Nat.Prime 5 := by decide
  have hPrime := Nat.mem_primesLE.mpr ⟨hCut,hp5⟩
  have hPL : ¬5 ∣ leftCofactor T q := (hL 5 hPrime).1
  have hPR : ¬5 ∣ rightCofactor q := (hR 5 hPrime).1
  have hPshift : Squarefree (T-q+2) := hP₂.symm ▸ Nat.squarefree_mul_iff.mpr
    ⟨hp5.coprime_iff_not_dvd.mpr hPL,hp5.squarefree,hCv.1.squarefree⟩
  have hQshift : Squarefree (q+2) := hQ₂.symm ▸ Nat.squarefree_mul_iff.mpr
    ⟨hp5.coprime_iff_not_dvd.mpr hPR,hp5.squarefree,hCu.1.squarefree⟩
  obtain ⟨_,hPN,hRight⟩ := Nat.squarefree_mul_iff.mp hSF
  obtain ⟨_,hQN,hRemainder⟩ := Nat.squarefree_mul_iff.mp hRight
  exact ⟨(Nat.squarefree_mul_iff.mp hPN).2.1,hPshift,(Nat.squarefree_mul_iff.mp hQN).2.1,hQshift,
    (Nat.squarefree_mul_iff.mp hRemainder).2.1,(Nat.squarefree_mul_iff.mp hRemainder).2.2⟩

#print axioms member_coordinates
#print axioms raw_is_25_times_stripped
#print axioms disjoint_old_squarefree
#print axioms individual_squarefree

end Chen39FiveNormalizedStripFive
