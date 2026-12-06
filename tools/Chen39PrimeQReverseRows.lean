import Chen39TripleBVReverseSieve

/-! The reverse stock with an arbitrary reduced wheel class and one high root.
The ordinary group's conductor estimates are unchanged. -/

namespace Chen39PrimeQReverseRows

open Finset Filter OAI.LargePrimeGaps
open Chen39TripleSwitch (lowerShift upperShift)
open Chen39TripleSwitchBV
open Chen39TripleBVCompression Chen39TripleBVAssembly
open Chen39TripleBVSecondMoment Chen39TripleBVStockChange
open scoped Classical Topology
noncomputable section

open private Chen39TripleBVCompression.blockModulus_pos
  Chen39TripleBVCompression.block_dvd
  Chen39TripleBVCompression.block_coprime
  Chen39TripleBVCompression.mem_blockResidues_mod
  Chen39TripleBVCompression.crtImage
  Chen39TripleBVCompression.mem_crtImage
  Chen39TripleBVCompression.card_crtImage
  Chen39TripleBVCompression.smallResidues_lt
  Chen39TripleBVCompression.smallResidues_ne_zero
  Chen39TripleBVCompression.wheel_coprime
  Chen39TripleBVCompression.residues_coprime
  Chen39TripleBVCompression.small_row_recovered from Chen39TripleBVCompression

open Chen39TripleBVCompression in
/-- The two independent squarefree blocks retain their original modulus;
only the wheel and the upper block's reduced root may change. -/
def condition (n b : ℕ) (root : ℕ → ℕ) (R : SieveRow) (t : ℕ) : Prop :=
  t%1050=b ∧
    (∀ p ∈ R.1, t%p ∈ smallResidues n p) ∧
    (∀ p ∈ R.2, t%p=root p)

def classes (n b : ℕ) (root : ℕ → ℕ) (R : SieveRow) : Finset ℕ :=
  (range (rowModulus R)).filter (condition n b root R)

private theorem rowModulus_pos {w : ℕ} {R : SieveRow} (h : rowSupported w R) :
    0 < rowModulus R :=
  Nat.mul_pos
    (Nat.mul_pos (by decide) (Chen39TripleBVCompression.blockModulus_pos
      (fun p hp => (h.1 p hp).1)))
    (Chen39TripleBVCompression.blockModulus_pos (fun p hp => (h.2 p hp).1))

theorem mem_classes_mod {n b w t : ℕ} {root : ℕ → ℕ} {R : SieveRow}
    (h : rowSupported w R) :
    t % rowModulus R ∈ classes n b root R ↔ condition n b root R t := by
  have hBase : 1050 ∣ rowModulus R := (dvd_mul_right 1050 _).trans (dvd_mul_right _ _)
  have hA : ∀ p ∈ R.1, p ∣ rowModulus R := fun p hp =>
    (Chen39TripleBVCompression.block_dvd hp).trans
      ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have hB : ∀ p ∈ R.2, p ∣ rowModulus R := fun p hp =>
    (Chen39TripleBVCompression.block_dvd hp).trans (dvd_mul_left _ _)
  simp only [classes, mem_filter, mem_range, Nat.mod_lt t (rowModulus_pos h), true_and,
    condition, Nat.mod_mod_of_dvd t hBase]
  exact and_congr Iff.rfl (and_congr
    (forall_congr' fun p => forall_congr' fun hp => by rw [Nat.mod_mod_of_dvd t (hA p hp)])
    (forall_congr' fun p => forall_congr' fun hp => by rw [Nat.mod_mod_of_dvd t (hB p hp)]))

theorem classes_coprime {n b w a : ℕ} {root : ℕ → ℕ} {R : SieveRow}
    (h : rowSupported w R) (hb : b.Coprime 1050)
    (hroot : ∀ p ∈ R.2, root p ≠ 0) (ha : a ∈ classes n b root R) :
    a.Coprime (rowModulus R) := by
  obtain ⟨hB,hS,hT⟩ := (mem_filter.mp ha).2
  have hBase : a.Coprime 1050 := by
    apply (ZMod.coprime_mod_iff_coprime a 1050).mp
    rwa [hB]
  have hLow : a.Coprime (blockModulus R.1) :=
    Chen39TripleBVCompression.residues_coprime (fun p hp => (h.1 p hp).1) hS
      (fun _ _ _ => Chen39TripleBVCompression.smallResidues_ne_zero)
  have hHigh : a.Coprime (blockModulus R.2) := by
    apply Chen39TripleBVCompression.residues_coprime (roots := fun p => {root p})
      (fun p hp => (h.2 p hp).1)
    · exact fun p hp => mem_singleton.mpr (hT p hp)
    · intro p hp r hr
      rw [mem_singleton.mp hr]
      exact hroot p hp
  exact (hBase.mul_right hLow).mul_right hHigh

theorem classes_card {n b w : ℕ} {root : ℕ → ℕ} {R : SieveRow}
    (h : rowSupported w R) (hb : b < 1050) (hroot : ∀ p ∈ R.2, root p < p) :
    (classes n b root R).card = ∏ p ∈ R.1, (smallResidues n p).card := by
  let A := blockResidues R.1 (smallResidues n)
  let ρ : ℕ → Finset ℕ := fun p => {root p}
  let B := blockResidues R.2 ρ
  have hR1 : ∀ p ∈ R.1, p.Prime := fun p hp => (h.1 p hp).1
  have hR2 : ∀ p ∈ R.2, p.Prime := fun p hp => (h.2 p hp).1
  have h0 : ∀ a ∈ ({b} : Finset ℕ), a < 1050 := fun a ha => (mem_singleton.mp ha).symm ▸ hb
  have hA : ∀ a ∈ A, a < blockModulus R.1 := fun _ ha => mem_range.mp (mem_filter.mp ha).1
  have hB : ∀ a ∈ B, a < blockModulus R.2 := fun _ ha => mem_range.mp (mem_filter.mp ha).1
  have hC₁ : (1050 : ℕ).Coprime (blockModulus R.1) := Nat.coprime_prod_right_iff.mpr
    (fun p hp => Chen39TripleBVCompression.wheel_coprime (h.1 p hp).1 (h.1 p hp).2.1)
  have hC₂ : (1050 : ℕ).Coprime (blockModulus R.2) := Nat.coprime_prod_right_iff.mpr
    (fun p hp => Chen39TripleBVCompression.wheel_coprime (h.2 p hp).1 (h.2 p hp).2.1)
  have hD : Disjoint R.1 R.2 := disjoint_left.mpr fun p h₁ h₂ =>
    (not_lt_of_ge (h.1 p h₁).2.2) (h.2 p h₂).2.2
  have hC := hC₂.mul_left (Chen39TripleBVCompression.block_coprime hR1 hR2 hD)
  have hP1 := Chen39TripleBVCompression.blockModulus_pos hR1
  have hP2 := Chen39TripleBVCompression.blockModulus_pos hR2
  have hCpos : 0 < 1050 * blockModulus R.1 := Nat.mul_pos (by decide) hP1
  let C := Chen39TripleBVCompression.crtImage hC₁ {b} A
  have hCbound : ∀ c ∈ C, c < 1050 * blockModulus R.1 := fun _ hc =>
    ((Chen39TripleBVCompression.mem_crtImage hC₁ (by decide) hP1 h0 hA).mp hc).1
  have hEq : classes n b root R = Chen39TripleBVCompression.crtImage hC C B := by
    ext a
    rw [Chen39TripleBVCompression.mem_crtImage hC hCpos hP2 hCbound hB,
      Chen39TripleBVCompression.mem_crtImage hC₁ (by decide : 0 < 1050) hP1 h0 hA,
      Chen39TripleBVCompression.mem_blockResidues_mod hR2,
      Nat.mod_mod_of_dvd a (dvd_mul_right 1050 (blockModulus R.1)),
      Nat.mod_mod_of_dvd a (dvd_mul_left (blockModulus R.1) 1050),
      Chen39TripleBVCompression.mem_blockResidues_mod hR1]
    simp only [classes, mem_filter, mem_range, condition, rowModulus, mem_singleton,
      ρ, Nat.mod_lt a hCpos, true_and]
    tauto
  rw [hEq, Chen39TripleBVCompression.card_crtImage hC hCbound hB]
  change (Chen39TripleBVCompression.crtImage hC₁ {b} A).card * B.card = _
  rw [Chen39TripleBVCompression.card_crtImage hC₁ h0 hA, card_singleton, one_mul]
  change (blockResidues R.1 (smallResidues n)).card * (blockResidues R.2 ρ).card = _
  rw [card_blockResidues (smallResidues n) hR1
      (fun p hp _ => Chen39TripleBVCompression.smallResidues_lt (hR1 p hp)),
    card_blockResidues ρ hR2]
  · simp [ρ]
  · intro p hp r hr
    rw [show r=root p from mem_singleton.mp hr]
    exact hroot p hp

theorem class_mass_partition {n b w : ℕ} {root : ℕ → ℕ} {R : SieveRow}
    (h : rowSupported w R) (I : Finset ℕ) (stock : ℕ → ℝ) :
    (∑ t ∈ I with condition n b root R t, stock t) =
      ∑ a ∈ classes n b root R, classMass I stock (rowModulus R) a := by
  simp only [classMass, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← mem_classes_mod (t := t) h]
  simp

theorem abs_weighted_classes_le {n b w : ℕ} {root : ℕ → ℕ} (hb : b < 1050)
    (hbUnit : b.Coprime 1050) (Rows : Finset SieveRow)
    (hRows : ∀ R ∈ Rows, rowSupported w R)
    (hroot : ∀ R ∈ Rows, ∀ p ∈ R.2, root p < p ∧ root p ≠ 0)
    (coeff : SieveRow → ℝ) (hCoeff : ∀ R ∈ Rows, |coeff R| ≤ 1)
    (error : ℕ → ℕ → ℝ) (E : ℕ → ℝ)
    (hE : ∀ q ∈ Rows.image rowModulus, 0 ≤ E q)
    (hError : ∀ q ∈ Rows.image rowModulus, ∀ a < q, a.Coprime q → |error q a| ≤ E q) :
    |∑ R ∈ Rows, coeff R * ∑ x ∈ classes n b root R, error (rowModulus R) x| ≤
      ∑ q ∈ Rows.image rowModulus, (5:ℝ)^smallFactorCount w q * E q := by
  rw [← row_sum_consolidated Rows hRows]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R hR => ?_)
  rw [abs_mul]
  have hi := mem_image_of_mem rowModulus hR
  calc
    _ ≤ |∑ a ∈ classes n b root R, error (rowModulus R) a| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hCoeff R hR) (abs_nonneg _)
    _ ≤ ∑ a ∈ classes n b root R, |error (rowModulus R) a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ classes n b root R, E (rowModulus R) := by
      apply sum_le_sum
      intro a ha
      exact hError _ hi a (mem_range.mp (mem_filter.mp ha).1)
        (classes_coprime (hRows R hR) hbUnit (fun p hp => (hroot R hR p hp).2) ha)
    _ = ((classes n b root R).card : ℝ) * E (rowModulus R) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have hcard : (classes n b root R).card = (rowResidues n R).card := by
        rw [classes_card (hRows R hR) hb (fun p hp => (hroot R hR p hp).1),
          rowResidues_card (hRows R hR)]
      have hd : smallFactorCount w (rowModulus R) = R.1.card :=
        congrArg Finset.card (Chen39TripleBVCompression.small_row_recovered (hRows R hR))
      rw [hcard, hd]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast rowResidues_card_le (hRows R hR)) (hE _ hi)

def remFull (X Z Y n b : ℕ) (root : ℕ → ℕ) (R : SieveRow) : ℝ :=
  (∑ t ∈ Ioc (lowerShift X) (upperShift X) with condition n b root R t,
    switchStockWeight X Z Y t) -
    (classes n b root R).card * (fullStock X Z Y / (rowModulus R).totient)

theorem remFull_eq {X Z Y n b w : ℕ} {root : ℕ → ℕ} {R : SieveRow}
    (h : rowSupported w R) (hb : b < 1050) (hroot : ∀ p ∈ R.2, root p < p) :
    remFull X Z Y n b root R =
      (∑ a ∈ classes n b root R, switchError X Z Y (rowModulus R) a) -
        centerCorrection X Z Y n R := by
  let I := Ioc (lowerShift X) (upperShift X)
  let q := rowModulus R
  have hcard : (classes n b root R).card = (rowResidues n R).card := by
    rw [classes_card h hb hroot, rowResidues_card h]
  have hClass (a : ℕ) (ha : a ∈ classes n b root R) :
      classMass I (switchStockWeight X Z Y) q a =
        windowMass (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X)
          (lowerShift X) (upperShift X) (fun t => t ≡ a [MOD q]) / 2 := by
    have hlt : a < q := mem_range.mp (mem_filter.mp ha).1
    unfold classMass
    change (∑ t ∈ I with t % q = a, switchStockWeight X Z Y t) = _
    have hFilt : I.filter (fun t => t % q = a) = I.filter (fun t => t ≡ a [MOD q]) := by
      ext t
      simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hlt]
    rw [hFilt]
    exact switch_stock_filter_eq_mass X Z Y _
  have hCoprime : coprimeStock X Z Y q =
      windowMass (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X)
        (lowerShift X) (upperShift X) (fun t => t.Coprime q) / 2 :=
    switch_stock_filter_eq_mass X Z Y _
  unfold remFull
  rw [class_mass_partition h]
  have hPair := sum_congr (s₁ := classes n b root R) rfl hClass
  change (∑ a ∈ classes n b root R, classMass I (switchStockWeight X Z Y) q a) - _ = _
  rw [hPair]
  simp_rw [switchError, centeredError, sub_div]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard]
  unfold centerCorrection stockDefect
  dsimp only [q] at hCoprime ⊢
  rw [hCoprime]
  ring

#print axioms classes_card
#print axioms abs_weighted_classes_le
#print axioms remFull_eq

end
end Chen39PrimeQReverseRows
