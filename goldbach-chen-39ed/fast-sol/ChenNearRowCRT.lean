import Mathlib.Data.Nat.ChineseRemainder
import ChenNearRightRows
import ChenPowerRows

namespace ChenNearRowCRT

open Finset ChenAllResidueRows
open scoped Classical Function

open private ChenNearRightRows.smallRight ChenNearRightRows.smallLeft ChenNearRightRows.small_table
  ChenNearRightRows.four_congruent from ChenNearRightRows
open private ChenAllResidueRows.strip_dvd ChenAllResidueRows.stripped_small
  ChenAllResidueRows.coprime_of_congruent from ChenAllResidueRows

def largePrimes (z : ℕ) : Finset ℕ := z.primesLE.filter (7 ≤ ·)

def rowModulus (z : ℕ) : ℕ := 150 * ∏ ℓ ∈ largePrimes z, ℓ

/-- In terms of the right residue, these are the possible zeros of the six forms. -/
def forbidden (n ℓ : ℕ) : Finset (ZMod ℓ) := {0, -2, -6, -8, (n : ZMod ℓ), (n : ZMod ℓ) + 2}

def localAllowed (n ℓ : ℕ) : Finset ℕ :=
  (range ℓ).filter (fun b => (b : ZMod ℓ) ∉ forbidden n ℓ)

noncomputable def rightRowsInClass (z n b₀ : ℕ) : Finset ℕ :=
  (range (rowModulus z)).filter fun b => b % 150 = b₀ ∧
    ∀ ℓ ∈ largePrimes z, (b : ZMod ℓ) ∉ forbidden n ℓ

def chosenRight150 (n : ℕ) : ℕ := ChenNearRightRows.smallRight (n % 150)

noncomputable def rightRows (z n : ℕ) : Finset ℕ := rightRowsInClass z n (chosenRight150 n)

private theorem prime_of_large {z ℓ : ℕ} (h : ℓ ∈ largePrimes z) : ℓ.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp h).1).2

private theorem size_of_large {z ℓ : ℕ} (h : ℓ ∈ largePrimes z) : 7 ≤ ℓ := (mem_filter.mp h).2

theorem rowModulus_pos (z : ℕ) : 0 < rowModulus z := by
  exact Nat.mul_pos (by decide) (prod_pos (fun ℓ hℓ => (prime_of_large hℓ).pos))

theorem base_dvd_rowModulus (z : ℕ) : 150 ∣ rowModulus z := dvd_mul_right _ _

theorem rowModulus_le_primorial (z : ℕ) : rowModulus z ≤ 150 * primorial z := by
  unfold rowModulus
  apply Nat.mul_le_mul_left 150
  apply Nat.le_of_dvd (primorial_pos z)
  rw [primorial_eq_prod_primesLE]
  exact prod_dvd_prod_of_subset _ _ id (filter_subset _ _)

private theorem prime_dvd_rowModulus {z ℓ : ℕ} (h : ℓ ∈ largePrimes z) : ℓ ∣ rowModulus z :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem id h) _

theorem forbidden_card_le_six (n ℓ : ℕ) : (forbidden n ℓ).card ≤ 6 := by
  unfold forbidden
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right ((card_insert_le _ _).trans _) 1
  apply Nat.add_le_add_right ((card_insert_le _ _).trans _) 1
  apply Nat.add_le_add_right ((card_insert_le _ _).trans _) 1
  apply Nat.add_le_add_right ((card_insert_le _ _).trans _) 1
  simp

theorem localAllowed_card_lower (n ℓ : ℕ) : ℓ - 6 ≤ (localAllowed n ℓ).card := by
  let bad := (range ℓ).filter (fun b : ℕ => (b : ZMod ℓ) ∈ forbidden n ℓ)
  have hBad : bad.card ≤ (forbidden n ℓ).card := by
    apply card_le_card_of_injOn (fun b : ℕ => (b : ZMod ℓ))
    · intro b hb
      exact (mem_filter.mp hb).2
    · intro a ha b hb he
      exact ((ZMod.natCast_eq_natCast_iff a b ℓ).mp he).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  have hTotal : bad.card + (localAllowed n ℓ).card = ℓ := by
    simpa only [bad, localAllowed, card_range] using
      (card_filter_add_card_filter_not (s := range ℓ) (fun b => (b : ZMod ℓ) ∈ forbidden n ℓ))
  have hSix := forbidden_card_le_six n ℓ
  omega

private theorem coprime_base {ℓ : ℕ} (hp : ℓ.Prime) (hℓ : 7 ≤ ℓ) : (150 : ℕ).Coprime ℓ := by
  have h2 : ℓ.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : ℓ.Coprime 3 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h5 : ℓ.Coprime 5 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  exact (((h2.mul_right h3).mul_right h5).mul_right h5).symm

private theorem base_not_mem (z : ℕ) : 150 ∉ largePrimes z := by
  intro hp
  exact (by decide : ¬ Nat.Prime 150) (prime_of_large hp)

private theorem moduli_pairwise (z : ℕ) : Set.Pairwise (↑(insert 150 (largePrimes z)) : Set ℕ) Nat.Coprime := by
  intro a ha b hb hne
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
  · exact (hne rfl).elim
  · exact coprime_base (prime_of_large hb) (size_of_large hb)
  · exact (coprime_base (prime_of_large ha) (size_of_large ha)).symm
  · exact (prime_of_large ha).coprime_iff_not_dvd.mpr (fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq (prime_of_large ha) (prime_of_large hb)).mp h))

/-- Fixing the mod-150 class costs exactly one choice of its residue. The
remaining product counts distinct residues modulo the common modulus. -/
theorem crt_product_le_rightRowsInClass {z n b₀ : ℕ} (hb₀ : b₀ < 150) :
    (∏ ℓ ∈ largePrimes z, (localAllowed n ℓ).card) ≤ (rightRowsInClass z n b₀).card := by
  let S : Finset ℕ := insert 150 (largePrimes z)
  let A (ℓ : ℕ) : Finset ℕ := if ℓ = 150 then {b₀} else localAllowed n ℓ
  let B : Finset (∀ ℓ ∈ S, ℕ) := S.pi A
  have hNonzero : ∀ ℓ ∈ S, ℓ ≠ 0 := by
    intro ℓ hℓ
    rcases mem_insert.mp hℓ with rfl | h
    · decide
    · exact (prime_of_large h).ne_zero
  have hPair : Set.Pairwise (S : Set ℕ) (Nat.Coprime on id) := moduli_pairwise z
  let payload (u : ∀ ℓ ∈ S, ℕ) (ℓ : ℕ) := if h : ℓ ∈ S then u ℓ h else 0
  let pick (u : ∀ ℓ ∈ S, ℕ) : ℕ := Nat.chineseRemainderOfFinset (payload u) id S hNonzero hPair
  have hSpec (u : ∀ ℓ ∈ S, ℕ) (ℓ : ℕ) (hℓ : ℓ ∈ S) : pick u ≡ u ℓ hℓ [MOD ℓ] := by
    have h := (Nat.chineseRemainderOfFinset (payload u) id S hNonzero hPair).property ℓ hℓ
    simpa only [pick, payload, id, dite_eq_left hℓ] using h
  have hBound (u : ∀ ℓ ∈ S, ℕ) (hu : u ∈ B) (ℓ : ℕ) (hℓ : ℓ ∈ S) : u ℓ hℓ < ℓ := by
    have hMem := mem_pi.mp hu ℓ hℓ
    by_cases he : ℓ = 150
    · subst ℓ
      have heq : u 150 hℓ = b₀ := by simpa only [A, ite_eq_left rfl, mem_singleton] using hMem
      exact heq ▸ hb₀
    · have hIn : u ℓ hℓ ∈ localAllowed n ℓ := by simpa only [A, ite_eq_right he] using hMem
      exact mem_range.mp (mem_filter.mp hIn).1
  have hInj : Set.InjOn pick B := by
    intro u hu v hv hEq
    funext ℓ hℓ
    exact ((hSpec u ℓ hℓ).symm.trans (hEq.symm ▸ hSpec v ℓ hℓ)).eq_of_lt_of_lt
      (hBound u hu ℓ hℓ) (hBound v hv ℓ hℓ)
  have hMap : Set.MapsTo pick B (rightRowsInClass z n b₀) := by
    intro u hu
    have hLt := Nat.chineseRemainderOfFinset_lt_prod (payload u) id hNonzero hPair
    have hPickLt : pick u < rowModulus z := by
      simpa only [id, S, prod_insert (base_not_mem z), rowModulus] using hLt
    have hBase : 150 ∈ S := mem_insert_self _ _
    have hAt : u 150 hBase = b₀ := by
      simpa only [A, ite_eq_left rfl, mem_singleton] using mem_pi.mp hu 150 hBase
    have hBaseVal : pick u % 150 = b₀ :=
      (show pick u % 150 = u 150 hBase % 150 from hSpec u _ hBase).trans
        (by rw [hAt, Nat.mod_eq_of_lt hb₀])
    refine mem_filter.mpr ⟨mem_range.mpr hPickLt, hBaseVal, ?_⟩
    intro ℓ hℓ
    have hℓS : ℓ ∈ S := mem_insert_of_mem hℓ
    have hne : ℓ ≠ 150 := fun h => base_not_mem z (h ▸ hℓ)
    have huLoc : u ℓ hℓS ∈ localAllowed n ℓ := by
      simpa only [A, ite_eq_right hne] using mem_pi.mp hu ℓ hℓS
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hSpec u ℓ hℓS)]
    exact (mem_filter.mp huLoc).2
  calc
    _ = B.card := by
      symm
      rw [show B = S.pi A from rfl, card_pi, show S = insert 150 (largePrimes z) from rfl,
        prod_insert (base_not_mem z), show (A 150).card = 1 by simp [A], one_mul]
      exact prod_congr rfl fun ℓ hℓ => by
        have hne : ℓ ≠ 150 := fun h => base_not_mem z (h ▸ hℓ)
        simp only [A, ite_eq_right hne]
    _ ≤ _ := card_le_card_of_injOn pick hMap hInj

theorem product_le_rightRowsInClass {z n b₀ : ℕ} (hb₀ : b₀ < 150) :
    (∏ ℓ ∈ largePrimes z, (ℓ - 6)) ≤ (rightRowsInClass z n b₀).card :=
  (prod_le_prod fun ℓ _ => localAllowed_card_lower n ℓ).trans (crt_product_le_rightRowsInClass hb₀)

theorem product_le_rightRows (z n : ℕ) : (∏ ℓ ∈ largePrimes z, (ℓ - 6)) ≤ (rightRows z n).card := by
  apply product_le_rightRowsInClass
  unfold chosenRight150 ChenNearRightRows.smallRight
  split <;> decide

private theorem paired_coprime_prime {n a b ℓ : ℕ} (hPrime : ℓ.Prime)
    (hSum : a + b ≡ n [MOD ℓ]) (hb : (b : ZMod ℓ) ∉ forbidden n ℓ) :
    (a * (a + 2) * b * (b + 2)).Coprime ℓ := by
  let : Fact ℓ.Prime := ⟨hPrime⟩
  simp only [forbidden, mem_insert, mem_singleton, not_or] at hb
  obtain ⟨hb0, hb2, _, _, hbn, hbn2⟩ := hb
  have he : (a : ZMod ℓ) + (b : ZMod ℓ) = (n : ZMod ℓ) := by
    simpa only [Nat.cast_add] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hSum
  have ha0 : (a : ZMod ℓ) ≠ 0 := by
    intro h
    exact hbn (by simpa only [h, zero_add] using he)
  have ha2 : (a : ZMod ℓ) + 2 ≠ 0 := by
    intro h
    apply hbn2
    linear_combination he - h
  have hb2' : (b : ZMod ℓ) + 2 ≠ 0 := by
    intro h
    apply hb2
    linear_combination h
  refine (hPrime.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 ha2) hb0) hb2') hz

private theorem coprime_primorial_of_avoids {z t : ℕ} (hSmall : t.Coprime 30)
    (hLarge : ∀ ℓ ∈ largePrimes z, ¬ ℓ ∣ t) : t.Coprime (primorial z) := by
  apply Nat.coprime_of_dvd
  intro ℓ hp ht hz
  by_cases h7 : 7 ≤ ℓ
  · have hLe := hp.dvd_primorial_iff.mp hz
    exact hLarge ℓ (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hLe, hp⟩, h7⟩) ht
  · have h30 : ℓ ∣ 30 := by
      have hlo := hp.two_le
      interval_cases ℓ <;> first | decide | norm_num at hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨ℓ, hp, ht, h30⟩) hSmall

/-- The row can be sent directly to `ChenPowerRows`. Each representation in
that same right class retains both shifted roughness conditions. -/
theorem rightRow_certificate {z n b : ℕ} (hn : n % 6 = 4) (hb : b ∈ rightRows z n) :
    let D := rowModulus z
    let a := (n + D - b) % D
    ChenPowerRows.admissible D n a b ∧ ∀ q : ℕ, q % D = b →
      q % 6 = 5 ∧ (q + 6).Coprime (primorial z) ∧ (stripFive (q + 8)).Coprime (primorial z) := by
  dsimp only
  let D := rowModulus z
  let a := (n + D - b) % D
  let i : Fin 150 := ⟨n % 150, Nat.mod_lt _ (by decide)⟩
  have hi : i.val % 6 = 4 := by dsimp [i]; omega
  obtain ⟨hsum₀, hc₀, hc₆, hr₆, hr₂₅⟩ := ChenNearRightRows.small_table i hi
  let u := ChenNearRightRows.smallLeft i.val
  let v := ChenNearRightRows.smallRight i.val
  have hv : v < 150 := by dsimp [v, ChenNearRightRows.smallRight]; split <;> decide
  obtain ⟨hbRange, hbBase, hbAvoid⟩ := mem_filter.mp hb
  have hblt : b < D := mem_range.mp hbRange
  have hb150 : b ≡ v [MOD 150] := by
    change b % 150 = v % 150
    exact hbBase.trans (Nat.mod_eq_of_lt hv).symm
  have hSum : a + b ≡ n [MOD D] := by
    have h := (Nat.mod_modEq (n + D - b) D).add_right b
    rw [Nat.sub_add_cancel (by omega : b ≤ n + D)] at h
    exact h.trans (Nat.modEq_add_modulus_iff.mpr Nat.ModEq.rfl).symm
  have ha150 : a ≡ u [MOD 150] := hb150.add_right_cancel
    ((hSum.of_dvd (base_dvd_rowModulus z)).trans (show n ≡ u + v [MOD 150] from hsum₀))
  have hPairSmall := ChenAllResidueRows.coprime_of_congruent
    (ChenNearRightRows.four_congruent ha150 hb150) hc₀
  have hPairLarge : (a * (a + 2) * b * (b + 2)).Coprime (∏ ℓ ∈ largePrimes z, ℓ) :=
    Nat.Coprime.prod_right (fun ℓ hℓ => paired_coprime_prime (prime_of_large hℓ)
      (hSum.of_dvd (prime_dvd_rowModulus hℓ)) (hbAvoid ℓ hℓ))
  refine ⟨⟨Nat.mod_lt _ (rowModulus_pos z), hblt, hPairSmall.mul_right hPairLarge, hSum.symm⟩, ?_⟩
  intro q hq
  have hqD : q ≡ b [MOD D] := hq.trans (Nat.mod_eq_of_lt hblt).symm
  have hq150 := (hqD.of_dvd (base_dvd_rowModulus z)).trans hb150
  have hqSix : q % 6 = 5 := (show q % 6 = v % 6 from hq150.of_dvd (by decide)).trans hr₆
  have hq25 : (q + 8) % 25 = (v + 8) % 25 := (hq150.add_right 8).of_dvd (by decide)
  have hSmall6 : (q + 6).Coprime 30 := Nat.Coprime.of_dvd_right (by decide : 30 ∣ 150)
    (ChenAllResidueRows.coprime_of_congruent (hq150.add_right 6) hc₆)
  have hSmall8 := ChenAllResidueRows.stripped_small (t := q + 8) (by omega) (hq25 ▸ hr₂₅)
  have hqAvoid (ℓ : ℕ) (hℓ : ℓ ∈ largePrimes z) : (q : ZMod ℓ) ∉ forbidden n ℓ := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (hqD.of_dvd (prime_dvd_rowModulus hℓ))]
    exact hbAvoid ℓ hℓ
  have hAvoid (ℓ : ℕ) (hℓ : ℓ ∈ largePrimes z) : ¬ ℓ ∣ q + 6 ∧ ¬ ℓ ∣ stripFive (q + 8) := by
    have h := hqAvoid ℓ hℓ
    simp only [forbidden, mem_insert, mem_singleton, not_or] at h
    obtain ⟨_, _, h6, h8, _, _⟩ := h
    constructor
    · intro hd
      apply h6
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      push_cast at hz
      linear_combination hz
    · intro hd
      apply h8
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans (ChenAllResidueRows.strip_dvd (q + 8)))
      push_cast at hz
      linear_combination hz
  exact ⟨hqSix, coprime_primorial_of_avoids hSmall6 (fun ℓ hℓ => (hAvoid ℓ hℓ).1),
    coprime_primorial_of_avoids hSmall8 (fun ℓ hℓ => (hAvoid ℓ hℓ).2)⟩

end ChenNearRowCRT
