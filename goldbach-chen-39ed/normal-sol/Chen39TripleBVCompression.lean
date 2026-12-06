import Chen39TripleSwitchSeven

/-! Finite CRT, remainder, and coprime-stock identities for the reverse sieve. -/

namespace Chen39TripleBVCompression

open Finset Chen39TripleSwitch
open scoped Classical

def blockModulus (P : Finset ℕ) : ℕ := ∏ l ∈ P, l

noncomputable def blockResidues (P : Finset ℕ) (roots : ℕ → Finset ℕ) : Finset ℕ :=
  (range (blockModulus P)).filter (fun a => ∀ l ∈ P, a % l ∈ roots l)

private theorem blockModulus_pos {P : Finset ℕ} (hP : ∀ l ∈ P, l.Prime) :
    0 < blockModulus P :=
  Finset.prod_pos (fun l hl => (hP l hl).pos)

private theorem block_dvd {P : Finset ℕ} {l : ℕ} (hl : l ∈ P) : l ∣ blockModulus P :=
  Finset.dvd_prod_of_mem id hl

private theorem block_coprime {P Q : Finset ℕ} (hP : ∀ l ∈ P, l.Prime)
    (hQ : ∀ l ∈ Q, l.Prime) (hPQ : Disjoint P Q) :
    (blockModulus P).Coprime (blockModulus Q) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro l hl
  apply Nat.coprime_prod_right_iff.mpr
  intro k hk
  exact (hP l hl).coprime_iff_not_dvd.mpr (fun h =>
    Finset.disjoint_left.mp hPQ hl ((Nat.prime_dvd_prime_iff_eq (hP l hl) (hQ k hk)).mp h ▸ hk))

private theorem mem_blockResidues_mod {P : Finset ℕ} {roots : ℕ → Finset ℕ} {t : ℕ}
    (hP : ∀ p ∈ P, p.Prime) :
    t % blockModulus P ∈ blockResidues P roots ↔ ∀ l ∈ P, t % l ∈ roots l := by
  simp only [blockResidues, mem_filter, mem_range, Nat.mod_lt t (blockModulus_pos hP), true_and]
  exact forall_congr' (fun l => forall_congr' (fun hl => by rw [Nat.mod_mod_of_dvd t (block_dvd hl)]))

private def crtImage {m n : ℕ} (h : m.Coprime n) (A B : Finset ℕ) : Finset ℕ :=
  (A ×ˢ B).image (fun a => (Nat.chineseRemainder h a.1 a.2 : ℕ))

private theorem mem_crtImage {m n a : ℕ} (h : m.Coprime n) (hm : 0 < m) (hn : 0 < n)
    {A B : Finset ℕ} (hA : ∀ a ∈ A, a < m) (hB : ∀ b ∈ B, b < n) :
    a ∈ crtImage h A B ↔ a < m * n ∧ a % m ∈ A ∧ a % n ∈ B := by
  constructor
  · intro ha
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp ha
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    have hU : (Nat.chineseRemainder h u v : ℕ) % m = u % m :=
      (Nat.chineseRemainder h u v).property.1
    have hV : (Nat.chineseRemainder h u v : ℕ) % n = v % n :=
      (Nat.chineseRemainder h u v).property.2
    have hu' := hU.trans (Nat.mod_eq_of_lt (hA u hu))
    have hv' := hV.trans (Nat.mod_eq_of_lt (hB v hv))
    exact ⟨Nat.chineseRemainder_lt_mul h u v hm.ne' hn.ne', hu'.symm ▸ hu, hv'.symm ▸ hv⟩
  · rintro ⟨ha, hAm, hBn⟩
    have hAm' : a ≡ a % m [MOD m] := by exact (Nat.mod_mod a m).symm
    have hBn' : a ≡ a % n [MOD n] := by exact (Nat.mod_mod a n).symm
    have hc := Nat.chineseRemainder_modEq_unique h hAm' hBn'
    have he := hc.eq_of_lt_of_lt ha (Nat.chineseRemainder_lt_mul h _ _ hm.ne' hn.ne')
    exact mem_image.mpr ⟨(a % m, a % n), mem_product.mpr ⟨hAm, hBn⟩, he.symm⟩

private theorem card_crtImage {m n : ℕ} (h : m.Coprime n) {A B : Finset ℕ}
    (hA : ∀ a ∈ A, a < m) (hB : ∀ b ∈ B, b < n) :
    (crtImage h A B).card = A.card * B.card := by
  unfold crtImage
  rw [card_image_of_injOn, card_product]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd he
  obtain ⟨ha, hb⟩ := mem_product.mp hab
  obtain ⟨hc, hd⟩ := mem_product.mp hcd
  change (Nat.chineseRemainder h a b : ℕ) = (Nat.chineseRemainder h c d : ℕ) at he
  have hm : (Nat.chineseRemainder h a b : ℕ) ≡ (Nat.chineseRemainder h c d : ℕ) [MOD m] :=
    congrArg (· % m) he
  have hn : (Nat.chineseRemainder h a b : ℕ) ≡ (Nat.chineseRemainder h c d : ℕ) [MOD n] :=
    congrArg (· % n) he
  have hAC : a ≡ c [MOD m] := ((Nat.chineseRemainder h a b).property.1.symm.trans
    (hm.trans (Nat.chineseRemainder h c d).property.1))
  have hBD : b ≡ d [MOD n] := ((Nat.chineseRemainder h a b).property.2.symm.trans
    (hn.trans (Nat.chineseRemainder h c d).property.2))
  exact Prod.ext (hAC.eq_of_lt_of_lt (hA a ha) (hA c hc))
    (hBD.eq_of_lt_of_lt (hB b hb) (hB d hd))

theorem card_blockResidues {P : Finset ℕ} (roots : ℕ → Finset ℕ)
    (hP : ∀ l ∈ P, l.Prime) (hR : ∀ l ∈ P, ∀ r ∈ roots l, r < l) :
    (blockResidues P roots).card = ∏ l ∈ P, (roots l).card := by
  induction P using Finset.induction_on with
  | empty => simp [blockResidues, blockModulus]
  | @insert l P hl ih =>
    have hlP := hP l (mem_insert_self ..)
    have hPl : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hRl : ∀ a ∈ roots l, a < l := hR l (mem_insert_self ..)
    have hBP : ∀ b ∈ blockResidues P roots, b < blockModulus P :=
      fun _ hb => mem_range.mp (mem_filter.mp hb).1
    have hC : l.Coprime (blockModulus P) := by
      have h := block_coprime (P := {l}) (Q := P)
        (by simpa using hlP) hPl (disjoint_singleton_left.mpr hl)
      simpa [blockModulus] using h
    have he : blockResidues (insert l P) roots = crtImage hC (roots l) (blockResidues P roots) := by
      ext a
      rw [mem_crtImage hC hlP.pos (blockModulus_pos hPl) hRl hBP,
        mem_blockResidues_mod hPl]
      simp [blockResidues, blockModulus, prod_insert hl]
    rw [he, card_crtImage hC hRl hBP, prod_insert hl,
      ih hPl (fun p hp => hR p (mem_insert_of_mem hp))]

def smallResidues (n l : ℕ) : Finset ℕ := (switchedUnitRoots n l).image ZMod.val

def bigResidues (l : ℕ) : Finset ℕ := {l - 2}

private theorem smallResidues_lt {n l a : ℕ} (hl : l.Prime) (ha : a ∈ smallResidues n l) :
    a < l := by
  let : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨b, _, rfl⟩ := mem_image.mp ha
  exact b.val_lt

private theorem smallResidues_ne_zero {n l a : ℕ} (ha : a ∈ smallResidues n l) : a ≠ 0 := by
  obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
  exact fun h => (mem_erase.mp hb).1 ((ZMod.val_eq_zero b).mp h)

theorem smallResidues_eq {n l t : ℕ} (hl : l.Prime) :
    t % l ∈ smallResidues n l ↔ (t : ZMod l) ∈ switchedUnitRoots n l := by
  let : NeZero l := ⟨hl.ne_zero⟩
  rw [← ZMod.val_natCast l t]
  constructor
  · rintro ha
    obtain ⟨a, ha, hEq⟩ := mem_image.mp ha
    have he := congrArg (fun z : ℕ => (z : ZMod l)) hEq
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at he
    exact he ▸ ha
  · intro ht
    exact mem_image_of_mem _ ht

theorem smallResidues_card {n l : ℕ} (hl : l.Prime) :
    (smallResidues n l).card + 1 = (sixRoots n l).card := by
  let : NeZero l := ⟨hl.ne_zero⟩
  unfold smallResidues
  rw [card_image_of_injOn]
  · exact (shared_small_root_count n l).2
  · intro a _ b _ he
    have h := congrArg (fun z : ℕ => (z : ZMod l)) he
    simpa only [ZMod.natCast_zmod_val] using h

private theorem smallResidues_card_le {n l : ℕ} (hl : l.Prime) :
    (smallResidues n l).card ≤ 5 := by
  have hc := smallResidues_card (n := n) hl
  have hSix : (sixRoots n l).card ≤ 6 := by
    unfold sixRoots
    grind [Finset.card_insert_le, Finset.card_singleton]
  omega

abbrev SieveRow := Finset ℕ × Finset ℕ

def rowModulus (R : SieveRow) : ℕ := 1050 * blockModulus R.1 * blockModulus R.2

def rowSupported (w : ℕ) (R : SieveRow) : Prop :=
  (∀ l ∈ R.1, l.Prime ∧ 7 < l ∧ l ≤ w) ∧ (∀ l ∈ R.2, l.Prime ∧ 7 < l ∧ w < l)

def rowCondition (n : ℕ) (R : SieveRow) (a : ℕ) : Prop :=
  a % 1050 = productClass n ∧
    (∀ l ∈ R.1, a % l ∈ smallResidues n l) ∧ (∀ l ∈ R.2, a % l = l - 2)

noncomputable def rowResidues (n : ℕ) (R : SieveRow) : Finset ℕ :=
  (range (rowModulus R)).filter (rowCondition n R)

private theorem wheel_coprime {l : ℕ} (hl : l.Prime) (h₇ : 7 < l) : (1050 : ℕ).Coprime l := by
  apply (hl.coprime_iff_not_dvd.mpr ?_).symm
  intro hd
  change l ∣ 2 * 3 * 5 * 5 * 7 at hd
  simp only [hl.dvd_mul] at hd
  rcases hd with (((h | h) | h) | h) | h <;>
    have hBound := Nat.le_of_dvd (by decide) h <;> omega

private theorem productClass_lt (n : ℕ) : productClass n < 1050 := by
  unfold productClass sevenClass
  split <;> decide

theorem row_totient {w : ℕ} {R : SieveRow} (h : rowSupported w R) :
    (rowModulus R).totient = (1050 : ℕ).totient *
      (blockModulus R.1).totient * (blockModulus R.2).totient := by
  have hA : (1050 : ℕ).Coprime (blockModulus R.1) := Nat.coprime_prod_right_iff.mpr
    (fun l hl => wheel_coprime (h.1 l hl).1 (h.1 l hl).2.1)
  have hB : (1050 : ℕ).Coprime (blockModulus R.2) := Nat.coprime_prod_right_iff.mpr
    (fun l hl => wheel_coprime (h.2 l hl).1 (h.2 l hl).2.1)
  have hD : Disjoint R.1 R.2 := disjoint_left.mpr (fun l h₁ h₂ =>
    (not_lt_of_ge (h.1 l h₁).2.2) (h.2 l h₂).2.2)
  have hAB := block_coprime (fun l hl => (h.1 l hl).1) (fun l hl => (h.2 l hl).1) hD
  rw [rowModulus, Nat.totient_mul (hB.mul_left hAB), Nat.totient_mul hA]

private theorem residues_coprime {P : Finset ℕ} {roots : ℕ → Finset ℕ} {a : ℕ}
    (hP : ∀ l ∈ P, l.Prime) (hRoot : ∀ l ∈ P, a % l ∈ roots l)
    (hUnit : ∀ l ∈ P, ∀ r ∈ roots l, r ≠ 0) : a.Coprime (blockModulus P) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro l hl
  exact ((hP l hl).coprime_iff_not_dvd.mpr
    (fun h => hUnit l hl _ (hRoot l hl) (Nat.mod_eq_zero_of_dvd h))).symm

theorem rowResidue_coprime {n w a : ℕ} {R : SieveRow} (h : rowSupported w R)
    (ha : a ∈ rowResidues n R) : a.Coprime (rowModulus R) := by
  obtain ⟨hBase, hSmall, hBig⟩ := (mem_filter.mp ha).2
  have hB : a.Coprime 1050 := by
    apply (ZMod.coprime_mod_iff_coprime a 1050).mp
    rw [hBase]
    exact (seven_class_units n).2.1
  have hS : a.Coprime (blockModulus R.1) :=
    residues_coprime (fun l hl => (h.1 l hl).1) hSmall (fun _ _ _ => smallResidues_ne_zero)
  have hT : a.Coprime (blockModulus R.2) := by
    refine residues_coprime (roots := bigResidues) (fun l hl => (h.2 l hl).1) ?_ ?_
    · exact fun l hl => mem_singleton.mpr (hBig l hl)
    · intro l hl r hr
      have h₇ := (h.2 l hl).2.1
      have he : r = l - 2 := mem_singleton.mp hr
      omega
  exact (hB.mul_right hS).mul_right hT

theorem rowResidues_card {n w : ℕ} {R : SieveRow} (h : rowSupported w R) :
    (rowResidues n R).card = ∏ l ∈ R.1, (smallResidues n l).card := by
  let A := blockResidues R.1 (smallResidues n)
  let B := blockResidues R.2 bigResidues
  have hR1 : ∀ l ∈ R.1, l.Prime := fun l hl => (h.1 l hl).1
  have hR2 : ∀ l ∈ R.2, l.Prime := fun l hl => (h.2 l hl).1
  have h0 : ∀ a ∈ ({productClass n} : Finset ℕ), a < 1050 := by
    intro a ha
    rw [mem_singleton.mp ha]
    exact productClass_lt n
  have hA : ∀ a ∈ A, a < blockModulus R.1 := fun _ ha => mem_range.mp (mem_filter.mp ha).1
  have hB : ∀ b ∈ B, b < blockModulus R.2 := fun _ hb => mem_range.mp (mem_filter.mp hb).1
  have hC₁ : (1050 : ℕ).Coprime (blockModulus R.1) := Nat.coprime_prod_right_iff.mpr
    (fun l hl => wheel_coprime (h.1 l hl).1 (h.1 l hl).2.1)
  have hC₂ : (1050 : ℕ).Coprime (blockModulus R.2) := Nat.coprime_prod_right_iff.mpr
    (fun l hl => wheel_coprime (h.2 l hl).1 (h.2 l hl).2.1)
  have hD : Disjoint R.1 R.2 := by
    refine disjoint_left.mpr (fun l h₁ h₂ => ?_)
    exact (not_lt_of_ge (h.1 l h₁).2.2) (h.2 l h₂).2.2
  have hC := hC₂.mul_left (block_coprime hR1 hR2 hD)
  have hC1pos : 0 < 1050 * blockModulus R.1 := Nat.mul_pos (by decide) (blockModulus_pos hR1)
  let C := crtImage hC₁ {productClass n} A
  have hCbound : ∀ c ∈ C, c < 1050 * blockModulus R.1 := fun _ hc =>
    ((mem_crtImage hC₁ (by decide) (blockModulus_pos hR1) h0 hA).mp hc).1
  have hEq : rowResidues n R = crtImage hC C B := by
    ext a
    rw [mem_crtImage hC hC1pos (blockModulus_pos hR2) hCbound hB, mem_crtImage hC₁
      (by decide : 0 < 1050) (blockModulus_pos hR1) h0 hA, mem_blockResidues_mod hR2,
      Nat.mod_mod_of_dvd a (dvd_mul_right 1050 (blockModulus R.1)),
      Nat.mod_mod_of_dvd a (dvd_mul_left (blockModulus R.1) 1050), mem_blockResidues_mod hR1]
    simp only [rowResidues, mem_filter, mem_range, rowCondition, rowModulus, mem_singleton,
      bigResidues, Nat.mod_lt a hC1pos, true_and]
    tauto
  rw [hEq, card_crtImage hC hCbound hB]
  change (crtImage hC₁ {productClass n} A).card * B.card = _
  rw [card_crtImage hC₁ h0 hA, card_singleton, one_mul]
  change (blockResidues R.1 (smallResidues n)).card * (blockResidues R.2 bigResidues).card = _
  rw [card_blockResidues (smallResidues n) hR1 (fun l hl _ => smallResidues_lt (hR1 l hl)),
    card_blockResidues bigResidues hR2]
  · simp [bigResidues]
  · intro l hl r hr
    have h₇ := (h.2 l hl).2.1
    have he : r = l - 2 := mem_singleton.mp hr
    omega

theorem rowResidues_card_le {n w : ℕ} {R : SieveRow} (h : rowSupported w R) :
    (rowResidues n R).card ≤ 5 ^ R.1.card := by
  rw [rowResidues_card h, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun l hl => smallResidues_card_le (h.1 l hl).1)

theorem mem_rowResidues_mod {n w t : ℕ} {R : SieveRow} (h : rowSupported w R) :
    t % rowModulus R ∈ rowResidues n R ↔ rowCondition n R t := by
  have hp₁ : ∀ l ∈ R.1, l.Prime := fun l hl => (h.1 l hl).1
  have hp₂ : ∀ l ∈ R.2, l.Prime := fun l hl => (h.2 l hl).1
  have hM : 0 < rowModulus R :=
    Nat.mul_pos (Nat.mul_pos (by decide) (blockModulus_pos hp₁)) (blockModulus_pos hp₂)
  have hBase : 1050 ∣ rowModulus R := (dvd_mul_right 1050 _).trans (dvd_mul_right _ _)
  have hA : ∀ l ∈ R.1, l ∣ rowModulus R := fun l hl =>
    (block_dvd hl).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  have hT : ∀ l ∈ R.2, l ∣ rowModulus R := fun l hl =>
    (block_dvd hl).trans (dvd_mul_left _ _)
  simp only [rowResidues, mem_filter, mem_range, Nat.mod_lt t hM, true_and,
    rowCondition, Nat.mod_mod_of_dvd t hBase]
  exact and_congr Iff.rfl (and_congr
    (forall_congr' fun l => forall_congr' fun hl => by rw [Nat.mod_mod_of_dvd t (hA l hl)])
    (forall_congr' fun l => forall_congr' fun hl => by rw [Nat.mod_mod_of_dvd t (hT l hl)]))

noncomputable def classMass (I : Finset ℕ) (stock : ℕ → ℝ) (h a : ℕ) : ℝ :=
  ∑ t ∈ I with t % h = a, stock t

theorem classMass_partition {n w : ℕ} {R : SieveRow} (h : rowSupported w R)
    (I : Finset ℕ) (stock : ℕ → ℝ) :
    (∑ t ∈ I with rowCondition n R t, stock t) =
      ∑ a ∈ rowResidues n R, classMass I stock (rowModulus R) a := by
  simp only [classMass, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← mem_rowResidues_mod (t := t) h]
  simp

private theorem primeFactors_row_quotient {w : ℕ} {R : SieveRow} (h : rowSupported w R) :
    (rowModulus R / 1050).primeFactors = R.1 ∪ R.2 := by
  have h₁ : ∀ p ∈ R.1, p.Prime := fun p hp => (h.1 p hp).1
  have h₂ : ∀ p ∈ R.2, p.Prime := fun p hp => (h.2 p hp).1
  rw [rowModulus, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 1050),
    Nat.primeFactors_mul (blockModulus_pos h₁).ne' (blockModulus_pos h₂).ne']
  exact congrArg₂ (· ∪ ·) (Nat.primeFactors_prod h₁) (Nat.primeFactors_prod h₂)

private theorem small_row_recovered {w : ℕ} {R : SieveRow} (h : rowSupported w R) :
    ((rowModulus R / 1050).primeFactors.filter (· ≤ w)) = R.1 := by
  rw [primeFactors_row_quotient h]
  ext p
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hp | hp, hle⟩
    · exact hp
    · exact ((not_lt_of_ge hle) (h.2 p hp).2.2).elim
  · intro hp
    exact ⟨Or.inl hp, (h.1 p hp).2.2⟩

private theorem big_row_recovered {w : ℕ} {R : SieveRow} (h : rowSupported w R) :
    ((rowModulus R / 1050).primeFactors.filter (w < ·)) = R.2 := by
  rw [primeFactors_row_quotient h]
  ext p
  simp only [mem_filter, mem_union]
  constructor
  · rintro ⟨hp | hp, hLt⟩
    · exact ((not_lt_of_ge (h.1 p hp).2.2) hLt).elim
    · exact hp
  · intro hp
    exact ⟨Or.inr hp, (h.2 p hp).2.2⟩

theorem row_modulus_inj {w : ℕ} {R S : SieveRow} (hR : rowSupported w R)
    (hS : rowSupported w S) (he : rowModulus R = rowModulus S) : R = S := by
  apply Prod.ext
  · rw [← small_row_recovered hR, he, small_row_recovered hS]
  · rw [← big_row_recovered hR, he, big_row_recovered hS]

def smallFactorCount (w h : ℕ) : ℕ := ((h / 1050).primeFactors.filter (· ≤ w)).card

private theorem small_exponent_le_divisors_cube {w : ℕ} {R : SieveRow} (h : rowSupported w R) :
    (5 : ℕ) ^ smallFactorCount w (rowModulus R) ≤ (rowModulus R).divisors.card ^ 3 := by
  have hA : ∀ l ∈ R.1, l.Prime := fun l hl => (h.1 l hl).1
  have hT : ∀ l ∈ R.2, l.Prime := fun l hl => (h.2 l hl).1
  have hM : 0 < rowModulus R :=
    Nat.mul_pos (Nat.mul_pos (by decide) (blockModulus_pos hA)) (blockModulus_pos hT)
  have hSub : R.1.powerset.image blockModulus ⊆ (rowModulus R).divisors := by
    intro d hd
    obtain ⟨P, hP, rfl⟩ := mem_image.mp hd
    have hPA := prod_dvd_prod_of_subset P R.1 id (mem_powerset.mp hP)
    have hAR : blockModulus R.1 ∣ rowModulus R := (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    exact Nat.mem_divisors.mpr ⟨hPA.trans hAR, hM.ne'⟩
  have hInj : Set.InjOn blockModulus (↑R.1.powerset : Set (Finset ℕ)) := by
    intro P hP Q hQ he
    have hPr : (blockModulus P).primeFactors = P := Nat.primeFactors_prod
      (fun l hl => hA l (mem_powerset.mp hP hl))
    have hQr : (blockModulus Q).primeFactors = Q := Nat.primeFactors_prod
      (fun l hl => hA l (mem_powerset.mp hQ hl))
    rw [← hPr, he, hQr]
  have hCount := card_le_card hSub
  rw [card_image_of_injOn hInj, card_powerset] at hCount
  have hd := congrArg Finset.card (small_row_recovered h)
  change smallFactorCount w (rowModulus R) = R.1.card at hd
  rw [hd]
  calc
    _ ≤ (8 : ℕ) ^ R.1.card := Nat.pow_le_pow_left (by decide) _
    _ = ((2 : ℕ) ^ R.1.card) ^ 3 := by rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_mul, mul_comm 3]
    _ ≤ _ := Nat.pow_le_pow_left hCount 3

theorem row_sum_consolidated {w : ℕ} (Rows : Finset SieveRow)
    (hRows : ∀ R ∈ Rows, rowSupported w R) (f : ℕ → ℝ) :
    (∑ R ∈ Rows, f (rowModulus R)) = ∑ h ∈ Rows.image rowModulus, f h := by
  symm
  exact sum_image (fun R hR S hS he => row_modulus_inj (hRows R hR) (hRows S hS) he)

/-- Bounding the absolute error of each root union already suffices for the signed sieve sum. -/
theorem weighted_row_remainders (n : ℕ) (Rows : Finset SieveRow)
    (coefficient : SieveRow → ℝ) (remainder : ℕ → ℕ → ℝ) :
    |∑ R ∈ Rows, coefficient R * ∑ a ∈ rowResidues n R, remainder (rowModulus R) a| ≤
      ∑ R ∈ Rows, |coefficient R| * |∑ a ∈ rowResidues n R, remainder (rowModulus R) a| := by
  simpa only [abs_mul] using abs_sum_le_sum_abs
    (fun R => coefficient R * ∑ a ∈ rowResidues n R, remainder (rowModulus R) a) Rows

/-- The signed remainder only uses the displayed reduced CRT classes in each supported row. -/
theorem weighted_remainder_bound {n w : ℕ} (Rows : Finset SieveRow)
    (hRows : ∀ R ∈ Rows, rowSupported w R)
    (coefficient : SieveRow → ℝ) (remainder : ℕ → ℕ → ℝ) (maxErr : ℕ → ℝ)
    (hc : ∀ R ∈ Rows, |coefficient R| ≤ 1)
    (hNonneg : ∀ h ∈ Rows.image rowModulus, 0 ≤ maxErr h)
    (hMax : ∀ h ∈ Rows.image rowModulus, ∀ a < h, a.Coprime h → |remainder h a| ≤ maxErr h) :
    |∑ R ∈ Rows, coefficient R * ∑ a ∈ rowResidues n R, remainder (rowModulus R) a| ≤
      ∑ h ∈ Rows.image rowModulus, (5 : ℝ) ^ smallFactorCount w h * maxErr h := by
  rw [← row_sum_consolidated Rows hRows]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R hR => ?_)
  rw [abs_mul]
  have hi := mem_image_of_mem rowModulus hR
  calc
    _ ≤ |∑ a ∈ rowResidues n R, remainder (rowModulus R) a| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc R hR) (abs_nonneg _)
    _ ≤ ∑ a ∈ rowResidues n R, |remainder (rowModulus R) a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ rowResidues n R, maxErr (rowModulus R) := by
      exact sum_le_sum fun a ha => hMax _ hi a (mem_range.mp (mem_filter.mp ha).1)
        (rowResidue_coprime (hRows R hR) ha)
    _ = ((rowResidues n R).card : ℝ) * maxErr (rowModulus R) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hh := rowResidues_card_le (n := n) (hRows R hR)
      have hd : smallFactorCount w (rowModulus R) = R.1.card :=
        congrArg Finset.card (small_row_recovered (hRows R hR))
      rw [hd]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (hNonneg _ hi)

theorem weighted_remainder_divisor_bound {n w : ℕ} (Rows : Finset SieveRow)
    (hRows : ∀ R ∈ Rows, rowSupported w R)
    (coefficient : SieveRow → ℝ) (remainder : ℕ → ℕ → ℝ) (maxErr : ℕ → ℝ)
    (hc : ∀ R ∈ Rows, |coefficient R| ≤ 1)
    (hNonneg : ∀ h ∈ Rows.image rowModulus, 0 ≤ maxErr h)
    (hMax : ∀ h ∈ Rows.image rowModulus, ∀ a < h, a.Coprime h → |remainder h a| ≤ maxErr h) :
    |∑ R ∈ Rows, coefficient R * ∑ a ∈ rowResidues n R, remainder (rowModulus R) a| ≤
      ∑ h ∈ Rows.image rowModulus, (h.divisors.card : ℝ) ^ 3 * maxErr h := by
  refine (weighted_remainder_bound Rows hRows coefficient remainder maxErr hc hNonneg hMax).trans ?_
  apply sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_right _ (hNonneg h hh)
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hh
  exact_mod_cast small_exponent_le_divisors_cube (hRows R hR)

private theorem coprime_wheel_and_small {w z p : ℕ} {R : SieveRow}
    (h : rowSupported w R) (hz : 7 < z) (hw : w < z) (hp : p.Prime) (hZ : z ≤ p) :
    p.Coprime (1050 * blockModulus R.1) := by
  refine (wheel_coprime hp (hz.trans_le hZ)).symm.mul_right (Nat.coprime_prod_right_iff.mpr ?_)
  intro l hl
  exact hp.coprime_iff_not_dvd.mpr (fun hd =>
    (not_le_of_gt (hw.trans_le hZ)) ((Nat.le_of_dvd (h.1 l hl).1.pos hd).trans (h.1 l hl).2.2))

/-- Only the unique low prime of the switched product can enter the combined sieve modulus. -/
theorem product_coprime_row_iff {w z y : ℕ} {R : SieveRow} (h : rowSupported w R)
    (hz : 7 < z) (hw : w < z) (hzy : z ≤ y) (hT : ∀ p ∈ R.2, p < y)
    (x : FactorTriple) (hx : PrimeTriple x) (hr : z ≤ x.r) (hs : y ≤ x.s) (hv : y ≤ x.v) :
    (product x).Coprime (rowModulus R) ↔ ¬ x.r ∣ blockModulus R.2 := by
  have hh (p : ℕ) (hp : p.Prime) (hy : y ≤ p) : p.Coprime (rowModulus R) := by
    refine (coprime_wheel_and_small h hz hw hp (hzy.trans hy)).mul_right ?_
    apply Nat.coprime_prod_right_iff.mpr
    intro l hl
    exact hp.coprime_iff_not_dvd.mpr (fun hd =>
      (not_le_of_gt ((hT l hl).trans_le hy)) (Nat.le_of_dvd (h.2 l hl).1.pos hd))
  have hf : x.r.Coprime (1050 * blockModulus R.1) := coprime_wheel_and_small h hz hw hx.1 hr
  have hS := hh x.s hx.2.1 hs
  have hV := hh x.v hx.2.2 hv
  have hR : x.r.Coprime (rowModulus R) ↔ ¬ x.r ∣ blockModulus R.2 := by
    rw [rowModulus, Nat.coprime_mul_iff_right, and_iff_right hf]
    exact hx.1.coprime_iff_not_dvd
  simp only [product, Nat.coprime_mul_iff_left, hR]
  tauto

noncomputable def coprimeTripleStock (I : Finset FactorTriple) (stock : FactorTriple → ℝ)
    (h : ℕ) : ℝ := ∑ x ∈ I with (product x).Coprime h, stock x

theorem coprimeTripleStock_filter_low {w z y : ℕ} {R : SieveRow} (h : rowSupported w R)
    (hz : 7 < z) (hw : w < z) (hzy : z ≤ y) (hT : ∀ p ∈ R.2, p < y)
    (I : Finset FactorTriple) (stock : FactorTriple → ℝ)
    (hI : ∀ x ∈ I, PrimeTriple x ∧ z ≤ x.r ∧ y ≤ x.s ∧ y ≤ x.v) :
    coprimeTripleStock I stock (rowModulus R) =
      ∑ x ∈ I with ¬ x.r ∣ blockModulus R.2, stock x := by
  unfold coprimeTripleStock
  congr 1
  ext x
  simp only [mem_filter]
  refine and_congr_right (fun hx => ?_)
  obtain ⟨hPrime, hr, hs, hv⟩ := hI x hx
  exact product_coprime_row_iff h hz hw hzy hT x hPrime hr hs hv

/-- Exact centered main term, with one potentially common prime removed only in its own slice. -/
theorem coprime_main_term_factors {w z y : ℕ} (A B : Finset (Finset ℕ))
    (hRows : ∀ P ∈ A, ∀ Q ∈ B, rowSupported w (P, Q))
    (hz : 7 < z) (hw : w < z) (hzy : z ≤ y) (hB : ∀ Q ∈ B, ∀ p ∈ Q, p < y)
    (I : Finset FactorTriple) (stock : FactorTriple → ℝ)
    (hI : ∀ x ∈ I, PrimeTriple x ∧ z ≤ x.r ∧ y ≤ x.s ∧ y ≤ x.v)
    (small big : Finset ℕ → ℝ) :
    (∑ P ∈ A, ∑ Q ∈ B, small P * big Q * coprimeTripleStock I stock (rowModulus (P, Q))) =
      (∑ P ∈ A, small P) * (∑ x ∈ I, stock x * ∑ Q ∈ B with ¬ x.r ∣ blockModulus Q, big Q) := by
  calc
    _ = ∑ P ∈ A, small P * ∑ Q ∈ B, big Q * ∑ x ∈ I with ¬ x.r ∣ blockModulus Q, stock x := by
      apply sum_congr rfl
      intro P hP
      rw [mul_sum]
      apply sum_congr rfl
      intro Q hQ
      rw [coprimeTripleStock_filter_low (hRows P hP Q hQ) hz hw hzy (hB Q hQ) I stock hI, mul_assoc]
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro P _
      congr 1
      simp only [sum_filter, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro Q _
      split <;> simp [mul_comm]

private theorem sum_filter_powerset_product {P : Finset ℕ} {r : ℕ} (hr : r ∈ P) (g : ℕ → ℝ) :
    (∑ Q ∈ P.powerset with r ∈ Q, ∏ p ∈ Q, g p) =
      g r * ∏ p ∈ P.erase r, (1 + g p) := by
  rw [Finset.prod_one_add, mul_sum]
  have he : P.powerset = (insert r (P.erase r)).powerset := by rw [insert_erase hr]
  rw [he, sum_filter, sum_powerset_insert (notMem_erase _ _)]
  have hZero : (∑ Q ∈ (P.erase r).powerset, if r ∈ Q then ∏ p ∈ Q, g p else 0) = 0 := by
    apply sum_eq_zero
    intro Q hQ
    exact ite_eq_right (fun h => notMem_erase r P ((mem_powerset.mp hQ) h))
  rw [hZero, zero_add]
  simp only [mem_insert_self, ite_true]
  apply sum_congr rfl
  intro Q hQ
  rw [prod_insert (fun h => notMem_erase r P ((mem_powerset.mp hQ) h))]

noncomputable def inverseUnitDensity (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, 1 / ((p : ℝ) - 1)

/-- In the unsigned large-block Euler product, requiring the low prime costs exactly `1/r`. -/
theorem large_divisors_powerset {P : Finset ℕ} {r : ℕ} (hr : r.Prime)
    (hP : ∀ p ∈ P, p.Prime) :
    (∑ Q ∈ P.powerset with r ∣ blockModulus Q, inverseUnitDensity Q) =
      if r ∈ P then (1 / (r : ℝ)) * ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) else 0 := by
  have hF : (P.powerset.filter fun Q => r ∣ blockModulus Q) =
      P.powerset.filter fun Q => r ∈ Q := by
    ext Q
    simp only [mem_filter]
    refine and_congr_right (fun hQ => ⟨?_, block_dvd⟩)
    intro hd
    have hQ' : ∀ p ∈ Q, p.Prime := fun p hp => hP p (mem_powerset.mp hQ hp)
    have hm := hr.mem_primeFactors hd (blockModulus_pos hQ').ne'
    rw [blockModulus, Nat.primeFactors_prod hQ'] at hm
    exact hm
  rw [hF]
  by_cases h : r ∈ P
  · rw [ite_eq_left h]
    unfold inverseUnitDensity
    rw [sum_filter_powerset_product h, ← Finset.mul_prod_erase P _ h, ← mul_assoc]
    have hOne : (1 : ℝ) < r := by exact_mod_cast hr.one_lt
    congr 1
    field_simp
    ring
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro Q hQ
    obtain ⟨hQ, hR⟩ := mem_filter.mp hQ
    exact (h (mem_powerset.mp hQ hR)).elim

/-- Absolute cost of changing to the full stock, with no divisor-function average over moduli. -/
theorem reverse_center_change {P : Finset ℕ} (B : Finset (Finset ℕ)) (hB : B ⊆ P.powerset)
    (hP : ∀ p ∈ P, p.Prime) {z : ℕ} (hz : 0 < z)
    (I : Finset FactorTriple) (stock : FactorTriple → ℝ) (coefficient : Finset ℕ → ℝ)
    (hLow : ∀ x ∈ I, x.r.Prime ∧ z ≤ x.r) (hStock : ∀ x ∈ I, 0 ≤ stock x)
    (hc : ∀ Q ∈ B, |coefficient Q| ≤ 1) :
    |∑ Q ∈ B, coefficient Q * inverseUnitDensity Q *
      ((∑ x ∈ I, stock x) - ∑ x ∈ I with ¬ x.r ∣ blockModulus Q, stock x)| ≤
      (∑ x ∈ I, stock x) * ((1 / (z : ℝ)) * ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1))) := by
  have hD (Q : Finset ℕ) (hQ : Q ⊆ P) : 0 ≤ inverseUnitDensity Q := by
    unfold inverseUnitDensity
    apply prod_nonneg
    intro p hp
    have hOne : 1 ≤ (p : ℝ) := by exact_mod_cast (hP p (hQ hp)).one_lt.le
    exact one_div_nonneg.mpr (sub_nonneg.mpr hOne)
  have hEuler : 0 ≤ ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) := by
    apply prod_nonneg
    intro p hp
    have hOne : 1 ≤ (p : ℝ) := by exact_mod_cast (hP p hp).one_lt.le
    exact add_nonneg zero_le_one (one_div_nonneg.mpr (sub_nonneg.mpr hOne))
  have hpZ : 0 < (z : ℝ) := by exact_mod_cast hz
  have hDiff (Q : Finset ℕ) : (∑ x ∈ I, stock x) -
      (∑ x ∈ I with ¬ x.r ∣ blockModulus Q, stock x) =
      ∑ x ∈ I with x.r ∣ blockModulus Q, stock x := by
    have he := sum_filter_add_sum_filter_not I (fun x => x.r ∣ blockModulus Q) stock
    linarith
  simp only [hDiff]
  calc
    _ ≤ ∑ Q ∈ B, inverseUnitDensity Q * ∑ x ∈ I with x.r ∣ blockModulus Q, stock x := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Q hQ => ?_)
      have hSum : 0 ≤ ∑ x ∈ I with x.r ∣ blockModulus Q, stock x :=
        sum_nonneg (fun x hx => hStock x (mem_filter.mp hx).1)
      have hNonneg := hD Q (mem_powerset.mp (hB hQ))
      rw [abs_mul, abs_mul, abs_of_nonneg hNonneg, abs_of_nonneg hSum, mul_assoc]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hc Q hQ) (mul_nonneg hNonneg hSum)
    _ = ∑ x ∈ I, stock x * ∑ Q ∈ B with x.r ∣ blockModulus Q, inverseUnitDensity Q := by
      simp only [sum_filter, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro Q _
      split <;> simp [mul_comm]
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro x hx
      apply mul_le_mul_of_nonneg_left _ (hStock x hx)
      have hSub : (B.filter fun Q => x.r ∣ blockModulus Q) ⊆
          P.powerset.filter fun Q => x.r ∣ blockModulus Q := by
        intro Q hQ
        exact mem_filter.mpr ⟨hB (mem_filter.mp hQ).1, (mem_filter.mp hQ).2⟩
      refine (sum_le_sum_of_subset_of_nonneg hSub (fun Q hQ _ => ?_)).trans ?_
      · exact hD Q (mem_powerset.mp (mem_filter.mp hQ).1)
      · rw [large_divisors_powerset (hLow x hx).1 hP]
        by_cases h : x.r ∈ P
        · rw [ite_eq_left h]
          exact mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le hpZ (by exact_mod_cast (hLow x hx).2)) hEuler
        · rw [ite_eq_right h]
          exact mul_nonneg (one_div_nonneg.mpr hpZ.le) hEuler

#print axioms rowResidue_coprime
#print axioms rowResidues_card
#print axioms row_totient
#print axioms classMass_partition
#print axioms row_modulus_inj
#print axioms weighted_row_remainders
#print axioms weighted_remainder_bound
#print axioms weighted_remainder_divisor_bound
#print axioms product_coprime_row_iff
#print axioms coprime_main_term_factors
#print axioms large_divisors_powerset
#print axioms reverse_center_change

end Chen39TripleBVCompression
