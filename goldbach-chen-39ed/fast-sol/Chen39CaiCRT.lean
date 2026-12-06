import Chen39SwitchedStock
import QuantRowsToJoint39FourMoment

/-! Local roots and the CRT count on the actual switched inventories in the
Cai--Selberg argument. No assumption is made that the six roots are distinct. -/

namespace Chen39CaiCRT

open Finset Chen39SwitchedStock QuantRowsToJoint39FourMoment
open scoped Classical
noncomputable section

def translatedRoots (n l j : ℕ) : Finset (ZMod l) :=
  (rightRoots n l).map ((Equiv.addRight (j : ZMod l)).toEmbedding)

def reducedRoots (n l j : ℕ) : Finset (ZMod l) :=
  (translatedRoots n l j).erase 0

theorem reduced_roots_count {n l j : ℕ} (hl : 7 < l) (hj : j = 0 ∨ j = 2 ∨ j = 6) :
    (reducedRoots n l j).card = (rightRoots n l).card - 1 := by
  have hneg : -((j : ℕ) : ZMod l) ∈ rightRoots n l := by
    unfold rightRoots
    rw [ite_eq_left hl]
    rcases hj with rfl | rfl | rfl <;> simp [ChenSixRoughWindow.rawRoots]
  have h0 : (0 : ZMod l) ∈ translatedRoots n l j := by
    apply mem_map.mpr
    exact ⟨-((j : ℕ) : ZMod l), hneg, by simp⟩
  rw [reducedRoots, card_erase_of_mem h0, translatedRoots, card_map]

theorem reduced_roots_nonzero {n l j : ℕ} {v : ZMod l} (hv : v ∈ reducedRoots n l j) :
    v ≠ 0 :=
  (mem_erase.mp hv).1

theorem shifted_root_iff {n l q j : ℕ} (h : ((q + j : ℕ) : ZMod l) ≠ 0) :
    ((q + j : ℕ) : ZMod l) ∈ reducedRoots n l j ↔ (q : ZMod l) ∈ rightRoots n l := by
  rw [reducedRoots, mem_erase, and_iff_right h, translatedRoots, mem_map]
  constructor
  · rintro ⟨x, hx, he⟩
    change x + (j : ZMod l) = ((q + j : ℕ) : ZMod l) at he
    rw [Nat.cast_add] at he
    exact (add_right_cancel he) ▸ hx
  · intro hq
    exact ⟨q, hq, by simp⟩

/-- A marked row may have several residues per prime. CRT keeps the exact
cardinality of the set of classes and proves that every class is reduced. -/
theorem crt_classes (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    {W a : ℕ} (ha : a < W) (haC : a.Coprime W)
    (hs : ∀ p ∈ s, p.Prime ∧ W.Coprime p)
    (hR : ∀ p ∈ s, ∀ v ∈ R p, v ≠ 0) :
    let d := W * ∏ p ∈ s, p
    ∃ V : Finset (ZMod d),
      V.card = ∏ p ∈ s, (R p).card ∧
      (∀ v ∈ V, v.val.Coprime d) ∧
      ∀ t : ℕ, (t : ZMod d) ∈ V ↔ t % W = a ∧ ∀ p ∈ s, (t : ZMod p) ∈ R p := by
  intro d
  let D := ∏ i : s, i.val
  have hD : D = ∏ p ∈ s, p := s.prod_attach id
  have hDW : Nat.Coprime W D := by
    rw [hD]
    exact Nat.Coprime.prod_right fun p hp => (hs p hp).2
  have hpair : Pairwise (fun i j : s => Nat.Coprime i.val j.val) := by
    intro i j hij
    exact (Nat.coprime_primes (hs i i.property).1 (hs j j.property).1).mpr
      (fun h => hij (Subtype.ext h))
  let e := (ZMod.chineseRemainder hDW).trans
    (RingEquiv.prodCongr (RingEquiv.refl (ZMod W)) (ZMod.prodEquivPi (fun i : s => i.val) hpair))
  let m := W * D
  have hm : m ≠ 0 := (Nat.mul_pos (Nat.zero_le a |>.trans_lt ha)
    (hD ▸ prod_pos (fun p hp => (hs p hp).1.pos))).ne'
  let _ : NeZero m := ⟨hm⟩
  let B := ({(a : ZMod W)} : Finset (ZMod W)) ×ˢ Fintype.piFinset (fun i : s => R i.val)
  let V : Finset (ZMod m) := B.map e.symm.toEquiv.toEmbedding
  have hmap (v : ZMod m) : v ∈ V ↔ e v ∈ B := by
    constructor
    · intro hv
      obtain ⟨b, hb, hbv⟩ := mem_map.mp hv
      change e.symm b = v at hbv
      rwa [← hbv, e.apply_symm_apply]
    · intro hv
      exact mem_map.mpr ⟨e v, hv, e.symm_apply_apply v⟩
  have hCard : V.card = ∏ p ∈ s, (R p).card := by
    simp only [V, card_map, B, card_product, card_singleton, one_mul, Fintype.card_piFinset]
    exact s.prod_attach (fun p => (R p).card)
  have hCoprime (v : ZMod m) (hv : v ∈ V) : v.val.Coprime m := by
    have h := (hmap v).mp hv
    simp only [B, mem_product, mem_singleton, Fintype.mem_piFinset] at h
    have hUnit : IsUnit (e v) := Prod.isUnit_iff.mpr ⟨h.1 ▸
      ((ZMod.isUnit_iff_coprime a W).mpr haC), Pi.isUnit_iff.mpr (fun i => by
        let _ : Fact i.val.Prime := ⟨(hs i i.property).1⟩
        exact isUnit_iff_ne_zero.mpr (hR i i.property _ (h.2 i)))⟩
    apply (ZMod.isUnit_iff_coprime v.val m).mp
    rw [ZMod.natCast_zmod_val]
    exact e.symm_apply_apply v ▸ hUnit.map e.symm.toMonoidHom
  have hFibre (t : ℕ) : (t : ZMod m) ∈ V ↔
      t % W = a ∧ ∀ p ∈ s, (t : ZMod p) ∈ R p := by
    rw [hmap, map_natCast]
    simp only [B, mem_product, mem_singleton, Fintype.mem_piFinset, Prod.fst_natCast,
      Prod.snd_natCast, Pi.natCast_apply]
    rw [ZMod.natCast_eq_natCast_iff, Subtype.forall]
    simp only [Nat.ModEq, Nat.mod_eq_of_lt ha]
  have hmEq : m = d := congrArg (W * ·) hD
  rw [← hmEq]
  exact ⟨V, hCard, hCoprime, hFibre⟩

/-- Turn a maximum reduced-residue error for any inventory into the error for
the actual CRT row. The Euler multiplier here uses the actual number of
roots, and the estimate does not discard labelled representations. -/
theorem abs_class_row_le {α : Type*} (A : Finset α) (t : α → ℕ)
    (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ) {W a : ℕ} {E : ℝ}
    (ha : a < W) (haC : a.Coprime W)
    (hs : ∀ p ∈ s, p.Prime ∧ W.Coprime p)
    (hR : ∀ p ∈ s, ∀ v ∈ R p, v ≠ 0)
    (hErr : ∀ b : ℕ, b.Coprime (W * ∏ p ∈ s, p) →
      |fullError A t (W * ∏ p ∈ s, p) b| ≤ E) :
    let d := W * ∏ p ∈ s, p
    |mass A (fun x => t x % W = a ∧ ∀ p ∈ s, (t x : ZMod p) ∈ R p) -
        ((∏ p ∈ s, (R p).card : ℕ) : ℝ) * ((A.card : ℝ) / d.totient)| ≤
      ((∏ p ∈ s, (R p).card : ℕ) : ℝ) * E := by
  intro d
  have hd : 0 < d := Nat.mul_pos (Nat.zero_le a |>.trans_lt ha) (prod_pos fun p hp => (hs p hp).1.pos)
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨V, hCard, hUnit, hFibre⟩ := crt_classes R s ha haC hs hR
  have hSum : mass A (fun x => t x % W = a ∧ ∀ p ∈ s, (t x : ZMod p) ∈ R p) =
      ∑ v ∈ V, mass A (fun x => t x ≡ v.val [MOD d]) := by
    simp only [mass]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    have he (v : ZMod d) : t x ≡ v.val [MOD d] ↔ (t x : ZMod d) = v := by
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.natCast_eq_natCast_iff (t x) v.val d).symm
    simp_rw [he]
    by_cases hTest : (t x : ZMod d) ∈ V
    · rw [ite_eq_left ((hFibre (t x)).mp hTest)]
      simp [hTest]
    · rw [ite_eq_right (fun h => hTest ((hFibre (t x)).mpr h))]
      simp [hTest]
  rw [hSum, ← hCard]
  have hE : (∑ v ∈ V, mass A (fun x => t x ≡ v.val [MOD d])) -
      (V.card : ℝ) * ((A.card : ℝ) / (d.totient : ℝ)) =
      ∑ v ∈ V, fullError A t d v.val := by
    unfold fullError
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hE]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ V, E := sum_le_sum fun v hv => hErr v.val (hUnit v hv)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

#print axioms reduced_roots_count
#print axioms shifted_root_iff
#print axioms crt_classes
#print axioms abs_class_row_le

end
end Chen39CaiCRT
