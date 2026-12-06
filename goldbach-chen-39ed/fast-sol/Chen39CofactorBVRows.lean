import Chen39CofactorPrimeSieve
import Chen39CofactorBrunWeights

namespace Chen39CofactorBVRows

open Finset Filter OAI.LargePrimeGaps GoldbachRoughFifth Chen39CofactorPrimeSieve
open Chen39CofactorBrunWeights
open scoped Classical Topology
noncomputable section

def classError (L U m : ℕ) : ℝ :=
  (endpointError U m : ℝ) + (endpointError L m : ℝ) + (Chebyshev.psi U - Chebyshev.theta U)

theorem classError_nonneg (L U m : ℕ) : 0 ≤ classError L U m :=
  add_nonneg (add_nonneg (endpointError U m).coe_nonneg (endpointError L m).coe_nonneg)
    (sub_nonneg.mpr (Chebyshev.theta_le_psi _))

def wheelRow (W a L U : ℕ) : Finset ℕ := (Ioc L U).filter (fun u => u % W = a)

def primeLocalMass (R : (p : ℕ) → Finset (ZMod p)) (p : ℕ) : ℝ :=
  ((R p).card : ℝ) / ((p : ℝ) - 1)

/-- The simultaneous reduced classes of the fixed wheel and local tests.
The root multiplicity stays outside the BV maximum. -/
theorem wheel_row_intersection (R : (p : ℕ) → Finset (ZMod p)) (s : Finset ℕ)
    {W a L U : ℕ} (ha : a < W) (haC : a.Coprime W) (hLU : L ≤ U)
    (hs : ∀ p ∈ s, p.Prime ∧ W.Coprime p) (hR : ∀ p ∈ s, ∀ v ∈ R p, v ≠ 0) :
    |intersectionMass (wheelRow W a L U) bvPrimeWeight (fun p u => (u : ZMod p) ∈ R p) s -
      (((U : ℝ) - L) / (W.totient : ℝ)) * ∏ p ∈ s, primeLocalMass R p| ≤
        (∏ p ∈ s, ((R p).card : ℝ)) * classError L U (W * s.prod id) := by
  let d := ∏ i : s, i.val
  have hd : d = ∏ p ∈ s, p := s.prod_attach id
  have hdpos : 0 < d := hd ▸ prod_pos (fun p hp => (hs p hp).1.pos)
  have hW : Nat.Coprime W d := by
    rw [hd]
    exact Nat.Coprime.prod_right fun p hp => (hs p hp).2
  have hpair : Pairwise (fun i j : s => Nat.Coprime i.val j.val) := by
    intro i j hij
    exact (Nat.coprime_primes (hs i i.property).1 (hs j j.property).1).mpr
      (fun h => hij (Subtype.ext h))
  let e := (ZMod.chineseRemainder hW).trans
    (RingEquiv.prodCongr (RingEquiv.refl (ZMod W)) (ZMod.prodEquivPi (fun i : s => i.val) hpair))
  let m := W * d
  have hm : 0 < m := Nat.mul_pos (Nat.zero_le a |>.trans_lt ha) hdpos
  let _ : NeZero m := ⟨hm.ne'⟩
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
  have hfib (u : ℕ) : (u : ZMod m) ∈ V ↔
      u % W = a ∧ ∀ p ∈ s, (u : ZMod p) ∈ R p := by
    rw [hmap, map_natCast]
    simp only [B, mem_product, mem_singleton, Fintype.mem_piFinset, Prod.fst_natCast,
      Prod.snd_natCast, Pi.natCast_apply]
    rw [ZMod.natCast_eq_natCast_iff, Subtype.forall]
    simp only [Nat.ModEq, Nat.mod_eq_of_lt ha]
  have hCop (v : ZMod m) (hv : v ∈ V) : v.val.Coprime m := by
    have h := hmap v |>.mp hv
    simp only [B, mem_product, mem_singleton, Fintype.mem_piFinset] at h
    have hUnit : IsUnit (e v) := Prod.isUnit_iff.mpr ⟨h.1 ▸
      ((ZMod.isUnit_iff_coprime a W).mpr haC), Pi.isUnit_iff.mpr (fun i => by
        let _ : Fact i.val.Prime := ⟨(hs i i.property).1⟩
        exact isUnit_iff_ne_zero.mpr (hR i i.property _ (h.2 i)))⟩
    apply (ZMod.isUnit_iff_coprime v.val m).mp
    rw [ZMod.natCast_zmod_val]
    exact e.symm_apply_apply v ▸ hUnit.map e.symm.toMonoidHom
  have hCard : V.card = ∏ p ∈ s, (R p).card := by
    simp only [V, card_map, B, card_product, card_singleton, one_mul, Fintype.card_piFinset]
    exact s.prod_attach (fun p => (R p).card)
  have hTot : (m.totient : ℝ) = (W.totient : ℝ) * ∏ p ∈ s, ((p : ℝ) - 1) := by
    have hTd (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) :
        (∏ p ∈ F, p).totient = ∏ p ∈ F, (p - 1) := by
      induction F using Finset.induction_on with
      | empty => simp
      | insert p F hp ih =>
        have hP := hF p (mem_insert_self ..)
        have hFF (q : ℕ) (hq : q ∈ F) := hF q (mem_insert_of_mem hq)
        have hC : p.Coprime (∏ q ∈ F, q) := Nat.Coprime.prod_right (fun q hq =>
          (Nat.coprime_primes hP (hFF q hq)).mpr (fun he => hp (he ▸ hq)))
        rw [prod_insert hp, prod_insert hp, Nat.totient_mul hC, Nat.totient_prime hP, ih hFF]
    change ((W * d).totient : ℝ) = _
    rw [Nat.totient_mul hW, hd, hTd s (fun p hp => (hs p hp).1), Nat.cast_mul, Nat.cast_prod]
    congr 1
    exact prod_congr rfl fun p hp => Nat.cast_sub (show 1 ≤ p from (hs p hp).1.one_lt.le)
  have hMass : intersectionMass (wheelRow W a L U) bvPrimeWeight
      (fun p u => (u : ZMod p) ∈ R p) s = ∑ v ∈ V, bvAPMass bvPrimeWeight L U m v.val := by
    calc
      _ = ∑ u ∈ (Ioc L U).filter (fun u : ℕ => (u : ZMod m) ∈ V), bvPrimeWeight u := by
        unfold intersectionMass
        apply sum_congr _ (fun _ _ => rfl)
        ext u
        simp only [wheelRow, mem_filter, hfib]
        exact and_assoc
      _ = _ := by
        rw [← sum_fiberwise_eq_sum_filter (Ioc L U) V (fun u : ℕ => (u : ZMod m))]
        apply sum_congr rfl
        intro v hv
        unfold bvAPMass
        apply sum_congr _ (fun _ _ => rfl)
        ext u
        have hEq : (u : ZMod m) = v ↔ u % m = v.val % m := by
          exact (show (u : ZMod m) = v ↔ (u : ZMod m) = (v.val : ZMod m) by
            rw [ZMod.natCast_zmod_val]).trans (ZMod.natCast_eq_natCast_iff u v.val m)
        simp only [mem_filter, hEq]
  have hMain : (((U : ℝ) - L) / W.totient) * ∏ p ∈ s, primeLocalMass R p =
      (V.card : ℝ) * (((U : ℝ) - L) / (m.totient : ℝ)) := by
    rw [hCard, hTot]
    simp only [primeLocalMass, prod_div_distrib, Nat.cast_prod]
    ring
  rw [hMass, hMain, ← nsmul_eq_mul, ← sum_const (s := V), ← sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ V, |bvAPMass bvPrimeWeight L U m v.val - (((U : ℝ) - L) / m.totient)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ V, classError L U m := sum_le_sum (fun v hv =>
      prime_class_error hLU (ZMod.val_lt v) (hCop v hv))
    _ = _ := by rw [sum_const, nsmul_eq_mul, hCard, Nat.cast_prod]; simp only [m, hd, id_eq]

end
end Chen39CofactorBVRows
