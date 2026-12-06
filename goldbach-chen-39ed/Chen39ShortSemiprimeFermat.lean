import Chen39PrimeParitySupply

namespace Chen39ShortSemiprimeFermat

open Finset Chen39FermatWindow Chen39GapSixStock
open scoped Classical

noncomputable section

def passes (a m : ℕ) : Prop := a ^ (m-1) ≡ 1 [MOD m]

theorem prime_passes {a s : ℕ} (hs : s.Prime) (ha : ¬s ∣ a) : passes a s := by
  have h := Nat.ModEq.pow_totient (hs.coprime_iff_not_dvd.mpr ha).symm
  simpa only [passes, Nat.totient_prime hs] using h

/-- On m = r*s, the exponent on the prime factor s reduces to r-1. -/
theorem reduced_exponent {a r s : ℕ} (hr : 0 < r) (hs : s.Prime) (ha : ¬s ∣ a)
    (hm : passes a (r*s)) : a^(r-1) ≡ 1 [MOD s] := by
  have hd := Nat.ModEq.of_dvd (dvd_mul_left s r) hm
  have he : (s-1)*r + r = r*s := by
    rw [Nat.mul_comm (s-1) r, ←Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hs.one_le]
  have h : r*s-1 = (s-1)*r+(r-1) := by omega
  rw [h, pow_add, pow_mul] at hd
  have hf : a^(s-1) ≡ 1 [MOD s] := prime_passes hs ha
  have hpow : (a^(s-1))^r ≡ 1 [MOD s] := by simpa only [one_pow] using hf.pow r
  have hc : (a^(s-1))^r * a^(r-1) ≡ a^(r-1) [MOD s] := by
    simpa only [one_mul] using hpow.mul_right (a^(r-1))
  exact hc.symm.trans hd

/-- In a finite scale range even one fixed base rules out every short false point. -/
theorem rejects_of_small_power {a r s : ℕ} (ha : 2 ≤ a) (hr : r.Prime) (hs : s.Prime)
    (hsa : ¬s ∣ a) (hsize : a^(r-1)-1 < s) : ¬ passes a (r*s) := by
  intro hp
  have hd := (reduced_exponent hr.pos hs hsa hp).symm.dvd'
  have hpos : 1 < a^(r-1) := one_lt_pow₀ (by omega) (by have := hr.two_le; omega)
  exact (Nat.le_of_dvd (by omega) hd).not_gt hsize

def shortPrimes (R : ℕ) : Finset ℕ := (range (R+1)).filter Nat.Prime

def largeFactors (T N : ℕ) : Finset ℕ := N.primeFactors.filter (T ≤ ·)

/-- Every passing short semiprime lies in this family shared by all targets. -/
def exceptionalValues (a R T : ℕ) : Finset ℕ :=
  (shortPrimes R).biUnion fun r =>
    (largeFactors T (a^(r-1)-1)).image (fun s => r*s)

theorem collision_mem {a r s R T : ℕ} (ha : 2 ≤ a) (hr : r.Prime) (hs : s.Prime)
    (hR : r ≤ R) (hT : T ≤ s) (hsa : ¬s ∣ a) (hp : passes a (r*s)) :
    r*s ∈ exceptionalValues a R T := by
  have hd := (reduced_exponent hr.pos hs hsa hp).symm.dvd'
  have hpos : 1 < a^(r-1) := one_lt_pow₀ (by omega) (by have := hr.two_le; omega)
  apply mem_biUnion.mpr
  refine ⟨r, mem_filter.mpr ⟨mem_range.mpr (by omega),hr⟩, mem_image.mpr ⟨s,?_,rfl⟩⟩
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hs,hd,by omega⟩,hT⟩

theorem collision_card (a R T : ℕ) :
    (exceptionalValues a R T).card ≤
      ∑ r ∈ shortPrimes R, (largeFactors T (a^(r-1)-1)).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem large_factor_product {T N : ℕ} (hn : 0 < N) :
    T^(largeFactors T N).card ≤ N := by
  have hprod : (∏ p ∈ largeFactors T N, p) ∣ N :=
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd N)
  calc
    _ = ∏ _p ∈ largeFactors T N, T := by simp only [prod_const]
    _ ≤ ∏ p ∈ largeFactors T N, p := prod_le_prod fun _ hp => (mem_filter.mp hp).2
    _ ≤ N := Nat.le_of_dvd hn hprod

/-- The number of distinct simultaneous roots bounds the number of possible small bases. -/
theorem root_set_card {s e : ℕ} [Fact s.Prime] (he : 0 < e)
    (S : Finset (ZMod s)) (h : ∀ x ∈ S, x^e = 1) : S.card ≤ e := by
  have ht : S ⊆ (Polynomial.nthRoots e (1 : ZMod s)).toFinset :=
    fun x hx => Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots he).mpr (h x hx))
  exact (card_le_card ht).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots e (1 : ZMod s)))

theorem two_axes_card {S E : Finset ℕ} {u w : ℕ → ℕ}
    (hu : Set.InjOn u S) (hw : Set.InjOn w S) (hc : ∀ q ∈ S, u q ∈ E ∨ w q ∈ E) :
    S.card ≤ 2*E.card := by
  let U := S.filter fun q => u q ∈ E
  let W := S.filter fun q => w q ∈ E
  have hs : S ⊆ U ∪ W := by
    intro q hq
    exact mem_union.mpr ((hc q hq).imp (fun h => mem_filter.mpr ⟨hq,h⟩)
      (fun h => mem_filter.mpr ⟨hq,h⟩))
  have hU : U.card ≤ E.card := card_le_card_of_injOn u
    (fun _ h => (mem_filter.mp h).2) (hu.mono (filter_subset _ _))
  have hW : W.card ≤ E.card := card_le_card_of_injOn w
    (fun _ h => (mem_filter.mp h).2) (hw.mono (filter_subset _ _))
  have hsum := (card_le_card hs).trans (card_union_le U W)
  omega

theorem original_hit_of_gate_count {n : ℕ} {tested E : Finset ℕ} {u w : ℕ → ℕ}
    (hu : Set.InjOn u tested) (hw : Set.InjOn w tested)
    (hc : ∀ q ∈ tested, q ∈ rows n Nat.Prime ∨ u q ∈ E ∨ w q ∈ E)
    (hlarge : 2*E.card < tested.card) : originalHit n := by
  by_contra hno
  apply hlarge.not_ge
  exact two_axes_card hu hw fun q hq =>
    (hc q hq).resolve_left (fun h => hno ((true_hit n).mp ⟨q,h⟩))

end

#print axioms prime_passes
#print axioms reduced_exponent
#print axioms rejects_of_small_power
#print axioms collision_mem
#print axioms collision_card
#print axioms large_factor_product
#print axioms root_set_card
#print axioms two_axes_card
#print axioms original_hit_of_gate_count

end Chen39ShortSemiprimeFermat
