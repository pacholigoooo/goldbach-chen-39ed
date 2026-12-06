import Chen39GapSixStock
import Chen39SymmetricSquareSieve

namespace Chen39FermatWindow

open Finset Chen39RoughWitnessCount Chen39GapSixStock
open Chen39SymmetricSquareSieve (forms)
open private Chen39HyperbolaWeights.small_factor_if_two from Chen39HyperbolaWeights
open private Chen39GapSixStock.mem_failures from Chen39GapSixStock
open scoped Classical

noncomputable section

/-- The shift and the entire residue vector are chosen together. -/
def localWindow {s : ℕ} (a : Fin s → ℕ) (J : Finset (ℤ × (Fin s → ℤ))) (m r : ℕ) : Prop :=
  ∃ entry ∈ J, ∀ i, (a i : ZMod r) ^ ((m : ℤ)-1+entry.1).toNat = (entry.2 i : ZMod r)

def weakWindow {s : ℕ} (a : Fin s → ℕ) (J : Finset (ℤ × (Fin s → ℤ))) (z m : ℕ) : Prop :=
  (m ≤ z ∧ m.Prime) ∨
  (z < m ∧ z < m.minFac ∧ ∃ r, r.Prime ∧ r ∣ m ∧ localWindow a J m r)

theorem prime_accepts {s z m : ℕ} {a : Fin s → ℕ} {J : Finset (ℤ × (Fin s → ℤ))}
    (ha : ∀ i, 0 < a i ∧ a i ≤ z) (hJ : (0,fun _ => 1) ∈ J) (hm : m.Prime) :
    weakWindow a J z m := by
  by_cases h : m ≤ z
  · exact Or.inl ⟨h,hm⟩
  · have hz : z < m := by omega
    let _ : Fact m.Prime := ⟨hm⟩
    have hrough : z < m.minFac := by rwa [hm.minFac_eq]
    refine Or.inr ⟨hz,hrough,m,hm,dvd_refl _,(0,fun _ => 1),hJ,?_⟩
    intro i
    have hbase : (a i : ZMod m) ≠ 0 := by
      intro he
      exact (not_lt_of_ge (Nat.le_of_dvd (ha i).1 ((ZMod.natCast_eq_zero_iff ..).mp he)))
        ((ha i).2.trans_lt hz)
    have he : (((m : ℤ) - 1 + 0).toNat) = m-1 := by omega
    simpa only [he,Int.cast_one] using (ZMod.pow_card_sub_one_eq_one hbase)

theorem orbit_class {G : Type*} [Group G] {g b : G} {u v : ℕ}
    (hu : g^u=b) (hv : g^v=b) : u ≡ v [MOD orderOf g] :=
  pow_eq_pow_iff_modEq.mp (hu.trans hv.symm)

/-- Only the shifted positive integers use this mask. Allowing either ordering
of a factorisation includes a pair of equal prime factors. -/
def pairMask (A : ℕ → Prop) (t : ℕ) : Prop :=
  t=1 ∨ A t ∨ ∃ a b, A a ∧ A b ∧ a*b=t

theorem pair_prime {t : ℕ} (ht : 2 ≤ t) :
    pairMask Nat.Prime t ↔ t.primeFactorsList.length ≤ 2 := by
  constructor
  · rintro (h | hp | ⟨a,b,ha,hb,rfl⟩)
    · omega
    · simp [Nat.primeFactorsList_prime hp]
    · exact (ha.mul_isAlmostPrime_two hb).2.le
  · intro h
    by_cases hp : t.Prime
    · exact Or.inr (Or.inl hp)
    obtain ⟨a,ha,hb⟩ := Chen39HyperbolaWeights.small_factor_if_two ht hp h
    obtain ⟨hd,ha',_⟩ := mem_filter.mp ha
    exact Or.inr (Or.inr ⟨a,t/a,ha',hb,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1⟩)

theorem pair_mono {A B : ℕ → Prop} (h : ∀ t, A t → B t) {t : ℕ} :
    pairMask A t → pairMask B t := by
  rintro (h₁ | h₂ | ⟨a,b,ha,hb,he⟩)
  · exact Or.inl h₁
  · exact Or.inr (Or.inl (h t h₂))
  · exact Or.inr (Or.inr ⟨a,b,h a ha,h b hb,he⟩)

/-- The finite divisibility closure may also include 0. -/
def sites (B : ℕ) (A : ℕ → Prop) : Finset ℕ :=
  (range (B+1)).filter fun t => ∃ e, A e ∧ ¬ e.Prime ∧ e ∣ t

theorem divisor_off {A : ℕ → Prop} {B t e : ℕ} (ht : t ≤ B) (hoff : t ∉ sites B A)
    (hd : e ∣ t) (ha : A e) : e.Prime := by
  by_contra h
  exact hoff (mem_filter.mpr ⟨mem_range.mpr (by omega),e,ha,h,hd⟩)

theorem pair_off {A : ℕ → Prop} {t B : ℕ} (ht : t ≤ B) (hoff : t ∉ sites B A) :
    pairMask A t → pairMask Nat.Prime t := by
  rintro (h | h | ⟨a,b,ha,hb,he⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl (divisor_off ht hoff (dvd_refl _) h))
  · exact Or.inr (Or.inr ⟨a,b,divisor_off ht hoff (he ▸ dvd_mul_right ..) ha,
      divisor_off ht hoff (he ▸ dvd_mul_left ..) hb,he⟩)

def chenMask (A : ℕ → Prop) (t : ℕ) : Prop := A t ∧ pairMask A (t+2)

def rows (n : ℕ) (A : ℕ → Prop) : Finset ℕ :=
  (range (n+1)).filter fun q => chenMask A (n-q) ∧ chenMask A q ∧ chenMask A (q+6)

theorem true_chen (t : ℕ) : chenMask Nat.Prime t ↔ chen t :=
  and_congr_right fun _ => pair_prime (by omega)

theorem true_hit (n : ℕ) : (rows n Nat.Prime).Nonempty ↔ originalHit n := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨hr,hp,hq,ht⟩ := mem_filter.mp hq
    have hq' : q ≤ n := by simpa using hr
    have he : n-(n-q)=q := by omega
    refine ⟨n-q,mem_range.mpr (by omega),(true_chen _).mp hp,?_⟩
    rw [he]
    exact ⟨(true_chen _).mp hq,(true_chen _).mp ht⟩
  · rintro ⟨p,hr,hp,hq,ht⟩
    have hp' : p ≤ n := by simpa using hr
    have he : n-(n-p)=p := by omega
    refine ⟨n-p,mem_filter.mpr ⟨mem_range.mpr (by omega),?_,(true_chen _).mpr hq,
      (true_chen _).mpr ht⟩⟩
    rw [he]
    exact (true_chen _).mpr hp

theorem rows_enlarge (n : ℕ) {A : ℕ → Prop} (ha : ∀ t, t.Prime → A t) :
    rows n Nat.Prime ⊆ rows n A := by
  have h (t : ℕ) (hc : chenMask Nat.Prime t) : chenMask A t := ⟨ha _ hc.1,pair_mono ha hc.2⟩
  intro q hq
  obtain ⟨hr,hp,hq,ht⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hr,h _ hp,h _ hq,h _ ht⟩

def damaged (n : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (univ : Finset (Fin 6)).biUnion fun i => (range (n+1)).filter fun q => forms n q i ∈ D

theorem damaged_card (n : ℕ) (D : Finset ℕ) : (damaged n D).card ≤ 6*D.card := by
  have hi (i : Fin 6) : ((range (n+1)).filter fun q => forms n q i ∈ D).card ≤ D.card := by
    apply card_le_card_of_injOn (fun q => forms n q i)
    · exact fun _ h => (mem_filter.mp h).2
    · intro x hx y hy he
      have hx' := mem_range.mp (mem_filter.mp hx).1
      have hy' := mem_range.mp (mem_filter.mp hy).1
      fin_cases i <;> simp [forms] at he <;> omega
  calc _ ≤ ∑ i : Fin 6, ((range (n+1)).filter fun q => forms n q i ∈ D).card := card_biUnion_le
       _ ≤ ∑ _i : Fin 6, D.card := sum_le_sum (fun i _ => hi i)
       _ = _ := by simp

theorem spurious_rows (n B : ℕ) (hB : n+8 ≤ B) (A : ℕ → Prop) :
    rows n A \ rows n Nat.Prime ⊆ damaged n (sites B A) := by
  intro q h
  obtain ⟨hq,hn⟩ := mem_sdiff.mp h
  obtain ⟨hr,hp,hq,ht⟩ := mem_filter.mp hq
  have hqn := mem_range.mp hr
  by_contra hclean
  have hf (i : Fin 6) : forms n q i ∉ sites B A := fun h =>
    hclean (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hr,h⟩⟩)
  have hterm (t : ℕ) (hbound : t+2 ≤ B) (h₁ : t ∉ sites B A) (h₂ : t+2 ∉ sites B A)
      (hm : chenMask A t) : chenMask Nat.Prime t :=
    ⟨divisor_off (by omega) h₁ (dvd_refl _) hm.1,pair_off hbound h₂ hm.2⟩
  exact hn (mem_filter.mpr ⟨hr,hterm _ (by omega) (hf 0) (hf 1) hp,
    hterm _ (by omega) (hf 2) (hf 3) hq,hterm _ (by omega) (hf 4) (hf 5) ht⟩)

theorem row_error (n B : ℕ) (hB : n+8 ≤ B) (A : ℕ → Prop) :
    (rows n A).card ≤ (rows n Nat.Prime).card+6*(sites B A).card := by
  have he := (card_le_card (spurious_rows n B hB A)).trans (damaged_card ..)
  have hu : rows n A ⊆ rows n Nat.Prime ∪ (rows n A \ rows n Nat.Prime) :=
    fun q h => by by_cases ht : q ∈ rows n Nat.Prime <;> simp [ht,h]
  exact (card_le_card hu).trans ((card_union_le ..).trans (Nat.add_le_add_left he _))

theorem above_error {n B : ℕ} (hB : n+8 ≤ B) {A : ℕ → Prop}
    (h : 6*(sites B A).card < (rows n A).card) : originalHit n := by
  apply (true_hit n).mp
  apply card_pos.mp
  have := row_error n B hB A
  omega

/-- A nontrivial additive image order divides the rough modulus. -/
theorem long_period {m z d L : ℕ} (hrough : z < m.minFac) (hd : d ∣ m)
    (hpos : 2 ≤ d) (hL : L ≤ z) : L < d :=
  hL.trans_lt (hrough.trans_le (Nat.minFac_le_of_dvd hpos hd))

theorem equal_short_indices {d L i j : ℕ} (hi : i<L) (hj : j<L) (hL : L≤d) :
    i ≡ j [MOD d] ↔ i=j := by
  simp [Nat.ModEq,Nat.mod_eq_of_lt (hi.trans_le hL),Nat.mod_eq_of_lt (hj.trans_le hL)]

/-- Only the diagonal survives after averaging a short squared Fourier sum. -/
theorem diagonal_pairs (d L : ℕ) (hL : L ≤ d) :
    (((range L) ×ˢ (range L)).filter (fun t => t.1 ≡ t.2 [MOD d])).card = L := by
  have he : (((range L) ×ˢ (range L)).filter (fun t => t.1 ≡ t.2 [MOD d])) =
      (range L).image (fun i => (i,i)) := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨hab,hm⟩ := mem_filter.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      have heq : a = b := (equal_short_indices (mem_range.mp ha) (mem_range.mp hb) hL).mp hm
      subst b
      exact mem_image.mpr ⟨a,ha,rfl⟩
    · intro h
      obtain ⟨i,hi,he⟩ := mem_image.mp h
      cases he
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hi⟩,Nat.ModEq.refl _⟩
  rw [he,card_image_of_injOn (fun _ _ _ _ h => congrArg Prod.fst h),card_range]

theorem small_prime_split {p z a b : ℕ} (hp : p.Prime) (hz : p ≤ z) (hd : p ∣ a*b)
    (ha : a.Prime ∨ z<a.minFac) (hb : b.Prime ∨ z<b.minFac) : a=p ∨ b=p := by
  have isolate (t : ℕ) (h : p ∣ t) (ht : t.Prime ∨ z<t.minFac) : t=p := by
    rcases ht with ht|ht
    · exact ((Nat.prime_dvd_prime_iff_eq hp ht).mp h).symm
    · have := Nat.minFac_le_of_dvd hp.two_le h
      omega
  rcases hp.dvd_mul.mp hd with h|h
  · exact Or.inl (isolate a h ha)
  · exact Or.inr (isolate b h hb)

/-- A false composite factor d is charged once for each positive multiple. -/
theorem divisor_charge (B : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ t ∈ range B, ∑ d ∈ D, if d ∣ t+1 then w d else 0) =
      ∑ d ∈ D, ((B/d : ℕ) : ℝ)*w d := by
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [←sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]

theorem coordinate_charge {n B : ℕ} (hB : n+8 ≤ B) (i : Fin 6)
    (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    (∑ q ∈ range (n+1), w (forms n q i)) ≤ ∑ t ∈ range (B+1), w t := by
  let f := fun q => forms n q i
  let Q := range (n+1)
  have hsub : Q.image f ⊆ range (B+1) := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    have hqn := mem_range.mp hq
    apply mem_range.mpr
    fin_cases i <;> simp [f,forms] <;> omega
  calc _ = ∑ t ∈ Q.image f, w t := by
         rw [sum_image]
         intro x hx y hy he
         have hx' := mem_range.mp hx
         have hy' := mem_range.mp hy
         fin_cases i <;> simp [f,forms] at he <;> omega
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hw t)

/-- Six possibly overlapping coordinate charges also transfer for soft weights. -/
theorem soft_row_error {n B : ℕ} (hB : n+8 ≤ B) (score truth : ℕ → ℝ)
    (debt : Fin 6 → ℕ → ℝ) (hpos : ∀ i t, 0 ≤ debt i t)
    (hterm : ∀ q ∈ range (n+1), score q - truth q ≤ ∑ i, debt i (forms n q i)) :
    (∑ q ∈ range (n+1), score q) - (∑ q ∈ range (n+1), truth q) ≤
      ∑ i, ∑ t ∈ range (B+1), debt i t := by
  rw [←sum_sub_distrib]
  apply (sum_le_sum hterm).trans
  rw [sum_comm]
  exact sum_le_sum (fun i _ => coordinate_charge hB i (debt i) (hpos i))

theorem frozen_of_counts (A : ℕ → ℕ → Prop)
    (h : powerSaving (fun X => failures X
      (fun n => 6*(sites (2*X+8) (A X)).card < (rows n (A X)).card))) :
    powerSaving (fun X => failures X originalHit) := by
  obtain ⟨δ,C,hδ,hδ',hC,Y,hh⟩ := h
  refine ⟨δ,C,hδ,hδ',hC,Y,fun X hX => ?_⟩
  apply le_trans _ (hh X hX)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hI,hm,hno⟩ := Chen39GapSixStock.mem_failures.mp hn
  have hupper := (mem_Icc.mp hI).2
  exact Chen39GapSixStock.mem_failures.mpr ⟨hI,hm,fun hpass => hno (above_error (by omega) hpass)⟩

/-- Transfer to the literal task, including the decidable filter used by its source. -/
theorem official_of_counts (A : ℕ → ℕ → Prop)
    (h : powerSaving (fun X => failures X
      (fun n => 6*(sites (2*X+8) (A X)).card < (rows n (A X)).card))) :
    Sol39Chen.FrozenRightBound := by
  obtain ⟨δ,C,hδ,hδ',hC,Y,hh⟩ := frozen_of_counts A h
  refine ⟨δ,C,hδ,hδ',hC,Y,fun X hX => ?_⟩
  apply le_trans _ (hh X hX)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hI,hm,hno⟩ := mem_filter.mp hn
  exact Chen39GapSixStock.mem_failures.mpr ⟨hI,hm,fun hit => hno hit⟩

end
end Chen39FermatWindow
