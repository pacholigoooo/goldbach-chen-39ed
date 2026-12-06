import Chen39CaiCRT
import Chen39JointRightWheel

/-! The two right branches in the common cofactor coordinate. A choice of a
branch is global across the sieving primes. -/

namespace Chen39HardPairLocal

open Finset QuantRowsToJoint39FourMoment

def qA (u : ℕ) : ℕ := 5 * u - 8
def qB (u : ℕ) : ℕ := 5 * u - 2

/-- Modulo 7, all six unstripped forms must avoid zero. -/
def goodSeven (n q : ℕ) : Prop :=
  q % 7 ≠ 0 ∧ (q + 2) % 7 ≠ 0 ∧ (q + 6) % 7 ≠ 0 ∧ (q + 8) % 7 ≠ 0 ∧
    n % 7 ≠ q % 7 ∧ (n + 2) % 7 ≠ q % 7

theorem same_u_rows {u : ℕ} (hu : 2 ≤ u) :
    (qA u % 1050 = 347 ↔ u % 210 = 71) ∧
    (qA u % 1050 = 647 ↔ u % 210 = 131) ∧
    (qB u % 1050 = 353 ↔ u % 210 = 71) ∧
    (qB u % 1050 = 653 ↔ u % 210 = 131) := by
  unfold qA qB
  omega

theorem branch_b_outside_old_rows (u : ℕ) :
    qB u % 1050 ∉ Chen39JointRightWheel.wheels := by
  simp only [Chen39JointRightWheel.wheels,mem_insert,mem_singleton]
  unfold qB
  omega

theorem local_pair_71 {n u : ℕ} (hu : u % 210 = 71) :
    (goodSeven n (qA u) ∧ goodSeven n (qB u)) ↔ n % 7 = 0 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
  unfold goodSeven qA qB
  omega

theorem local_pair_131 {n u : ℕ} (hu : u % 210 = 131) :
    (goodSeven n (qA u) ∧ goodSeven n (qB u)) ↔ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
  unfold goodSeven qA qB
  omega

theorem local_pair_cover (n : ℕ) :
    (∃ u : ℕ, (u % 210 = 71 ∨ u % 210 = 131) ∧ goodSeven n (qA u) ∧ goodSeven n (qB u)) ↔
      n % 7 = 0 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
  constructor
  · rintro ⟨u,hu,hA,hB⟩
    rcases hu with hu | hu
    · have h := (local_pair_71 hu).mp ⟨hA,hB⟩
      omega
    · have h := (local_pair_131 hu).mp ⟨hA,hB⟩
      omega
  · rintro (h | h | h | h)
    · exact ⟨71,Or.inl (by decide),(local_pair_71 (by decide : 71 % 210 = 71)).mpr (Or.inl h)⟩
    · exact ⟨131,Or.inr (by decide),(local_pair_131 (by decide : 131 % 210 = 131)).mpr (Or.inl h)⟩
    · exact ⟨71,Or.inl (by decide),(local_pair_71 (by decide : 71 % 210 = 71)).mpr (Or.inr (Or.inl h))⟩
    · exact ⟨71,Or.inl (by decide),(local_pair_71 (by decide : 71 % 210 = 71)).mpr (Or.inr (Or.inr h))⟩

theorem left_shift_25_iff {n u : ℕ} (hu : u % 5 = 1) (hq : qB u ≤ n) :
    25 ∣ n - qB u + 2 ↔ n % 25 = 1 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold qB at *
  omega

/-- Among three lifts separated by 42, one preserves all mod-6 and mod-7
tests and avoids both the zero cofactor and the extra left factor five. -/
theorem lift_avoids_extra_five (n u : ℕ) :
    ∃ v, (v = u ∨ v = u + 42 ∨ v = u + 84) ∧ v % 42 = u % 42 ∧
      v % 5 ≠ 0 ∧ (n + 4) % 25 ≠ (5 * v) % 25 := by
  have h :
      (u % 5 ≠ 0 ∧ (n + 4) % 25 ≠ (5 * u) % 25) ∨
      ((u + 42) % 5 ≠ 0 ∧ (n + 4) % 25 ≠ (5 * (u + 42)) % 25) ∨
      ((u + 84) % 5 ≠ 0 ∧ (n + 4) % 25 ≠ (5 * (u + 84)) % 25) := by omega
  rcases h with h | h | h
  · exact ⟨u,Or.inl rfl,rfl,h⟩
  · exact ⟨u + 42,Or.inr (Or.inl rfl),by omega,h⟩
  · exact ⟨u + 84,Or.inr (Or.inr rfl),by omega,h⟩

theorem mod_42_preserves_seven {n u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) (h : u % 42 = v % 42) :
    (goodSeven n (qA u) ↔ goodSeven n (qA v)) ∧
    (goodSeven n (qB u) ↔ goodSeven n (qB v)) := by
  unfold goodSeven qA qB
  omega

/-- In the v = 5u coordinate. At primes above five the same roots apply
if an integer companion was divided by its forced factor five. -/
def rootsA (n p : ℕ) : Finset (ZMod p) :=
  {0, 2, 6, 8, (n : ZMod p) + 8, (n : ZMod p) + 10}

def rootsB (n p : ℕ) : Finset (ZMod p) :=
  {0, 2, -4, -6, (n : ZMod p) + 2, (n : ZMod p) + 4}

private theorem rootsA_map (n p : ℕ) :
    rootsA n p = (ChenSixRoughWindow.rawRoots n p).map
      ((Equiv.addRight (8 : ZMod p)).toEmbedding) := by
  simp only [rootsA,ChenSixRoughWindow.rawRoots,map_insert,map_singleton,
    Equiv.toEmbedding_apply,Equiv.coe_addRight,zero_add,neg_add_cancel]
  rw [show (-2 : ZMod p) + 8 = 6 by ring,show (-6 : ZMod p) + 8 = 2 by ring,
    show (n : ZMod p) + 2 + 8 = (n : ZMod p) + 10 by ring]
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

private theorem rootsB_map (n p : ℕ) :
    rootsB n p = (ChenSixRoughWindow.rawRoots n p).map
      ((Equiv.addRight (2 : ZMod p)).toEmbedding) := by
  simp only [rootsB,ChenSixRoughWindow.rawRoots,map_insert,map_singleton,
    Equiv.toEmbedding_apply,Equiv.coe_addRight,zero_add,neg_add_cancel]
  rw [show (-6 : ZMod p) + 2 = -4 by ring,show (-8 : ZMod p) + 2 = -6 by ring,
    show (n : ZMod p) + 2 + 2 = (n : ZMod p) + 4 by ring]
  ext z
  simp only [mem_insert,mem_singleton]
  tauto

theorem root_sizes (n p : ℕ) (hp : 7 < p) :
    (rootsA n p).card = (rightRoots n p).card ∧ (rootsB n p).card = (rightRoots n p).card := by
  rw [rightRoots,ite_eq_left hp,rootsA_map,rootsB_map,card_map,card_map]
  exact ⟨rfl,rfl⟩

private theorem avoid_translate {p : ℕ} {R : Finset (ZMod p)} {j z x : ZMod p}
    (hx : z = x + j) :
    z ∉ R.map ((Equiv.addRight j).toEmbedding) ↔ x ∉ R := by
  rw [hx,not_iff_not,mem_map]
  constructor
  · rintro ⟨v,hv,he⟩
    change v + j = x + j at he
    exact (add_right_cancel he) ▸ hv
  · intro hx'
    exact ⟨x,hx',rfl⟩

theorem physical_root_tests {n p u : ℕ} (hu : 2 ≤ u) :
    ((5 : ZMod p) * (u : ZMod p) ∉ rootsA n p ↔
      (qA u : ZMod p) ∉ ChenSixRoughWindow.rawRoots n p) ∧
    ((5 : ZMod p) * (u : ZMod p) ∉ rootsB n p ↔
      (qB u : ZMod p) ∉ ChenSixRoughWindow.rawRoots n p) := by
  rw [rootsA_map,rootsB_map]
  have hA : qA u + 8 = 5 * u := by unfold qA; omega
  have hB : qB u + 2 = 5 * u := by unfold qB; omega
  exact ⟨avoid_translate (by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
      congrArg (fun t : ℕ => (t : ZMod p)) hA.symm),
    avoid_translate (by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
        congrArg (fun t : ℕ => (t : ZMod p)) hB.symm)⟩

theorem dvd_strip_five_iff {p t : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    p ∣ ChenAllResidueRows.stripFive t ↔ p ∣ t := by
  unfold ChenAllResidueRows.stripFive
  split_ifs with ht
  · have h5 : ¬ p ∣ 5 := fun h => (not_le_of_gt hp5) (Nat.le_of_dvd (by decide) h)
    have he : 5 * (t / 5) = t := Nat.mul_div_cancel' ht
    conv_rhs => rw [← he]
    simp only [hp.dvd_mul,h5,false_or]
  · rfl

/-- Actual cofactor classes passing one set of roots at a prime. -/
def residues (p : ℕ) (R : Finset (ZMod p)) : Finset (ZMod p) :=
  if h : p.Prime then
    let _ : NeZero p := ⟨h.ne_zero⟩
    univ.filter (fun u => (5 : ZMod p) * u ∉ R)
  else ∅

theorem mem_residues {p : ℕ} (hp : p.Prime) {R : Finset (ZMod p)} {u : ZMod p} :
    u ∈ residues p R ↔ (5 : ZMod p) * u ∉ R := by
  simp [residues,hp]

theorem residues_card {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) (R : Finset (ZMod p)) :
    (residues p R).card = p - R.card := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hFive : (5 : ZMod p) ≠ 0 := by
    intro hz
    apply (not_le_of_gt hp5)
    exact Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 5 p).mp (by exact_mod_cast hz))
  let e := Equiv.mulLeft₀ (5 : ZMod p) hFive
  have he : (residues p R).map e.toEmbedding = univ \ R := by
    ext z
    rw [mem_map,mem_sdiff]
    simp only [mem_univ,true_and,Equiv.toEmbedding_apply,mem_residues hp]
    change (∃ v, e v ∉ R ∧ e v = z) ↔ z ∉ R
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hz
      exact ⟨e.symm z,by simpa using hz,e.apply_symm_apply z⟩
  rw [← card_map e.toEmbedding,he,card_sdiff_of_subset (subset_univ R),card_univ,ZMod.card]

private theorem zero_in_A (n p : ℕ) : (0 : ZMod p) ∈ rootsA n p := by simp [rootsA]
private theorem zero_in_B (n p : ℕ) : (0 : ZMod p) ∈ rootsB n p := by simp [rootsB]

def passes (n : ℕ) (s : Finset ℕ) (a u : ℕ) : Prop :=
  u % 210 = a ∧
    ((∀ p ∈ s, (5 : ZMod p) * (u : ZMod p) ∉ rootsA n p) ∨
      (∀ p ∈ s, (5 : ZMod p) * (u : ZMod p) ∉ rootsB n p))

/-- Counting the union over a fixed cofactor wheel. Each global survivor
passes the same branch at every prime. -/
theorem crt_union (n : ℕ) (s : Finset ℕ) {a : ℕ} (ha : a < 210) (haC : a.Coprime 210)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 < p ∧ (210 : ℕ).Coprime p) :
    let d := 210 * ∏ p ∈ s, p
    ∃ V : Finset (ZMod d),
      V.card + (∏ p ∈ s, (p - (rootsA n p ∪ rootsB n p).card)) =
        2 * (∏ p ∈ s, (p - (rightRoots n p).card)) ∧
      (∀ v ∈ V, v.val.Coprime d) ∧
      ∀ t : ℕ, (t : ZMod d) ∈ V ↔ passes n s a t := by
  intro d
  have hp' (p : ℕ) (hp : p ∈ s) : p.Prime ∧ (210 : ℕ).Coprime p :=
    ⟨(hs p hp).1,(hs p hp).2.2⟩
  have hD : 0 < d := Nat.mul_pos (by decide) (prod_pos (fun p hp => (hs p hp).1.pos))
  let _ : NeZero d := ⟨hD.ne'⟩
  have lift (R : (p : ℕ) → Finset (ZMod p)) (hR : ∀ p ∈ s, (0 : ZMod p) ∈ R p) :
      ∃ V : Finset (ZMod d), V.card = (∏ p ∈ s, (p - (R p).card)) ∧
        (∀ v ∈ V, v.val.Coprime d) ∧
        ∀ t : ℕ, (t : ZMod d) ∈ V ↔ t % 210 = a ∧
          ∀ p ∈ s, (5 : ZMod p) * (t : ZMod p) ∉ R p := by
    have hz (p : ℕ) (hp : p ∈ s) (v : ZMod p) (hv : v ∈ residues p (R p)) : v ≠ 0 := by
      rintro rfl
      exact ((mem_residues (hs p hp).1).mp hv) (by simpa using hR p hp)
    obtain ⟨V,hCard,hC,hF⟩ := Chen39CaiCRT.crt_classes (fun p => residues p (R p))
      s ha haC hp' hz
    refine ⟨V,hCard.trans (prod_congr rfl (fun p hp =>
      residues_card (hs p hp).1 (by have := (hs p hp).2.1; omega) (R p))),hC,?_⟩
    intro t
    rw [hF]
    apply and_congr_right
    intro _
    exact forall₂_congr (fun p hp => mem_residues (hs p hp).1)
  obtain ⟨A,hA,hAc,hAm⟩ := lift (rootsA n) (fun p _ => zero_in_A n p)
  obtain ⟨B,hB,hBc,hBm⟩ := lift (rootsB n) (fun p _ => zero_in_B n p)
  obtain ⟨I,hI,_,hIm⟩ := lift (fun p => rootsA n p ∪ rootsB n p)
    (fun p _ => mem_union_left _ (zero_in_A n p))
  have hInter : A ∩ B = I := by
    ext v
    rw [← ZMod.natCast_zmod_val v,mem_inter,hAm,hBm,hIm]
    simp only [mem_union,not_or,forall_and]
    tauto
  have h₁ : A.card = (∏ p ∈ s, (p - (rightRoots n p).card)) :=
    hA.trans (prod_congr rfl (fun p hp => congrArg (p - ·) (root_sizes n p (hs p hp).2.1).1))
  have h₂ : B.card = (∏ p ∈ s, (p - (rightRoots n p).card)) :=
    hB.trans (prod_congr rfl (fun p hp => congrArg (p - ·) (root_sizes n p (hs p hp).2.1).2))
  refine ⟨A ∪ B,?_,?_,?_⟩
  · rw [← hI,← hInter,card_union_add_card_inter,h₁,h₂,two_mul]
  · intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact hAc v hv
    · exact hBc v hv
  · intro t
    rw [mem_union,hAm,hBm,passes]
    tauto

open scoped Classical in
/-- Reduced progression estimates pass to the union of two complete
branches with one error term per surviving class. This also applies to
ordinary logarithmic prime weights on the cofactor. -/
theorem weighted_crt_union (n : ℕ) (s J : Finset ℕ) (w : ℕ → ℝ) {a : ℕ}
    (ha : a < 210) (haC : a.Coprime 210)
    (hs : ∀ p ∈ s, p.Prime ∧ 7 < p ∧ (210 : ℕ).Coprime p) {M E : ℝ} :
    let d := 210 * ∏ p ∈ s, p
    (∀ b < d, b.Coprime d → |(∑ t ∈ J, if t % d = b then w t else 0) - M| ≤ E) →
    ∃ K : ℕ, K + (∏ p ∈ s, (p - (rootsA n p ∪ rootsB n p).card)) =
        2 * (∏ p ∈ s, (p - (rightRoots n p).card)) ∧
      |(∑ t ∈ J, if passes n s a t then w t else 0) - (K : ℝ) * M| ≤ (K : ℝ) * E := by
  classical
  intro d hE
  have hd : 0 < d := Nat.mul_pos (by decide) (prod_pos fun p hp => (hs p hp).1.pos)
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨V,hCount,hV,hPass⟩ := crt_union n s ha haC hs
  have hSum : (∑ t ∈ J, if passes n s a t then w t else 0) =
      ∑ v ∈ V, ∑ t ∈ J, if t % d = v.val then w t else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    have he (v : ZMod d) : t % d = v.val ↔ (t : ZMod d) = v := by
      simpa only [ZMod.natCast_zmod_val,Nat.ModEq,Nat.mod_eq_of_lt (ZMod.val_lt v)] using
        (ZMod.natCast_eq_natCast_iff t v.val d).symm
    simp_rw [he]
    by_cases ht : (t : ZMod d) ∈ V
    · rw [ite_eq_left ((hPass t).mp ht)]
      simp [ht]
    · rw [ite_eq_right (fun hp => ht ((hPass t).mpr hp))]
      simp [ht]
  refine ⟨V.card,hCount,?_⟩
  rw [hSum,show (V.card : ℝ) * M = ∑ _v ∈ V, M by simp,← sum_sub_distrib]
  calc _ ≤ ∑ v ∈ V, |(∑ t ∈ J, if t % d = v.val then w t else 0) - M| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _v ∈ V, E := sum_le_sum fun v hv => hE v.val (ZMod.val_lt v) (hV v hv)
    _ = _ := by simp

#print axioms same_u_rows
#print axioms branch_b_outside_old_rows
#print axioms local_pair_cover
#print axioms left_shift_25_iff
#print axioms lift_avoids_extra_five
#print axioms physical_root_tests
#print axioms crt_union
#print axioms weighted_crt_union

end Chen39HardPairLocal
