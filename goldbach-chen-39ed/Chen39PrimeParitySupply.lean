import Chen39FermatWindow
import Chen39HalfDivisorKernel
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Chen39PrimeParitySupply

open Finset ArithmeticFunction Chen39RoughWitnessCount Chen39GapSixStock Chen39FermatWindow
open private Chen39GapSixStock.mem_failures from Chen39GapSixStock
open scoped Classical

noncomputable section

/-- The exact quantified hypothesis in the upstream fixed-or-growing-shift theorem. -/
def upstreamShift : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ h : ℕ, 1 ≤ h → Even h →
    (h : ℝ) ≤ Real.exp (Real.log x ^ ((1 : ℝ) / 3)) →
      |∑ p ∈ (Icc 1 x).filter Nat.Prime, (moebius (p+h) : ℝ)| ≤
        ε * (((Icc 1 x).filter Nat.Prime).card : ℝ)

theorem fixed_six (hup : upstreamShift) (ε : ℝ) (he : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀, |∑ p ∈ (Icc 1 x).filter Nat.Prime, (moebius (p+6) : ℝ)| ≤
      ε * (((Icc 1 x).filter Nat.Prime).card : ℝ) := by
  obtain ⟨Y, hY⟩ := hup ε he
  have ht : Filter.Tendsto (fun x : ℕ => Real.exp (Real.log (x:ℝ) ^ ((1:ℝ)/3)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 6)
  exact ⟨max Y Z, fun x hx => hY x (le_trans (le_max_left ..) hx) 6 (by decide)
    (by decide) (hZ x (le_trans (le_max_right ..) hx))⟩

theorem negative_has_odd_rank {m : ℕ} (h : moebius m = -1) : Odd m.primeFactorsList.length := by
  by_cases hs : Squarefree m
  · rw [moebius_apply_of_squarefree hs, cardFactors_apply] at h
    rcases m.primeFactorsList.length.even_or_odd with e | o
    · rw [e.neg_one_pow] at h
      omega
    · exact o
  · rw [moebius_eq_zero_of_not_squarefree hs] at h
    omega

def signedCut (m : ℕ) : Prop := moebius m = -1 ∧ m < m.minFac ^ 3

theorem signedCut_iff_prime {m : ℕ} (hm : 2 ≤ m) : signedCut m ↔ m.Prime := by
  constructor
  · rintro ⟨h, hc⟩
    by_contra hnp
    exact hc.not_ge ((Chen39HalfDivisorKernel.cube_tag_iff hm (negative_has_odd_rank h)).2 hnp)
  · intro hp
    refine ⟨moebius_apply_prime hp, ?_⟩
    rw [hp.minFac_eq]
    nlinarith [Nat.mul_self_le_mul_self hm, Nat.mul_le_mul_right (m^2) hm]

theorem false_negative_has_small_prime {m : ℕ} (hm : 2 ≤ m) (h : moebius m = -1) :
    ¬m.Prime ↔ ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ r^3 ≤ m := by
  constructor
  · intro hn
    exact ⟨m.minFac,Nat.minFac_prime (by omega),Nat.minFac_dvd _,
      (Chen39HalfDivisorKernel.cube_tag_iff hm (negative_has_odd_rank h)).2 hn⟩
  · rintro ⟨r,hr,hd,hs⟩ hp
    have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp hd
    have hu := ((signedCut_iff_prime hm).2 hp).2
    rw [hp.minFac_eq] at hu
    rw [he] at hs
    exact hu.not_ge hs

/-- This set keeps both original companion bounds, including prime squares. -/
def masked (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun q => chen (n-q) ∧ chen q ∧ (q+8).primeFactorsList.length ≤ 2

def negatives (n : ℕ) : Finset ℕ := (masked n).filter fun q => moebius (q+6) = -1

def charges (n : ℕ) : Finset ℕ := (negatives n).filter fun q => (q+6).minFac^3 ≤ q+6

theorem exact_rows (n : ℕ) : negatives n \ charges n = rows n Nat.Prime := by
  ext q
  simp only [negatives,charges,masked,rows,mem_sdiff,mem_filter,true_chen]
  change (((q ∈ range (n+1) ∧ chen (n-q) ∧ chen q ∧ (q+8).primeFactorsList.length ≤ 2)
      ∧ moebius (q+6) = -1) ∧ ¬(((q ∈ range (n+1) ∧ chen (n-q) ∧ chen q ∧
      (q+8).primeFactorsList.length ≤ 2) ∧ moebius (q+6) = -1) ∧ (q+6).minFac ^ 3 ≤ q+6)) ↔
      q ∈ range (n+1) ∧ chen (n-q) ∧ chen q ∧ (q+6).Prime ∧ (q+8).primeFactorsList.length ≤ 2
  constructor
  · rintro ⟨⟨⟨hr,hl,hq,h8⟩,hs⟩,hn⟩
    exact ⟨hr,hl,hq,(signedCut_iff_prime (by omega)).1
      ⟨hs,lt_of_not_ge (fun hh => hn ⟨⟨⟨hr,hl,hq,h8⟩,hs⟩,hh⟩)⟩,h8⟩
  · rintro ⟨hr,hl,hq,hp,h8⟩
    obtain ⟨hs,hcut⟩ := (signedCut_iff_prime (by omega)).2 hp
    exact ⟨⟨⟨hr,hl,hq,h8⟩,hs⟩,fun h => hcut.not_ge h.2⟩

theorem exact_budget (n : ℕ) :
    (rows n Nat.Prime).card + (charges n).card = (negatives n).card := by
  rw [←exact_rows]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

theorem hit_iff_budget (n : ℕ) : originalHit n ↔ (charges n).card < (negatives n).card := by
  rw [←true_hit, ←card_pos]
  have := exact_budget n
  omega

theorem official_of_budget
    (h : powerSaving (fun X => failures X (fun n => (charges n).card < (negatives n).card))) :
    Sol39Chen.FrozenRightBound := by
  obtain ⟨δ,C,hδ,hδ',hC,Y,hY⟩ := h
  refine ⟨δ,C,hδ,hδ',hC,Y,fun X hX => ?_⟩
  apply le_trans _ (hY X hX)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hI,hm,hno⟩ := mem_filter.mp hn
  exact Chen39GapSixStock.mem_failures.mpr ⟨hI,hm,fun hgood => hno ((hit_iff_budget n).2 hgood)⟩

/-- χ is +1 on the first reduced class and -1 on the second. -/
theorem signed_lane_indicator (χ v : ℤ) (hc : χ = 1 ∨ χ = -1)
    (hv : v = 0 ∨ v = 1 ∨ v = -1) :
    (if χ = -1 ∧ v = -1 then (4:ℤ) else 0) = v^2 - v - χ*v^2 + χ*v := by
  rcases hc with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide

/-- Both characters are extended by zero on nonunits, including at the twist level. -/
def commonTwist {q d : ℕ} (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ d) :
    DirichletCharacter ℂ (q.lcm d) :=
  DirichletCharacter.changeLevel (Nat.dvd_lcm_left q d) χ *
    DirichletCharacter.changeLevel (Nat.dvd_lcm_right q d) θ

theorem commonTwist_eval {q d : ℕ} [NeZero (q.lcm d)] (χ : DirichletCharacter ℂ q)
    (θ : DirichletCharacter ℂ d) (m : ℕ) :
    commonTwist χ θ (m : ZMod (q.lcm d)) = χ (m : ZMod q) * θ (m : ZMod d) := by
  by_cases h : m.Coprime (q.lcm d)
  · have lift_eq {v : ℕ} (hd : v ∣ q.lcm d) (ψ : DirichletCharacter ℂ v) :
        DirichletCharacter.changeLevel hd ψ (m : ZMod (q.lcm d)) = ψ (m : ZMod v) := by
      rw [←ZMod.coe_unitOfCoprime m h, DirichletCharacter.changeLevel_eq_cast_of_dvd,
        ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd]
    rw [commonTwist,MulChar.mul_apply,lift_eq,lift_eq]
  · rw [MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime ..).not.mpr h)]
    by_cases hq : m.Coprime q
    · have hd : ¬m.Coprime d := fun hd => h (Nat.Coprime.of_dvd_right
          (Nat.lcm_dvd (dvd_mul_right q d) (dvd_mul_left d q))
          (Nat.coprime_mul_iff_right.mpr ⟨hq,hd⟩))
      rw [MulChar.map_nonunit θ ((ZMod.isUnit_iff_coprime ..).not.mpr hd),mul_zero]
    · rw [MulChar.map_nonunit χ ((ZMod.isUnit_iff_coprime ..).not.mpr hq),zero_mul]

theorem commonTwist_injective {q d : ℕ} [NeZero (q.lcm d)] (θ : DirichletCharacter ℂ d) :
    Function.Injective (fun χ : DirichletCharacter ℂ q => commonTwist χ θ) :=
  fun _ _ h => DirichletCharacter.changeLevel_injective (Nat.dvd_lcm_left q d)
    (mul_right_cancel (show _ * DirichletCharacter.changeLevel (Nat.dvd_lcm_right q d) θ =
      _ * DirichletCharacter.changeLevel (Nat.dvd_lcm_right q d) θ from h))

theorem twisted_character_sum_le {q d : ℕ} [NeZero (q.lcm d)] (θ : DirichletCharacter ℂ d)
    (S : Finset (DirichletCharacter ℂ q)) (f : DirichletCharacter ℂ (q.lcm d) → ℝ)
    (hf : ∀ ψ, 0 ≤ f ψ) :
    (∑ χ ∈ S, f (commonTwist χ θ)) ≤ ∑ ψ : DirichletCharacter ℂ (q.lcm d), f ψ := by
  rw [←sum_image (commonTwist_injective θ).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ψ _ _ => hf ψ)

theorem rough_mark_sum (V : ℕ) (S : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℂ)
    (ha : ∀ t ∈ S, t.1.Coprime V) :
    (∑ t ∈ S, if (t.1*t.2).Coprime V then f t.1 t.2 else 0) =
      ∑ t ∈ S, if t.2.Coprime V then f t.1 t.2 else 0 := by
  apply sum_congr rfl
  intro t ht
  by_cases hc : t.2.Coprime V
  · have hp := Nat.coprime_mul_iff_left.mpr ⟨ha t ht,hc⟩
    exact (ite_eq_left hp).trans (ite_eq_left hc).symm
  · have hp : ¬(t.1*t.2).Coprime V := fun h => hc (Nat.coprime_mul_iff_left.mp h).2
    exact (ite_eq_right hp).trans (ite_eq_right hc).symm

theorem loss_from_squarefree_companions {J S A : Finset ℕ} (hJ : J ⊆ S) :
    J.card ≤ (J ∩ A).card + (S \ A).card := by
  have hsub : J \ A ⊆ S \ A := fun t ht =>
    mem_sdiff.mpr ⟨hJ (mem_sdiff.mp ht).1,(mem_sdiff.mp ht).2⟩
  have hle := card_le_card hsub
  have hpart : (J \ A).card + (J ∩ A).card = J.card := card_sdiff_add_card_inter ..
  omega

def anchor (q : ℕ) : ℕ := if q % 6 = 1 then 3 else 5

theorem anchor_lands {X q : ℕ} (h : q % 6 = 1 ∨ q % 6 = 5)
    (hl : X+X/2 < q) (hu : q+5 ≤ 2*X) :
    chen (anchor q) ∧ (q+anchor q) % 6 = 4 ∧ q+anchor q ∈ Icc (X+X/2+1) (2*X) := by
  have h₃ : chen 3 := by
    change Nat.Prime 3 ∧ (5:ℕ).primeFactorsList.length ≤ 2
    decide +kernel
  have h₅ : chen 5 := by
    change Nat.Prime 5 ∧ (7:ℕ).primeFactorsList.length ≤ 2
    decide +kernel
  rcases h with h | h
  · simpa [anchor,h,mem_Icc] using (show chen 3 ∧ (q+3)%6=4 ∧
      X+X/2+1 ≤ q+3 ∧ q+3 ≤ 2*X from ⟨h₃,by omega,by omega,by omega⟩)
  · simpa [anchor,h,mem_Icc] using (show chen 5 ∧ (q+5)%6=4 ∧
      X+X/2+1 ≤ q+5 ∧ q+5 ≤ 2*X from ⟨h₅,by omega,by omega,by omega⟩)

theorem anchor_collision {u v : ℕ} (h : u + anchor u = v + anchor v) (hne : u ≠ v) :
    u = v+2 ∨ v = u+2 := by
  unfold anchor at h
  split at h <;> split at h <;> omega

def bothAnchors (n : ℕ) : Prop :=
  n % 6 = 4 ∧ 5 ≤ n ∧ chen (n-3) ∧ chen (n-3+6) ∧ chen (n-5) ∧ chen (n-5+6)

theorem both_anchors_iff (n : ℕ) : bothAnchors n ↔ n = 10 ∨ n = 16 := by
  constructor
  · rintro ⟨hres, hn, h₂, h₈, h₀, h₆⟩
    let q := n-5
    have hnq : n = q+5 := by dsimp [q]; omega
    have h0 : q.Prime := h₀.1
    have h2 : (q+2).Prime := by
      convert h₂.1 using 1
      omega
    have h6 : (q+6).Prime := h₆.1
    have h8 : (q+8).Prime := by
      convert h₈.1 using 1
      omega
    by_cases hsmall : q ≤ 5
    · omega
    have no_five {t : ℕ} (ht : t.Prime) (hgt : 5 < t) : t%5 ≠ 0 := by
      intro he
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) ht).mp
        ((Nat.dvd_iff_mod_eq_zero).2 he)
      omega
    have a := no_five h0 (by omega)
    have b := no_five h2 (by omega)
    have d := no_five h6 (by omega)
    have e := no_five h8 (by omega)
    have hd3 : 3 ∣ q+4 := by omega
    have hd5 : 5 ∣ q+4 := by
      have hr : q%5 = 0 ∨ q%5 = 1 ∨ q%5 = 2 ∨ q%5 = 3 ∨ q%5 = 4 := by omega
      rcases hr with hr | hr | hr | hr | hr
      · exact (a hr).elim
      · apply Nat.dvd_iff_mod_eq_zero.2
        rw [Nat.add_mod,hr]
      · exact (e (by rw [Nat.add_mod,hr])).elim
      · exact (b (by rw [Nat.add_mod,hr])).elim
      · exact (d (by rw [Nat.add_mod,hr])).elim
    obtain ⟨u, hu⟩ := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd hd3 hd5
    change q+4 = 15*u at hu
    have hlen : cardFactors (q+4) ≤ 2 := by
      change (q+4).primeFactorsList.length ≤ 2
      have eqn : q+4 = n-3+2 := by omega
      rw [eqn]
      exact h₂.2
    rw [hu, cardFactors_mul (by decide) (by omega)] at hlen
    have hc : cardFactors 15 = 2 := by decide +kernel
    have hz : cardFactors u = 0 := by omega
    have := cardFactors_eq_zero_iff_eq_zero_or_one.mp hz
    omega
  · rintro (rfl | rfl) <;> unfold bothAnchors chen <;> decide +kernel

end

#print axioms fixed_six
#print axioms negative_has_odd_rank
#print axioms signedCut_iff_prime
#print axioms false_negative_has_small_prime
#print axioms exact_rows
#print axioms exact_budget
#print axioms hit_iff_budget
#print axioms official_of_budget
#print axioms signed_lane_indicator
#print axioms commonTwist_eval
#print axioms commonTwist_injective
#print axioms twisted_character_sum_le
#print axioms rough_mark_sum
#print axioms loss_from_squarefree_companions
#print axioms anchor_lands
#print axioms anchor_collision
#print axioms both_anchors_iff

end Chen39PrimeParitySupply
