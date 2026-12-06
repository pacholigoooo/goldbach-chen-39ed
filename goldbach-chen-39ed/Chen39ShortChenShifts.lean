import Chen39PolynomialMatchedRows

namespace Chen39ShortChenShifts

open Finset Filter ChenSquareSample ChenPowerRows ChenQuantitativeBox39 Chen39PolynomialMatchedRows
open scoped Classical
noncomputable section

def successor (S : Finset ℕ) (H q : ℕ) : Prop := ∃ r ∈ S, q < r ∧ r ≤ q+H

/-- Two points of one quotient bin differ by less than the bin width. -/
private theorem one_bin {q r H : ℕ} (hH : 0 < H) (he : q/H=r/H) : r < q+H := by
  have eq := congrArg (fun k => H*k) he
  change H*(q/H)=H*(r/H) at eq
  have hq := Nat.div_add_mod q H
  have hr := Nat.div_add_mod r H
  have hm := Nat.mod_lt r hH
  omega

/-- At most one point per short interval can lack a successor inside that interval. -/
theorem few_without_successor (S : Finset ℕ) {M H : ℕ} (hH : 0 < H)
    (bound : ∀ q ∈ S, q ≤ M) :
    (S.filter fun q => ¬successor S H q).card ≤ M/H+1 := by
  apply le_trans _ (card_range (M/H+1)).le
  apply card_le_card_of_injOn (fun q : ℕ => q/H)
  · intro q hq
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bound q (mem_filter.mp hq).1)))
  · intro q hq r hr eq
    obtain ⟨hqS,hqNo⟩ := mem_filter.mp hq
    obtain ⟨hrS,hrNo⟩ := mem_filter.mp hr
    change q/H=r/H at eq
    rcases lt_trichotomy q r with h | h | h
    · exact (hqNo ⟨r,hrS,h,(one_bin hH eq).le⟩).elim
    · exact h
    · exact (hrNo ⟨q,hqS,h,(one_bin hH eq.symm).le⟩).elim

/-- The four true Chen integers form two decompositions of the original n. -/
def shiftingRights (n H : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun q => IsChen q ∧ IsChen (n-q) ∧
    ∃ h : ℕ, 0<h ∧ 6*h ≤ H ∧ q+6*h ≤ n ∧ IsChen (q+6*h) ∧ IsChen (n-(q+6*h))

theorem actual_short_shift_bound (N n H : ℕ) (hH : 0 < H) :
    (witnesses N n 6 5 5).card ≤ (shiftingRights n H).card + (2*N/H+1) := by
  let S := witnesses N n 6 5 5
  have maxS (q : ℕ) (hq : q ∈ S) : q ≤ 2*N := (mem_Ioc.mp (mem_filter.mp hq).2.1).2
  have sub : S.filter (successor S H) ⊆ shiftingRights n H := by
    intro q hq
    obtain ⟨hqS, r, hrS, hqr, upper⟩ := mem_filter.mp hq
    obtain ⟨hqR, _, _, hqC, hpC, qmod, _⟩ := mem_filter.mp hqS
    obtain ⟨hrR, _, _, hrC, hprC, rmod, _⟩ := mem_filter.mp hrS
    have hrn := mem_range.mp hrR
    let h := (r-q)/6
    have hh : r=q+6*h ∧ 0<h := by dsimp [h]; omega
    refine mem_filter.mpr ⟨hqR,hqC,hpC,h,hh.2,by omega,by omega,?_,?_⟩
    · rwa [← hh.1]
    · rwa [← hh.1]
  have partition := card_filter_add_card_filter_not (s := S) (successor S H)
  have yes := card_le_card sub
  have no := few_without_successor S hH maxS
  change S.card ≤ _
  omega

/-- For every positive gap cutoff and every good target the loss is at most
one right endpoint per quotient bin. The exceptional set is independent of the cutoff. -/
theorem almost_all_short_shifts :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∃ E : Finset ℕ, (E.card : ℝ) ≤ 32*(X : ℝ)^(1-δ) ∧
        ∀ n ∈ window X, n ∉ E → ∀ H : ℕ, 0 < H →
          rowMass (block X) 6 C ≤ (((shiftingRights n H).card + (2*block X/H+1) : ℕ) : ℝ) := by
  obtain ⟨θ,δ,C,hθ,hδ,hδ₁,hC,rows⟩ := simultaneous_rich_rows
  have big := ((tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 6
  refine ⟨δ,C,hδ,hδ₁,hC,?_⟩
  filter_upwards [rows,big] with X hrows hX
  obtain ⟨E,hE,hr⟩ := hrows
  refine ⟨E,hE,fun n hn hgood H hH => ?_⟩
  have modn := (mem_filter.mp hn).2
  have hab : admissible 6 (n+0) 5 5 := ⟨by decide,by decide,by decide,by omega⟩
  have rich : Rich X n 6 5 5 C := by
    simpa using hr n hn hgood 6 (by decide) hX 0 (Or.inl rfl) 5 5 hab
  exact rich.trans (Nat.cast_le.mpr (actual_short_shift_bound (block X) n H hH))

open private ChenPowerRows.scale ChenPowerRows.scale_tendsto from ChenNearRightStandalone

/-- A fourth power of the logarithmic scale suffices at each good target, with
a fourth-logarithmic lower bound for the number of distinct genuine rights. -/
theorem logarithmic_short_shifts :
    ∃ δ c D : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < c ∧ 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∃ E : Finset ℕ, (E.card : ℝ) ≤ 32*(X : ℝ)^(1-δ) ∧
        ∀ n ∈ window X, n ∉ E →
          let N := block X
          let u := ChenRightWindowLogTwo.scaleLog N^4
          c*(N : ℝ)/u ≤ ((shiftingRights n ⌈D*u⌉₊).card : ℝ) := by
  obtain ⟨δ,C,hδ,hδ₁,hC,rows⟩ := almost_all_short_shifts
  have small := ChenRightWindowLogTwo.eventually_scale_log_pow_le 4
    (by norm_num : (0 : ℝ)<1) (show 0<C/24 by positivity)
  refine ⟨δ,C/12,48/C,hδ,hδ₁,by positivity,by positivity,?_⟩
  filter_upwards [rows,ChenPowerRows.scale_tendsto.eventually small] with X hrows huX
  obtain ⟨E,hE,hrows⟩ := hrows
  refine ⟨E,hE,fun n hn hnE => ?_⟩
  let N := block X
  let u := ChenRightWindowLogTwo.scaleLog N^4
  let H := ⌈(48/C)*u⌉₊
  have hu : 0 < u := pow_pos (ChenRightWindowLogTwo.scale_log_pos _) _
  have smallN : u ≤ C/24*(N : ℝ) := by
    simpa only [ChenPowerRows.scale, N, u, block, Real.rpow_one] using huX
  have hcut : 0<(48/C)*u := by positivity
  have hH : 0<H := Nat.ceil_pos.mpr hcut
  let b := C*(N : ℝ)/(24*u)
  have one : 1 ≤ b := (le_div_iff₀ (mul_pos (by norm_num) hu)).mpr (by linarith only [smallN])
  have bins : ((2*N/H : ℕ) : ℝ) ≤ b := calc
    _ ≤ (2*(N : ℝ))/(H : ℝ) := by
      exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := 2*N) (n := H))
    _ ≤ (2*(N : ℝ))/((48/C)*u) :=
      div_le_div_of_nonneg_left (by positivity) hcut (Nat.le_ceil _)
    _ = b := by dsimp [b]; field_simp; ring
  have sum := hrows n hn hnE H hH
  change C*(N : ℝ)/(6*u) ≤ (((shiftingRights n H).card + (2*N/H+1) : ℕ) : ℝ) at sum
  simp only [Nat.cast_add, Nat.cast_one] at sum
  have big : C*(N : ℝ)/(6*u)=4*b := by dsimp [b]; ring
  have half : (C/12)*(N : ℝ)/u=2*b := by dsimp [b]; ring
  change (C/12)*(N : ℝ)/u ≤ ((shiftingRights n H).card : ℝ)
  linarith only [sum,bins,one,big,half]

#print axioms few_without_successor
#print axioms actual_short_shift_bound
#print axioms almost_all_short_shifts
#print axioms logarithmic_short_shifts

end
end Chen39ShortChenShifts
