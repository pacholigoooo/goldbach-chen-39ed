import QuantRowsToJoint39MarkedOverlap
import Conjectures.Goldbach.RoughFifthMass

/-! Both marker sets contain genuine primes and retain positive harmonic
mass after removing the target-dependent colliding prime divisors. -/

namespace QuantRowsToJoint39MarkerBands

open Finset Filter
open GoldbachRoughFifth.AnalyticInput.ErdosStraus.PrimeEstimates.Mertens
open QuantRowsToJoint39MarkedOverlap
open scoped Classical BigOperators Topology
noncomputable section

def primeBand (B : ℕ) (a b : ℝ) : Finset ℕ :=
  primesUpTo ⌊(B : ℝ)^b⌋₊ \ primesUpTo ⌊(B : ℝ)^a⌋₊

theorem mem_primeBand {B p : ℕ} {a b : ℝ} :
    p ∈ primeBand B a b ↔ p.Prime ∧ (B : ℝ)^a < p ∧ (p : ℝ) ≤ (B : ℝ)^b := by
  have ha := Nat.le_floor_iff (show 0 ≤ (B : ℝ)^a by positivity) (n := p)
  have hb := Nat.le_floor_iff (show 0 ≤ (B : ℝ)^b by positivity) (n := p)
  constructor
  · intro h
    obtain ⟨hU,hL⟩ := mem_sdiff.mp h
    obtain ⟨hP,hUp⟩ := mem_primesUpTo.mp hU
    exact ⟨hP,lt_of_not_ge (fun he => hL (mem_primesUpTo.mpr ⟨hP,ha.mpr he⟩)),
      hb.mp hUp⟩
  · rintro ⟨hP,hA,hB⟩
    exact mem_sdiff.mpr ⟨mem_primesUpTo.mpr ⟨hP,hb.mpr hB⟩,
      fun h => (not_le_of_gt hA) (ha.mp (mem_primesUpTo.mp h).2)⟩

/-- Mertens' second theorem applied to the two endpoints of a power band. -/
theorem eventually_band_harmonic {a b ε : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, Real.log (b/a) - ε ≤
      ∑ p ∈ primeBand B a b, 1/(p:ℝ) := by
  obtain ⟨C,hC,hM⟩ := mertensSecond
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hL.eventually_ge_atTop (Real.log 2 / a),
    hL.eventually_ge_atTop (2*C/(ε*a))] with B hB hLtwo hLarge
  let L := Real.log (B : ℝ)
  change Real.log 2 / a ≤ L at hLtwo
  change 2*C/(ε*a) ≤ L at hLarge
  let A := (B : ℝ)^a
  let D := (B : ℝ)^b
  have hB₁ : (1 : ℝ) < B := Nat.one_lt_cast.mpr (by omega)
  have hBx := zero_lt_one.trans hB₁
  have hLp := Real.log_pos hB₁
  have hbp := ha.trans_le hab
  have hApos : 0 < A := Real.rpow_pos_of_pos hBx _
  have hDpos : 0 < D := Real.rpow_pos_of_pos hBx _
  have hAB : A ≤ D := Real.rpow_le_rpow_of_exponent_le hB₁.le hab
  have hLogA : Real.log A = a*L := Real.log_rpow hBx _
  have hLogD : Real.log D = b*L := Real.log_rpow hBx _
  have hA₂ : 2 ≤ A := by
    apply (Real.log_le_log_iff (by norm_num : (0:ℝ) < 2) hApos).mp
    rw [hLogA]
    exact (by simpa only [mul_comm] using (div_le_iff₀ ha).mp hLtwo)
  have hD₂ := hA₂.trans hAB
  have hTailA : C / Real.log A ≤ ε/2 := by
    rw [hLogA]
    apply (div_le_iff₀ (mul_pos ha hLp)).mpr
    have h := (div_le_iff₀ (mul_pos hε ha)).mp hLarge
    nlinarith only [h]
  have hTailD : C / Real.log D ≤ ε/2 := by
    apply le_trans _ hTailA
    rw [hLogA,hLogD]
    exact div_le_div_of_nonneg_left hC.le (mul_pos ha hLp)
      (mul_le_mul_of_nonneg_right hab hLp.le)
  have hlo := (abs_le.mp (hM D hD₂)).1
  have hhi := (abs_le.mp (hM A hA₂)).2
  have hZ : Real.log (Real.log D) - Real.log (Real.log A) = Real.log (b/a) := by
    rw [hLogD,hLogA,Real.log_mul hbp.ne' hLp.ne',Real.log_mul ha.ne' hLp.ne',
      Real.log_div hbp.ne' ha.ne']
    ring
  have hsub : primesUpTo ⌊A⌋₊ ⊆ primesUpTo ⌊D⌋₊ := by
    intro p hp
    obtain ⟨hp,hle⟩ := mem_primesUpTo.mp hp
    exact mem_primesUpTo.mpr ⟨hp,hle.trans (Nat.floor_mono hAB)⟩
  have hSum := sum_sdiff hsub (f := fun p : ℕ => 1/(p:ℝ))
  change (∑ p ∈ primeBand B a b, 1/(p:ℝ)) + primeReciprocalSum ⌊A⌋₊ =
    primeReciprocalSum ⌊D⌋₊ at hSum
  linarith only [hTailA,hTailD,hlo,hhi,hZ,hSum]

/-- Uniform in the target, the removed harmonic mass of a single
power-size band is bounded by the number of its tagged divisors. -/
theorem harmonic_collision_loss {B u v : ℕ} {R : Finset ℕ} {γ : ℝ}
    (hB : 1 < B) (hγ : 0 < γ) (hu : 0 < u) (hv : 0 < v)
    (huB : u ≤ B^2) (hvB : v ≤ B^2)
    (hR : ∀ p ∈ R, p.Prime ∧ (B : ℝ)^(2*γ) ≤ (p:ℝ)) :
    (∑ p ∈ R, 1/(p:ℝ)) - (∑ p ∈ R.filter (fun r => ¬r ∣ u ∧ ¬r ∣ v), 1/(p:ℝ)) ≤
      2 * (⌊1/γ⌋₊ : ℝ) / (B : ℝ)^(2*γ) := by
  let A := R.filter (fun p => p ∣ u)
  let D := R.filter (fun p => p ∣ v)
  let Good := R.filter (fun p => ¬p ∣ u ∧ ¬p ∣ v)
  let Bad := R \ Good
  have hBad : Bad ⊆ A ∪ D := by
    intro p hp
    obtain ⟨hpR,hNot⟩ := mem_sdiff.mp hp
    by_contra h
    have hu : ¬ p ∣ u := fun hDiv => h (mem_union_left _ (mem_filter.mpr ⟨hpR,hDiv⟩))
    have hv : ¬ p ∣ v := fun hDiv => h (mem_union_right _ (mem_filter.mpr ⟨hpR,hDiv⟩))
    exact hNot (mem_filter.mpr ⟨hpR,hu,hv⟩)
  have hBsq : 1 < B^2 := by rw [pow_two]; nlinarith only [hB]
  have hR' : ∀ p ∈ R, p.Prime ∧ ((B^2 : ℕ) : ℝ)^γ ≤ (p:ℝ) := by
    intro p hp
    obtain ⟨hpr,hLo⟩ := hR p hp
    refine ⟨hpr,?_⟩
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg B)]
    norm_num
    exact hLo
  have hA : A.card ≤ ⌊1/γ⌋₊ := markedCount_le hBsq hu huB hγ hR'
  have hD : D.card ≤ ⌊1/γ⌋₊ := markedCount_le hBsq hv hvB hγ hR'
  have hCard : Bad.card ≤ 2*⌊1/γ⌋₊ := by
    have h := (card_le_card hBad).trans (card_union_le A D)
    omega
  have hSum := sum_sdiff (show Good ⊆ R from filter_subset _ _) (f := fun p : ℕ => 1/(p:ℝ))
  change (∑ p ∈ Bad, 1/(p:ℝ)) + (∑ p ∈ Good, 1/(p:ℝ)) = ∑ p ∈ R, 1/(p:ℝ) at hSum
  have hP : 0 < (B:ℝ)^(2*γ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  calc
    _ = ∑ p ∈ Bad, 1/(p:ℝ) := by linarith only [hSum]
    _ ≤ ∑ _p ∈ Bad, 1/(B:ℝ)^(2*γ) := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hP (hR p (mem_sdiff.mp hp).1).2
    _ = (Bad.card : ℝ) / (B:ℝ)^(2*γ) := by simp only [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hCard) hP.le

theorem band_card_le (B : ℕ) (a b : ℝ) :
    ((primeBand B a b).card : ℝ) ≤ (B:ℝ)^b := by
  have hsub : primeBand B a b ⊆ Icc 1 ⌊(B:ℝ)^b⌋₊ := by
    intro p hp
    obtain ⟨hp, hUp⟩ := mem_primesUpTo.mp (mem_sdiff.mp hp).1
    exact mem_Icc.mpr ⟨hp.one_le,hUp⟩
  have hCard : (primeBand B a b).card ≤ ⌊(B:ℝ)^b⌋₊ := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsub
  exact (Nat.cast_le.mpr hCard).trans (Nat.floor_le (by positivity))

theorem eventually_valid_harmonics {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ B : ℕ in atTop, ∀ T : ℕ, T+10 ≤ B^2 →
      let R := primeBand B (2*γ) (3*γ)
      let S := primeBand B (4*γ) (5*γ)
      Real.log (3/2) / 2 ≤
        ∑ r ∈ R.filter (fun p => ¬p ∣ T+6 ∧ ¬p ∣ T+8), 1/(r:ℝ) ∧
      Real.log (5/4) / 2 ≤
        ∑ s ∈ S.filter (fun p => ¬p ∣ T+8 ∧ ¬p ∣ T+10), 1/(s:ℝ) := by
  let a := Real.log (3/2)
  let b := Real.log (5/4)
  let K : ℝ := ⌊1/γ⌋₊
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hb : 0 < b := Real.log_pos (by norm_num)
  have h₁ := eventually_band_harmonic (a := 2*γ) (b := 3*γ) (ε := a/4)
    (by positivity) (by linarith only [hγ]) (by positivity)
  have h₂ := eventually_band_harmonic (a := 4*γ) (b := 5*γ) (ε := b/4)
    (by positivity) (by linarith only [hγ]) (by positivity)
  have hPow := (tendsto_rpow_atTop (show 0 < 2*γ by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h₁,h₂,hPow.eventually_ge_atTop (max (8*K/a) (8*K/b)),
    eventually_ge_atTop (2 : ℕ)] with B h₁ h₂ hPow hB
  intro T hT R S
  change max (8*K/a) (8*K/b) ≤ (B:ℝ)^(2*γ) at hPow
  have hRa : Real.log (3*γ/(2*γ)) = a := by
    congr 1
    field_simp [hγ.ne']
  have hRb : Real.log (5*γ/(4*γ)) = b := by
    congr 1
    field_simp [hγ.ne']
  rw [hRa] at h₁
  rw [hRb] at h₂
  have hN : 1 < B := by omega
  have hBx : (1:ℝ) ≤ B := Nat.one_le_cast.mpr (by omega)
  have hX : 0 < (B:ℝ)^(2*γ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ (B:ℝ)^(2*γ) ≤ p := by
    have h := mem_primeBand.mp hp
    exact ⟨h.1,h.2.1.le⟩
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ (B:ℝ)^(2*γ) ≤ p := by
    have h := mem_primeBand.mp hp
    exact ⟨h.1,(Real.rpow_le_rpow_of_exponent_le hBx (by linarith only [hγ])).trans h.2.1.le⟩
  have hLoss₁ := harmonic_collision_loss hN hγ
    (by omega : 0 < T+6) (by omega : 0 < T+8) (by omega) (by omega) hR
  have hLoss₂ := harmonic_collision_loss hN hγ
    (by omega : 0 < T+8) (by omega : 0 < T+10) (by omega) hT hS
  have hA : 2*K/(B:ℝ)^(2*γ) ≤ a/4 := by
    apply (div_le_iff₀ hX).mpr
    have hBound := (div_le_iff₀ ha).mp ((le_max_left ..).trans hPow)
    nlinarith only [hBound]
  have hB' : 2*K/(B:ℝ)^(2*γ) ≤ b/4 := by
    apply (div_le_iff₀ hX).mpr
    have hBound := (div_le_iff₀ hb).mp ((le_max_right ..).trans hPow)
    nlinarith only [hBound]
  constructor
  · change a/2 ≤ _
    change a-a/4 ≤ ∑ p ∈ R, 1/(p:ℝ) at h₁
    change _ ≤ 2*K/(B:ℝ)^(2*γ) at hLoss₁
    linarith only [h₁,hLoss₁,hA]
  · change b/2 ≤ _
    change b-b/4 ≤ ∑ p ∈ S, 1/(p:ℝ) at h₂
    change _ ≤ 2*K/(B:ℝ)^(2*γ) at hLoss₂
    linarith only [h₂,hLoss₂,hB']

#print axioms eventually_band_harmonic
#print axioms eventually_valid_harmonics
#print axioms harmonic_collision_loss

end
end QuantRowsToJoint39MarkerBands