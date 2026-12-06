import Chen39RightProjection
import Chen39FourRootUpper

/-! Four-form upper sieve for the same projected right endpoints. The
exceptional prime 5 is removed once from the local Euler product. -/

namespace Chen39RightProjectionUpper

open Finset Filter Chen39RightProjection ChenSquareSample ChenSquareSample.BrunCut
open ChenSquareSample.RoughModel ChenAllResidueRows
open scoped Classical Topology

open private Chen39FourRootUpper.fourRoots Chen39FourRootUpper.offsets
  Chen39FourRootUpper.roots_admissible Chen39FourRootUpper.roots_card
  Chen39FourRootUpper.density_le_fourth from Chen39FourRootUpper
open private ChenSquareSample.RoughModel.interval_upper_zero ChenSquareSample.RoughModel.primes_eq
  from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenPrescribedProgressions.log_power_le from
  Conjectures.Goldbach.ChenPrescribedProgressions

private noncomputable def roots (p : ℕ) : Finset (ZMod p) :=
  if p = 5 then ∅ else Chen39FourRootUpper.fourRoots p

private theorem admissible (p : ℕ) (hp : p.Prime) :
    (roots p).card ≤ 4 ∧ localMass roots p ≤ 4/5 := by
  by_cases h : p = 5
  · subst p
    norm_num [roots, localMass]
  · simpa [roots, localMass, h] using Chen39FourRootUpper.roots_admissible p hp

private theorem density_upper {z : ℕ} (hz : 5 ≤ z) :
    density roots z ≤ 1280 / Real.log ((z : ℝ) + 1)^4 := by
  let f := fun p => 1 - localMass Chen39FourRootUpper.fourRoots p
  have hProd : density roots z =
      ∏ p ∈ z.primesLE, (if p = 5 then (5 : ℝ) else 1) * f p := by
    apply prod_congr rfl
    intro p hp
    by_cases h : p = 5
    · subst p
      have hc := Chen39FourRootUpper.roots_card (p := 5) (by decide) (by decide)
      norm_num [roots, f, localMass, hc]
    · simp [roots, f, localMass, h]
  have h5 : (5:ℕ) ∈ z.primesLE := Nat.mem_primesLE.mpr ⟨hz, by decide⟩
  have hFac : (∏ p ∈ z.primesLE, if p = 5 then (5 : ℝ) else 1) = 5 := by simp [h5]
  rw [hProd, prod_mul_distrib, hFac]
  change 5 * density Chen39FourRootUpper.fourRoots z ≤ _
  calc
    _ ≤ 5 * (256 / Real.log ((z : ℝ) + 1)^4) :=
      mul_le_mul_of_nonneg_left (Chen39FourRootUpper.density_le_fourth hz) (by norm_num)
    _ = _ := by ring

private theorem raw_eight {p t : ℕ} (hp : p.Prime) (hp5 : p ≠ 5)
    (ht : p ∣ t) : p ∣ stripFive t := by
  unfold stripFive
  split_ifs with h
  · have hd : p ∣ 5 * (t / 5) := (Nat.mul_div_cancel' h).symm ▸ ht
    exact (hp.dvd_mul.mp hd).resolve_left
      (fun hf => hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : (5:ℕ).Prime)).mp hf))
  · exact ht

private theorem finite_upper {X w : ℕ} {γ : ℝ} (hw : 5 ≤ w)
    (hcut : w ≤ ⌊(X : ℝ)^γ⌋₊) :
    ((projections X γ).card : ℝ) ≤
      4 * ((2 * X : ℝ) + 1) * (1280 / Real.log ((w : ℝ)+1)^4) + (w : ℝ)^2080 := by
  have hs : projections X γ ⊆ sifted roots w 0 (2 * X) := by
    intro q hq
    obtain ⟨n, _, hq', _⟩ := mem_projections hq
    obtain ⟨hI, _, _, _, hq₀, hq₂, _, _, _, _, hq₆, hq₈, _⟩ := mem_filter.mp hq'
    have hi := (mem_Ioc.mp hI).2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
    intro p hp hb
    rw [ChenSquareSample.RoughModel.primes_eq] at hp
    obtain ⟨hpw, hpP⟩ := Nat.mem_primesLE.mp hp
    have hcutp := Nat.mem_primesLE.mpr ⟨hpw.trans hcut, hpP⟩
    by_cases hp5 : p = 5
    · simp [roots, hp5] at hb
    simp only [roots, ite_eq_right hp5, Chen39FourRootUpper.fourRoots] at hb
    split_ifs at hb with hc
    · obtain ⟨a, ha, he⟩ := mem_image.mp hb
      have hz : ((q + a : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, ← he, neg_add_cancel]
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
      simp only [Chen39FourRootUpper.offsets, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hq₀ p hcutp (by simpa using hd)
      · exact hq₂ p hcutp hd
      · exact hq₆ p hcutp hd
      · exact hq₈ p hcutp (raw_eight hpP hp5 hd)
    · exact notMem_empty _ hb
  have hu := ChenSquareSample.RoughModel.interval_upper_zero roots w (2*X) admissible
  rw [show 8 * (128 + 2) = 1040 by decide, Nat.cast_pow, ← pow_mul,
    show 1040 * 2 = 2080 by decide, Nat.cast_mul, Nat.cast_ofNat] at hu
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (hu.trans (add_le_add
    (mul_le_mul_of_nonneg_left (density_upper hw)
      (by positivity : 0 ≤ 4 * (2 * (X:ℝ) + 1))) (le_refl _)))

/-- Both bounds refer to exactly the same set of genuine right endpoints. -/
theorem right_capacity {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((projections X γ).card : ℝ) ≤ C * (X : ℝ) / (1 + Real.log X)^4 := by
  let e : ℝ := min γ (1 / 8192)
  have he : 0 < e := lt_min hγ (by norm_num)
  have he' : e ≤ 1 / 8192 := min_le_right ..
  refine ⟨245760 / e^4 + 16, by positivity, ?_⟩
  have hR := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (2:ℕ), ((tendsto_rpow_atTop he).comp hR).eventually_ge_atTop 5,
    (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop 1,
    ChenPrescribedProgressions.log_power_le 4 (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1)] with X hX hW hLog hSmall
  let w := ⌊(X : ℝ)^e⌋₊
  let L := Real.log (X : ℝ)
  have hx : (1 : ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hx' := zero_lt_one.trans_le hx
  have hL : 1 ≤ L := hLog
  have hL' : 0 < 1+L := by linarith only [hL]
  have hw : 5 ≤ w := Nat.le_floor hW
  have hcut : w ≤ ⌊(X : ℝ)^γ⌋₊ :=
    Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hx (min_le_left ..))
  have hs := finite_upper hw hcut
  have hLogW : e * L ≤ Real.log ((w : ℝ) + 1) := by
    rw [← Real.log_rpow hx']
    exact Real.log_le_log (Real.rpow_pos_of_pos hx' _) (Nat.lt_floor_add_one _).le
  have hD : 1280 / Real.log ((w : ℝ) + 1)^4 ≤ 1280 / (e * L)^4 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos (mul_pos he (by linarith only [hL])) 4)
      (pow_le_pow_left₀ (by positivity : 0 ≤ e*L) hLogW 4)
  have hErr : (w : ℝ)^2080 ≤ (X : ℝ)^(1/2:ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg w) (Nat.floor_le (by positivity)) _).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    apply Real.rpow_le_rpow_of_exponent_le hx
    norm_num
    linarith only [he']
  have hLo : (1+L)^4 ≤ 16 * L^4 := calc
    _ ≤ (2*L)^4 := pow_le_pow_left₀ hL'.le (by linarith only [hL]) 4
    _ = _ := by ring
  have hMain : 4*(2*(X:ℝ)+1)*(1280 / Real.log ((w : ℝ)+1)^4)*(1+L)^4 ≤
      (245760 / e^4) * X := calc
    _ ≤ 4*(3*(X:ℝ))*(1280 / (e*L)^4)*(16*L^4) := by
      gcongr
      linarith only [hx]
    _ = _ := by field_simp [he.ne', (show L ≠ 0 by linarith only [hL])]; ring
  have hHalf : (X : ℝ)^(1/2:ℝ) * (X : ℝ)^(1/2:ℝ) = X := by rw [← Real.rpow_add hx']; norm_num
  have hSmall' : (w:ℝ)^2080*(1+L)^4 ≤ 16*X := calc
    _ ≤ (X:ℝ)^(1/2:ℝ) * (16*(X:ℝ)^(1/2:ℝ)) := by
      apply mul_le_mul hErr (hLo.trans ?_) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by simpa [L] using hSmall) (by norm_num)
    _ = _ := by linarith only [hHalf]
  apply (le_div_iff₀ (pow_pos hL' 4)).mpr
  have hm := mul_le_mul_of_nonneg_right hs (pow_nonneg hL'.le 4)
  linarith only [hm, hMain, hSmall']

theorem right_supply_order :
    ∃ γ c C : ℝ, 0 < γ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * (X:ℝ) / (1 + Real.log X)^4 ≤ ((projections X γ).card:ℝ) ∧
      ((projections X γ).card:ℝ) ≤ C * X / (1 + Real.log X)^4 := by
  obtain ⟨γ, c, hγ, hc, hl⟩ := distinct_right_supply
  obtain ⟨C, hC, hu⟩ := right_capacity hγ
  exact ⟨γ, c, C, hγ, hc, hC, hl.and hu⟩

#print axioms right_supply_order

end Chen39RightProjectionUpper
