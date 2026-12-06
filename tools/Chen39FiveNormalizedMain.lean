import Chen39FiveNormalizedRoots
import ChenEightAffineMoment39

/-! The actual eight-root lower count in a normalized physical row. -/
namespace Chen39FiveNormalizedMain

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open Chen39FiveNormalized Chen39FiveNormalizedRoots
open scoped Classical BigOperators Topology

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenEightAffineMoment39.eventually_density_floor from ChenEightAffineMoment39
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

noncomputable def roughRowFor (R : (p : ℕ) → Finset (ZMod p)) (N s w b : ℕ) : Finset ℕ :=
  (sifted R w (N+1) (2*N)).filter fun v => s-v ∈ Ioc N (2*N) ∧ v ≡ b [MOD 210]

noncomputable def roughRow (N s w b : ℕ) : Finset ℕ := roughRowFor (roots s) N s w b

noncomputable def rounding (w : ℕ) : ℝ := width w * ((w^(8*(256+2)) : ℕ) : ℝ)^2

private theorem prime_dvd_210_le_seven {p : ℕ} (hp : p.Prime) (hd : p ∣ 210) : p ≤ 7 := by
  rw [show (210 : ℕ) = 2*3*5*7 by decide] at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with ((h | h) | h) | h
  all_goals exact (Nat.le_of_dvd (by decide) h).trans (by decide)

private theorem model_wheel_density (R : (p : ℕ) → Finset (ZMod p)) (w : ℕ)
    (hSmall : ∀ p, p.Prime → p ≤ 7 → R p = ∅) :
    (∏ p ∈ w.primesLE.filter (fun p => ¬ p ∣ 210), (1-localMass R p)) = density R w := by
  unfold density
  apply prod_subset (filter_subset ..)
  intro p hp hnot
  by_cases hd : p ∣ 210
  · have hp' := Nat.prime_of_mem_primesLE hp
    have h7 := prime_dvd_210_le_seven hp' hd
    norm_num [localMass,hSmall p hp' h7]
  · exact (hnot (mem_filter.mpr ⟨hp,hd⟩)).elim

theorem row_geometry {N s b : ℕ} (hN : 1000 ≤ N) (hb : b < 210)
    (hLo : 5*N ≤ 2*s) (hHi : 2*s ≤ 7*N) :
    ∃ a, a ≡ b [MOD 210] ∧
      ∀ v ∈ Icc a (a+210*(N/840)), v ≤ s ∧ v ∈ Ioc N (2*N) ∧ s-v ∈ Ioc N (2*N) := by
  let lo := max (N+1) (s-2*N)
  let hi := min (2*N) (s-(N+1))
  let a := lo + ((b+210-lo%210)%210)
  have ha : lo ≤ a ∧ a < lo+210 := by dsimp only [a]; omega
  have hLen : N ≤ 2*(hi-lo)+4 := by dsimp only [lo,hi]; omega
  have hEnds : a+210*(N/840) ≤ hi := by omega
  have hMod : a ≡ b [MOD 210] := by unfold Nat.ModEq a; omega
  refine ⟨a,hMod,?_⟩
  intro v hv
  obtain ⟨hvl,hvu⟩ := mem_Icc.mp hv
  have hlo : lo ≤ v := ha.1.trans hvl
  have hhi : v ≤ hi := hvu.trans hEnds
  simp only [lo,hi] at hlo hhi
  simp only [mem_Ioc]
  omega

/-- On each admissible wheel row, the actual lower term retains all factors
of the target-dependent Euler product. -/
theorem finite_rough_row_for (R : (p : ℕ) → Finset (ZMod p)) {N s w b : ℕ} (hN : 1000 ≤ N)
    (hW : 2 ≤ w) (hb : b < 210) (hLo : 5*N ≤ 2*s) (hHi : 2*s ≤ 7*N)
    (hLocal : ∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5)
    (hSmall : ∀ p, p.Prime → p ≤ 7 → R p = ∅) :
    (N : ℝ)/1680 * density R w - rounding w ≤ ((roughRowFor R N s w b).card : ℝ) := by
  obtain ⟨a,ha,hGeom⟩ := row_geometry hN hb hLo hHi
  have hSkip (p : ℕ) (hp : p ∈ w.primesLE) (hd : p ∣ 210) : (a : ZMod p) ∉ R p := by
    have hp' := Nat.prime_of_mem_primesLE hp
    rw [hSmall p hp' (prime_dvd_210_le_seven hp' hd)]
    exact notMem_empty _
  have h := ChenEightSieve39.sifted_affine_lower_eight R w a 210 (N/840) hW (by decide) hSkip hLocal
  rw [model_wheel_density R w hSmall] at h
  have hSub : (sifted R w a (a+210*(N/840))).filter (fun v => v ≡ a [MOD 210]) ⊆ roughRowFor R N s w b := by
    intro v hv
    obtain ⟨hvS,hvMod⟩ := mem_filter.mp hv
    obtain ⟨hvI,hvRoot⟩ := mem_filter.mp hvS
    obtain ⟨_,hvV,hvU⟩ := hGeom v hvI
    obtain ⟨hvL,hvH⟩ := mem_Ioc.mp hvV
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hvH⟩,hvRoot⟩,hvU,hvMod.trans ha⟩
  have hLen : (N : ℝ)/840 ≤ (↑(N/840 : ℕ) : ℝ)+1 := by
    have hn : N ≤ (N/840+1)*840 := by omega
    have hn' : (N : ℝ) ≤ (((N/840 : ℕ) : ℝ)+1)*840 := by exact_mod_cast hn
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 840)).mpr hn'
  have hV := (ChenEightDensity39.density_pos R w fun p hp => (hLocal p hp).2).le
  have hL := mul_le_mul_of_nonneg_right hLen hV
  have hL' : (N : ℝ)/1680*density R w ≤
      (((N/840 : ℕ) : ℝ)+1)*density R w/2 := by linarith only [hL]
  exact (sub_le_sub_right hL' (rounding w)).trans
    (h.trans (Nat.cast_le.mpr (card_le_card hSub)))

theorem finite_rough_row_bound {N s w b : ℕ} (hN : 1000 ≤ N) (hW : 2 ≤ w) (hb : b < 210)
    (hLo : 5*N ≤ 2*s) (hHi : 2*s ≤ 7*N) :
    (N : ℝ)/1680 * density (roots s) w - rounding w ≤ ((roughRow N s w b).card : ℝ) :=
  finite_rough_row_for (roots s) hN hW hb hLo hHi (roots_local s)
    (fun p _ hp => by simp only [roots,ite_eq_right (not_lt_of_ge hp)])

private theorem eventually_rounding :
    ∀ᶠ N : ℕ in atTop, ∀ (R : (p : ℕ) → Finset (ZMod p)) (w : ℕ), 2 ≤ w → w ≤ FareyBrun.cut (3*N) 131072 →
      (∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5) →
      rounding w ≤ (N : ℝ)/3360 * density R w := by
  obtain ⟨C,hC,hWidth⟩ := ChenSquareSample.ChenMinor.width_log
  have hLog := ChenPrescribedProgressions.log_power_le 1 (by norm_num : (0 : ℝ) < 1/8)
    (show 0 < 1/(2*C) by positivity)
  have hL₁ := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  have hGrow := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5/8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 10080
  have hScale := ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually
    ((ChenEightAffineMoment39.eventually_density_floor.and hLog).and (hL₁.and hGrow))
  filter_upwards [hScale,eventually_ge_atTop (2 : ℕ)] with N hScale hN R w hw hwcut hLocal
  obtain ⟨⟨hDensity,hLog⟩,hL₁,hGrow⟩ := hScale
  let B := 3*N
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hB₁ : 1 ≤ (B : ℝ) := Nat.one_le_cast.mpr hB
  have hBpos : 0 < (B : ℝ) := zero_lt_one.trans_le hB₁
  have hwB := hwcut.trans ((FareyBrun.cut_le_sqrt B 131072 hB (by decide)).trans (Nat.sqrt_le_self B))
  have hwR : (w : ℝ) ≤ (B : ℝ)^(1/131072 : ℝ) :=
    (Nat.cast_le.mpr hwcut).trans (Nat.floor_le (Real.rpow_nonneg hBpos.le _))
  have hWpow : ((w^(8*(256+2)) : ℕ) : ℝ)^2 ≤ (B : ℝ)^(1/8 : ℝ) := by
    push_cast
    rw [← pow_mul]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hwR _).trans
    rw [← Real.rpow_mul_natCast hBpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hB₁ (by norm_num)
  have hL₁' : 1 ≤ Real.log (B : ℝ) := hL₁
  have hwidth : width w ≤ (B : ℝ)^(1/8 : ℝ) := calc
    _ ≤ C*(1+Real.log (B : ℝ)) := hWidth B w (by omega) hwB
    _ ≤ (2*C)*Real.log (B : ℝ) := by
      have h : 1+Real.log (B : ℝ) ≤ 2*Real.log (B : ℝ) := by linarith only [hL₁']
      exact (mul_le_mul_of_nonneg_left h hC.le).trans_eq (by ring)
    _ ≤ _ := by
      change Real.log (B : ℝ)^1 ≤ 1/(2*C)*(B : ℝ)^(1/8 : ℝ) at hLog
      rw [pow_one] at hLog
      apply (mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2*C by positivity)).trans_eq
      field_simp [hC.ne']
  have hV := hDensity R w hwB hLocal
  change (10080 : ℝ) ≤ (B : ℝ)^(5/8 : ℝ) at hGrow
  have hSize := mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hBpos.le (1/4 : ℝ))
  rw [← Real.rpow_add hBpos,
    show (5 : ℝ)/8+1/4 = 1+(-(1/8)) by norm_num,
    Real.rpow_add hBpos,Real.rpow_one] at hSize
  calc
    rounding w ≤ (B : ℝ)^(1/8 : ℝ)*(B : ℝ)^(1/8 : ℝ) :=
      mul_le_mul hwidth hWpow (by positivity) (by positivity)
    _ = (B : ℝ)^(1/4 : ℝ) := by rw [← Real.rpow_add hBpos]; norm_num
    _ ≤ (B : ℝ)/10080*(B : ℝ)^(-(1/8 : ℝ)) := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 10080)).mpr (by simpa only [mul_comm] using hSize)
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (B : ℝ)/10080)).trans_eq
      dsimp only [B]
      push_cast
      ring

theorem eventual_rough_row_for :
    ∀ᶠ N : ℕ in atTop, ∀ (R : (p : ℕ) → Finset (ZMod p)) (s w b : ℕ),
      2 ≤ w → w ≤ FareyBrun.cut (3*N) 131072 → b < 210 → 5*N ≤ 2*s → 2*s ≤ 7*N →
      (∀ p, p.Prime → (R p).card ≤ 8 ∧ localMass R p ≤ 4/5) →
      (∀ p, p.Prime → p ≤ 7 → R p = ∅) → (N : ℝ)/3360*density R w ≤ ((roughRowFor R N s w b).card : ℝ) := by
  filter_upwards [eventually_rounding,eventually_ge_atTop (1000 : ℕ)] with N hR hN R s w b hw hwcut hb hLo hHi hLocal hSmall
  have h := finite_rough_row_for R hN hw hb hLo hHi hLocal hSmall
  linarith only [h,hR R w hw hwcut hLocal]

theorem eventual_rough_row_count :
    ∀ᶠ N : ℕ in atTop, ∀ (s w b : ℕ), 2 ≤ w → w ≤ FareyBrun.cut (3*N) 131072 → b < 210 →
      5*N ≤ 2*s → 2*s ≤ 7*N → (N : ℝ)/3360*density (roots s) w ≤ ((roughRow N s w b).card : ℝ) := by
  filter_upwards [eventual_rough_row_for] with N hR s w b hw hwcut hb hLo hHi
  exact hR (roots s) s w b hw hwcut hb hLo hHi (roots_local s)
    (fun p _ hp => by simp only [roots,ite_eq_right (not_lt_of_ge hp)])

#print axioms row_geometry
#print axioms finite_rough_row_bound
#print axioms eventual_rough_row_for
#print axioms eventual_rough_row_count

end Chen39FiveNormalizedMain
