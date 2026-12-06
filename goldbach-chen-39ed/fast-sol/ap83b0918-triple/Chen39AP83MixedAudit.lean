import Conjectures.Goldbach.FrontierGrhMediumZones
import Chen39AP83ArcGeometry

namespace Chen39AP83MixedAudit

open Finset Filter
open GoldbachFourthMoment (phase phase_add)
open scoped Classical Topology
noncomputable section

def phaseWeight (u : ℕ) : ℝ := if u.Prime then Real.log (u : ℝ) else 0

def insideSum (a M : ℕ) (t : ℝ) : ℂ :=
  GoldbachWindow.poly (M + 1) (fun k => (phaseWeight (3*k+a) : ℂ)) t

def majorArcs (Q M : ℕ) : Set ℝ :=
  {t | ∃ d a : ℕ, 1 ≤ d ∧ d ≤ Q ∧ a ≤ d ∧ a.Coprime d ∧
    |t - (a : ℝ) / d| ≤ (Q : ℝ) / (M : ℝ)}

def commonQ (U : ℕ) : ℕ := (Nat.log 2 (5 * U + 6)) ^ 12
def commonMinor (L U : ℕ) : Set ℝ := (majorArcs (commonQ U) (L-2))ᶜ
def uLower (X : ℕ) : ℕ := (5 * X / 6 + 8) / 5
def uUpper (X : ℕ) : ℕ := (7 * X / 8 + 2) / 5

/-- The fixed modulus-three specialization of `InsideProgression.MinorSupInput`. -/
def ModThreeMinorSup : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (3 : ℝ) * Real.log (N : ℝ)^48 ≤ Real.sqrt N →
    ∀ a : ℕ, a < 3 → a.Coprime 3 → ∀ t ∈ Set.Icc (0 : ℝ) 1,
    t ∈ (majorArcs (Nat.log 2 (N+2)^12) (N/3))ᶜ →
    ‖insideSum a (N/3) t‖ ≤ K * ((N/3 : ℕ) : ℝ) / Real.log (N : ℝ)^4

private theorem phase_int (m : ℤ) : phase (m : ℝ) = 1 := by
  unfold phase
  have h : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def ordinaryCoefficient (L U u : ℕ) : ℂ :=
  if u ∈ Ioc L U then (phaseWeight u : ℂ) else 0

def ordinarySpectrum (L U : ℕ) (t : ℝ) : ℂ :=
  GoldbachWindow.poly (U + 1) (ordinaryCoefficient L U) t

def ordinaryTerm (u : ℕ) (t : ℝ) : ℂ := (phaseWeight u : ℂ) * phase ((u : ℝ) * t)

theorem ordinary_spectrum_eq_interval (L U : ℕ) (t : ℝ) :
    ordinarySpectrum L U t = ∑ u ∈ Ioc L U, ordinaryTerm u t := by
  have hI : ((range (U+1)).filter (· ∈ Ioc L U)) = Ioc L U := by
    ext u
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [ordinarySpectrum, GoldbachWindow.poly, ← hI, sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : u ∈ Ioc L U <;> simp [ordinaryCoefficient, ordinaryTerm, hu]

private theorem sum_on_residue (a M : ℕ) (ha : a < 3) (f : ℕ → ℂ) :
    (∑ k ∈ range (M+1), f (a+3*k)) =
      ∑ u ∈ (range (a+3*M+1)).filter (fun u => u % 3 = a), f u := by
  refine sum_bij' (fun k _ => a+3*k) (fun u _ => u/3) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have hk' := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
  · intro u hu
    obtain ⟨h, hr⟩ := mem_filter.mp hu
    have h' := mem_range.mp h
    exact mem_range.mpr (by omega)
  · intro k _
    omega
  · intro u hu
    have h := (mem_filter.mp hu).2
    omega

private theorem residue_prefix (a E : ℕ) (ha : a < 3) (haE : a ≤ E) (t : ℝ) :
    (∑ u ∈ (range (E + 1)).filter (fun u => u % 3 = a), ordinaryTerm u t) =
      phase ((a : ℝ) * t) * insideSum a ((E-a)/3) (3*t) := by
  let M := (E-a)/3
  have hFin : (range (E + 1)).filter (fun u => u % 3 = a) =
      (range (a+3*M+1)).filter (fun u => u % 3 = a) := by
    ext u
    simp only [mem_filter, mem_range]
    dsimp [M]
    omega
  rw [hFin, ← sum_on_residue a M ha (fun u => ordinaryTerm u t),
    insideSum, GoldbachWindow.poly, mul_sum]
  apply sum_congr rfl
  intro k _
  unfold ordinaryTerm
  rw [show a + 3*k = 3*k + a by omega]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul, phase_add]
  rw [show (3 : ℝ) * (k : ℝ) * t = (k : ℝ) * (3*t) by ring]
  ring

private theorem residue_window (a L U : ℕ) (ha : a < 3) (haL : a ≤ L)
    (hLU : L ≤ U) (t : ℝ) :
    (∑ u ∈ (Ioc L U).filter (fun u => u % 3 = a), ordinaryTerm u t) =
      phase ((a : ℝ) * t) *
        (insideSum a ((U-a)/3) (3*t) - insideSum a ((L-a)/3) (3*t)) := by
  let P (E : ℕ) := (range (E+1)).filter (fun u => u % 3 = a)
  have hSub : P L ⊆ P U := by
    intro u hu
    have h := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h.1; omega), h.2⟩
  have hEq : P U \ P L = (Ioc L U).filter (fun u => u % 3 = a) := by
    apply Finset.ext
    intro u
    rw [Finset.mem_sdiff]
    change ((u ∈ (range (U+1)).filter (fun u => u%3=a)) ∧
      u ∉ (range (L+1)).filter (fun u => u%3=a)) ↔ _
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  rw [← hEq, sum_sdiff_eq_sub hSub]
  change (∑ u ∈ (range (U+1)).filter (fun u => u%3=a), ordinaryTerm u t) -
    (∑ u ∈ (range (L+1)).filter (fun u => u%3=a), ordinaryTerm u t) = _
  rw [residue_prefix a U ha (haL.trans hLU), residue_prefix a L ha haL, mul_sub]

/-- Modulus one is implemented with two reduced modulus-three rows,
each kept at the actual endpoints. The prime 3 is below this window. -/
theorem ordinary_spectrum_eq_mod_three {L U : ℕ} (hL : 3 ≤ L) (hLU : L ≤ U) (t : ℝ) :
    ordinarySpectrum L U t =
      phase t * (insideSum 1 ((U-1)/3) (3*t) - insideSum 1 ((L-1)/3) (3*t)) +
      phase (2*t) * (insideSum 2 ((U-2)/3) (3*t) - insideSum 2 ((L-2)/3) (3*t)) := by
  have hSplit :
      (∑ u ∈ Ioc L U, ordinaryTerm u t) =
      (∑ u ∈ (Ioc L U).filter (fun u => u%3=1), ordinaryTerm u t) +
      (∑ u ∈ (Ioc L U).filter (fun u => u%3=2), ordinaryTerm u t) := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro u hu
    have hUL : L < u := (mem_Ioc.mp hu).1
    by_cases h1 : u % 3 = 1
    · simp [h1]
    by_cases h2 : u % 3 = 2
    · simp [h2]
    have hDiv : 3 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    have hNon : ¬ u.Prime := by
      intro hp
      rcases (Nat.dvd_prime hp).mp hDiv with h | h <;> omega
    simp [ordinaryTerm, phaseWeight, hNon, h1, h2]
  rw [ordinary_spectrum_eq_interval, hSplit, residue_window 1 L U (by decide) (by omega) hLU,
    residue_window 2 L U (by decide) (by omega) hLU]
  norm_num

private theorem inside_sum_add_nat (a M j : ℕ) (t : ℝ) :
    insideSum a M (t + (j : ℝ)) = insideSum a M t := by
  unfold insideSum GoldbachWindow.poly
  apply sum_congr rfl
  intro k _
  rw [mul_add, phase_add]
  have hPhase : phase ((k : ℝ) * (j : ℝ)) = 1 := by
    simpa only [Int.cast_mul, Int.cast_natCast] using phase_int ((k : ℤ) * (j : ℤ))
  rw [hPhase, mul_one]

def scaledFrac (t : ℝ) : ℝ := 3*t - ((⌊3*t⌋₊ : ℕ) : ℝ)

/-- The wider common cover uses denominators at most 3Q and half-width
Q/(L-4). Allowing unreduced centers makes the same set on the unit interval. -/
def enlargedMajor (L U : ℕ) : Set ℝ :=
  {t | ∃ d a : ℕ, 0 < d ∧ d ≤ 3 * commonQ U ∧ a ≤ d ∧
    |t - (a : ℝ) / d| ≤ (commonQ U : ℝ) / ((L-4 : ℕ) : ℝ)}

theorem original_minor_of_enlarged {L U : ℕ} (hL : 4 < L) {t : ℝ}
    (hm : t ∉ enlargedMajor L U) : t ∈ commonMinor L U := by
  intro ht
  obtain ⟨d, a, hd, hq, ha, _, hδ⟩ := ht
  have hPos : (0 : ℝ) < ((L-4 : ℕ) : ℝ) := by exact_mod_cast (show 0 < L-4 by omega)
  have hDen : ((L-4 : ℕ) : ℝ) ≤ ((L-2 : ℕ) : ℝ) := by exact_mod_cast (show L-4 ≤ L-2 by omega)
  exact hm ⟨d, a, hd, by omega, ha, hδ.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hPos hDen)⟩

theorem scaled_minor_of_enlarged {L U Q M : ℕ} (hL : 4 < L) (hCommon : 0 < commonQ U)
    (hQ : Q ≤ commonQ U) (hM : L-4 ≤ 3*M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hm : t ∉ enlargedMajor L U) :
    scaledFrac t ∈ Set.Icc (0 : ℝ) 1 ∧
      scaledFrac t ∈ (majorArcs Q M)ᶜ := by
  let j : ℕ := ⌊3*t⌋₊
  have htLt : t < 1 := by
    apply lt_of_le_of_ne ht.2
    intro he
    have h0 : |t - (1 : ℝ) / (1 : ℕ)| = 0 := by norm_num [he]
    exact hm ⟨1, 1, by decide, by omega, by decide, h0.le.trans (by unfold commonQ; positivity)⟩
  have hFloor : (j : ℝ) ≤ 3*t := Nat.floor_le (mul_nonneg (by norm_num) ht.1)
  have hj : j ≤ 2 := by
    have h3 : (j : ℝ) < 3 := by linarith only [hFloor, htLt]
    have h : j < 3 := by exact_mod_cast h3
    omega
  have hHigh : 3*t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hMem : scaledFrac t ∈ Set.Icc (0 : ℝ) 1 := by
    change 0 ≤ 3*t - (j : ℝ) ∧ 3*t - (j : ℝ) ≤ 1
    exact ⟨by linarith only [hFloor], by linarith only [hHigh]⟩
  refine ⟨hMem, ?_⟩
  intro hNear
  obtain ⟨d, c, hd, hdQ, hc, _, hNear⟩ := hNear
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hNum : c + j*d ≤ 3*d := by
    calc c + j*d ≤ d + 2*d := Nat.add_le_add hc (Nat.mul_le_mul_right d hj)
         _ = _ := by ring
  have he : scaledFrac t - (c : ℝ) / d =
      3 * (t - ((c+j*d : ℕ) : ℝ) / (3*d : ℕ)) := by
    change (3*t - (j : ℝ)) - (c : ℝ) / d = _
    push_cast
    field_simp [hd']
    ring
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at hNear
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hLpos : (0 : ℝ) < ((L-4 : ℕ) : ℝ) := by exact_mod_cast (show 0 < L-4 by omega)
  have hDen : (((L-4) : ℕ) : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hM
  have hQR : (Q : ℝ) ≤ commonQ U := by exact_mod_cast hQ
  have hD : |t - ((c+j*d : ℕ) : ℝ) / (3*d : ℕ)| ≤ (Q : ℝ) / (3 * M) := by
    have hThree : (0 : ℝ) < 3 := by norm_num
    apply le_of_mul_le_mul_left _ hThree
    calc
      _ ≤ (Q : ℝ) / M := hNear
      _ = _ := by field_simp [hMpos.ne']
  have hWidth : (Q : ℝ) / (3*M) ≤ (commonQ U : ℝ) / ((L-4 : ℕ) : ℝ) :=
    (div_le_div_of_nonneg_right hQR (by positivity)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hLpos hDen)
  exact hm ⟨3*d, c+j*d, by omega, by omega, hNum, hD.trans hWidth⟩

private theorem inside_sum_scaled_frac (a M : ℕ) (t : ℝ) :
    insideSum a M (3*t) = insideSum a M (scaledFrac t) := by
  conv_lhs => rw [show 3*t = scaledFrac t + ((⌊3*t⌋₊ : ℕ) : ℝ) by unfold scaledFrac; ring]
  exact inside_sum_add_nat _ _ _ _

private theorem modulus_three_eventually : ∀ᶠ N : ℕ in atTop,
    (3 : ℝ) * Real.log (N : ℝ) ^ 48 ≤ Real.sqrt N := by
  have h := (isLittleO_log_rpow_rpow_atTop 48 (by norm_num : (0 : ℝ) < 1/2)).def
    (by norm_num : (0 : ℝ) < 1/3)
  have hR : ∀ᶠ x : ℝ in atTop, 3 * Real.log x ^ 48 ≤ Real.sqrt x := by
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    change ‖(Real.log x) ^ (48 : ℝ)‖ ≤ (1/3 : ℝ) * ‖x ^ (1/2 : ℝ)‖ at hx
    rw [show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx1) _),
      Real.norm_of_nonneg (Real.sqrt_nonneg x)] at hx
    linarith
  exact tendsto_natCast_atTop_atTop.eventually hR

theorem physical_ordinary_minor_sup (hsup : ModThreeMinorSup) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ∉ enlargedMajor (uLower X) (uUpper X) →
      ‖ordinarySpectrum (uLower X) (uUpper X) t‖ ≤
        C * (X : ℝ) / Real.log (X : ℝ)^4 := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp modulus_three_eventually
  obtain ⟨K, hK, N₀, hUniform⟩ := hsup
  refine ⟨64*K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 480 (12 * max B N₀))]
    with X hX t ht hm
  let L := uLower X
  let U := uUpper X
  have hXL : 480 ≤ X := (le_max_left _ _).trans hX
  have hXA : 12 * max B N₀ ≤ X := (le_max_right _ _).trans hX
  have hL : 4 < L := by dsimp [L, uLower]; omega
  have hLU : L ≤ U := by dsimp [L, U, uLower, uUpper]; omega
  have hUX : U ≤ X := by dsimp [U, uUpper]; omega
  have hQ : 0 < commonQ U := by
    unfold commonQ
    exact pow_pos (Nat.log_pos (by decide) (by omega)) _
  have hPrime (E a : ℕ) (hLE : L ≤ E) (hEU : E ≤ U) (ha : a = 1 ∨ a = 2) :
      ‖insideSum a ((E-a)/3) (3*t)‖ ≤
        16*K*(X : ℝ) / Real.log (X : ℝ)^4 := by
    let M := (E-a)/3
    let N := 3*M+a
    have hM : N / 3 = M := by dsimp [N, M]; omega
    have hLow : X ≤ 6*L := by dsimp [L, uLower]; omega
    have hNear : E ≤ N + 2 := by dsimp [N, M]; omega
    have hNlo : X ≤ 12*N := by omega
    have hNhi : N ≤ E := by dsimp [N, M]; omega
    have hDen : L-4 ≤ 3*M := by dsimp [M]; omega
    have hN₀ : N₀ ≤ N := by have := le_max_right B N₀; omega
    have hNB : B ≤ N := by have := le_max_left B N₀; omega
    have hQ' : (Nat.log 2 (N+2))^12 ≤ commonQ U := by
      unfold commonQ
      exact Nat.pow_le_pow_left (Nat.log_mono_right (b := 2) (by omega)) 12
    obtain ⟨hf, hsmall⟩ := scaled_minor_of_enlarged (M := N / 3)
      hL hQ hQ' (by rwa [hM]) ht hm
    have haC : a.Coprime 3 := by rcases ha with rfl | rfl <;> decide
    have hS := hUniform N hN₀ (hB N hNB) a (by omega) haC _ hf hsmall
    rw [hM] at hS
    rw [inside_sum_scaled_frac]
    have hNMin : 12 ≤ N := by omega
    have hSq : X ≤ N^2 := hNlo.trans (by
      rw [pow_two]; exact Nat.mul_le_mul_right _ hNMin)
    have hNp : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hXp : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hlg := Real.log_le_log (by positivity : (0 : ℝ) < X)
      (show (X : ℝ) ≤ (N : ℝ)^2 by exact_mod_cast hSq)
    rw [Real.log_pow] at hlg
    norm_num at hlg
    have hP := pow_le_pow_left₀
      (show 0 ≤ Real.log (X : ℝ) / 2 by positivity)
      (show Real.log (X : ℝ) / 2 ≤ Real.log (N : ℝ) by linarith) 4
    have hMR : (M : ℝ) ≤ X := by exact_mod_cast (show M ≤ X by dsimp [N, M] at *; omega)
    refine hS.trans ?_
    calc
      _ ≤ K*(X : ℝ) / Real.log (N : ℝ)^4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMR hK.le) (by positivity)
      _ ≤ K*(X : ℝ) / (Real.log (X : ℝ)/2)^4 :=
        div_le_div_of_nonneg_left (by positivity)
          (pow_pos (div_pos (Real.log_pos hXp) (by norm_num)) 4) hP
      _ = _ := by
        field_simp [(Real.log_pos hXp).ne']
        ring
  rw [ordinary_spectrum_eq_mod_three (show 3 ≤ L by omega) hLU]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, phase_norm, phase_norm,
    one_mul, one_mul]
  have h1 := (norm_sub_le _ _).trans (add_le_add
    (hPrime U 1 hLU le_rfl (Or.inl rfl)) (hPrime L 1 le_rfl hLU (Or.inl rfl)))
  have h2 := (norm_sub_le _ _).trans (add_le_add
    (hPrime U 2 hLU le_rfl (Or.inr rfl)) (hPrime L 2 le_rfl hLU (Or.inr rfl)))
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem ordinary_coefficient_energy {L U X : ℕ} (hU : U ≤ X) :
    (∑ u ∈ range (U+1), ‖ordinaryCoefficient L U u‖^2) ≤
      Real.log 4 * (X : ℝ) * Real.log (X : ℝ) := by
  let S := (range (U+1)).filter (fun u => u ∈ Ioc L U ∧ u.Prime)
  have hSub : S ⊆ Nat.primesLE X := by
    intro u hu
    obtain ⟨hBound, _, hp⟩ := mem_filter.mp hu
    exact Nat.mem_primesLE.mpr ⟨(Nat.lt_succ_iff.mp (mem_range.mp hBound)).trans hU, hp⟩
  calc
    _ = ∑ u ∈ S, Real.log (u : ℝ)^2 := by
      change _ = ∑ u ∈ ((range (U+1)).filter (fun u => u ∈ Ioc L U ∧ u.Prime)),
        Real.log (u : ℝ)^2
      rw [sum_filter]
      apply sum_congr rfl
      intro u _
      by_cases hu : u ∈ Ioc L U
      · rw [ordinaryCoefficient, ite_eq_left hu, phaseWeight]
        by_cases hp : u.Prime
        · rw [ite_eq_left hp, ite_eq_left (And.intro hu hp), Complex.norm_real,
            Real.norm_eq_abs, sq_abs]
        · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.2)]
          simp
      · simp [ordinaryCoefficient, hu]
    _ ≤ ∑ u ∈ S, Real.log (X : ℝ) * Real.log (u : ℝ) := by
      apply sum_le_sum
      intro u hu
      obtain ⟨huX, hup⟩ := Nat.mem_primesLE.mp (hSub hu)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hup.pos) (by exact_mod_cast huX))
        (Real.log_natCast_nonneg u)
    _ = Real.log (X : ℝ) * ∑ u ∈ S, Real.log (u : ℝ) := by rw [mul_sum]
    _ ≤ _ := by
      have h := sum_le_sum_of_subset_of_nonneg hSub
        (fun u _ _ => Real.log_natCast_nonneg u)
      rw [← Chebyshev.theta_eq_sum_primesLE_log] at h
      exact (mul_le_mul_of_nonneg_left (h.trans
        (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg X))) (Real.log_natCast_nonneg X)).trans_eq (by ring)

#print axioms ordinary_spectrum_eq_mod_three
#print axioms original_minor_of_enlarged
#print axioms scaled_minor_of_enlarged
#print axioms physical_ordinary_minor_sup
#print axioms ordinary_coefficient_energy

end
end Chen39AP83MixedAudit
