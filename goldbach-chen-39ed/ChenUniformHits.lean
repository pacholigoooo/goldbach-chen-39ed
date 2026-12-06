import ChenFixedRightEndpoint
import ChenUniformResidue
import ChenTwoPrimeCover

/-!
Transferring a uniform count of Chen primes in residue classes to true targets
with the same prescribed right endpoint costs at most that endpoint at the edge
of the original interval.
-/

namespace ChenUniformHits

open Finset Filter ChenSquareSample Chen39NextPositive ChenSeventeenProgressions ChenFixedRightEndpoint
open scoped Classical Topology
open private ChenFixedRightEndpoint.card_le_hits_add_q from ChenFixedRightEndpoint

private theorem eventually_absorb (C : ℝ) (hC : 0 < C) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) →
      2 * (B : ℝ) ≤ C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) := by
  let L := 2 * (B : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  filter_upwards [eventually_ge_atTop 1,
    eventually_scale_log_pow_le 2 (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hC hL)] with X hX hsmall
  intro d hd hdX
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hdp : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < (d : ℝ) ^ 2 * scaleLog X ^ 2 := mul_pos (sq_pos_of_pos hdp) (sq_pos_of_pos (scale_log_pos X))
  have hpow : (d : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ((X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hdp.le hdX _
      _ = _ := by rw [← Real.rpow_mul_natCast hXp.le]; norm_num
  have hs : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = X := by
    rw [← Real.rpow_add hXp]; norm_num
  have hboth : (d : ℝ) ^ 2 * scaleLog X ^ 2 ≤ C / L * (X : ℝ) := by
    calc
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (C / L * (X : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hpow hsmall (sq_nonneg _) (Real.rpow_nonneg hXp.le _)
      _ = _ := by rw [mul_left_comm, hs]
  have hscaled := mul_le_mul_of_nonneg_left hboth hL.le
  have heq : L * (C / L * (X : ℝ)) = C * X := by field_simp
  rw [heq] at hscaled
  exact (show 2 * (B : ℝ) ≤ L by dsimp [L]; linarith).trans ((le_div_iff₀ hden).mpr hscaled)

/-- Uniform in all indicated moduli, admissible left residues and bounded true right endpoints. -/
theorem bounded_shifts_of_uniform_left {θ C : ℝ} (hθ : θ ≤ 1 / 4) (hC : 0 < C) (X₀ : ℕ)
    (hleft : ∀ X ≥ X₀, ∀ d a : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ →
      a < d → a % 6 = 5 → (a * (a + 2)).Coprime d →
      C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) ≤ ((rightClassChens X d a).card : ℝ)) (B : ℕ) :
    ∃ X₁ : ℕ, ∀ X ≥ X₁, ∀ d a q : ℕ, 0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ →
      a < d → a % 6 = 5 → (a * (a + 2)).Coprime d → q ≤ B → q % 6 = 5 →
      IsChen q → IsChen (q + 6) →
      (C / 2) * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop 1, eventually_absorb C hC B] with X hX hXpos hMargin
  intro d a q hd h6d hdX ha ha6 hcop hB hq6 hq hq'
  have hXone : 1 ≤ (X : ℝ) := by exact_mod_cast hXpos
  have hCap := hMargin d hd (hdX.trans (Real.rpow_le_rpow_of_exponent_le hXone hθ))
  have hCount := hleft X hX d a hd h6d hdX ha ha6 hcop
  have hTail : ((rightClassChens X d a).card : ℝ) ≤
      ((fixedRightHits X d ((a + q) % d) q).card : ℝ) + q := by
    exact_mod_cast ChenFixedRightEndpoint.card_le_hits_add_q (X := X) (dvd_refl d) h6d ha ha6 rfl hq6 hq hq'
  have hBR : (q : ℝ) ≤ B := by exact_mod_cast hB
  rw [show (C / 2) * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) =
      (C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2)) / 2 by ring]
  linarith only [hCap, hCount, hTail, hBR]

/-- A single positive power range and constant apply to every admissible class
and every right endpoint up to the fixed bound B. -/
theorem genuine_covered_rows (B : ℕ) :
    ∃ θ K : ℝ, 0 < θ ∧ θ ≤ 1 / 32 ∧ 0 < K ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ d a q : ℕ,
      0 < d → 6 ∣ d → (d : ℝ) ≤ (X : ℝ) ^ θ → a < d → a % 6 = 5 →
      (a * (a + 2)).Coprime d → q ≤ B → q % 6 = 5 → IsChen q → IsChen (q + 6) →
      K * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) ≤
        ((fixedRightHits X d ((a + q) % d) q).card : ℝ) := by
  obtain ⟨θ, C, hθ, hθupper, hC, X₀, hleft⟩ := ChenUniformResidue.right_chens_log_two_uniform
  obtain ⟨X₁, hbound⟩ := bounded_shifts_of_uniform_left (by linarith : θ ≤ 1 / 4) hC X₀ hleft B
  exact ⟨θ, C / 2, hθ, hθupper, half_pos hC, X₁, hbound⟩

private theorem prime_support_lcm_six (d : ℕ) (hd : 0 < d) :
    ((d.lcm 6).primeFactors.filter (fun p => 5 ≤ p)) ⊆ d.primeFactors.filter (fun p => 5 ≤ p) := by
  intro p hp
  obtain ⟨hmem, h5⟩ := mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hprod := (Nat.dvd_of_mem_primeFactors hmem).trans (Nat.lcm_dvd_mul d 6)
  have hp6 : ¬ p ∣ 6 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 6) h
    rcases (show p = 5 ∨ p = 6 by omega) with rfl | rfl
    · exact (by decide : ¬ 5 ∣ 6) h
    · exact (by decide : ¬ Nat.Prime 6) hprime
  exact mem_filter.mpr ⟨hprime.mem_primeFactors ((hprime.dvd_mul.mp hprod).resolve_right hp6) hd.ne', h5⟩

/-- Every eligible class with at most two distinct prime divisors of its modulus above three
contains many actual targets throughout a uniform power range. The chosen q depends only on
the modulus and class and is fixed before the scale X is selected. -/
theorem positive_in_every_two_prime_class :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ d n : ℕ, 0 < d → n % 6 = 4 →
      (d.primeFactors.filter (fun p => 5 ≤ p)).card ≤ 2 →
      ∃ q ∈ ChenTwoPrimeCover.endpoints, IsChen q ∧ IsChen (q + 6) ∧ ∀ X ≥ X₀,
        (d : ℝ) ≤ (X : ℝ) ^ θ →
        C * (X : ℝ) / ((d : ℝ) ^ 2 * scaleLog X ^ 2) ≤
          ((fixedRightHits X d (n % d) q).card : ℝ) := by
  obtain ⟨θ, K, hθ, _, hK, X₁, hbound⟩ := genuine_covered_rows 107
  have ht : 0 < θ / 2 := half_pos hθ
  have hGrow := (tendsto_rpow_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨X₂, hthreshold⟩ := eventually_atTop.mp (hGrow.eventually_ge_atTop 6)
  refine ⟨θ / 2, K / 36, ht, by positivity, max (max X₁ X₂) 1, ?_⟩
  intro d n hd hn hcard
  let D := d.lcm 6
  have hdD : d ∣ D := Nat.dvd_lcm_left d 6
  have h6D : 6 ∣ D := Nat.dvd_lcm_right d 6
  have hD : 0 < D := Nat.lcm_pos hd (by decide)
  have hcardD := (card_le_card (prime_support_lcm_six d hd)).trans hcard
  obtain ⟨q, hqSet, hq, hq6, a, ha, hres, hacop⟩ :=
    ChenTwoPrimeCover.choose_target_residue (d := D) hD hn hcardD
  have haq : a + q ≡ n [MOD D] := hres
  have haSix : a % 6 = 5 := by
    have he := haq.of_dvd h6D
    change (a + q) % 6 = n % 6 at he
    omega
  refine ⟨q, hqSet, hq.1, hq.2, ?_⟩
  intro X hX hdX
  have hX₁ : X₁ ≤ X := ((le_max_left X₁ X₂).trans (le_max_left _ _)).trans hX
  have hX₂ : X₂ ≤ X := ((le_max_right X₁ X₂).trans (le_max_left _ _)).trans hX
  have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by have := (le_max_right (max X₁ X₂) 1).trans hX; omega)
  have hmod : (D : ℝ) ≤ 6 * d := by
    have ht' := Nat.le_of_dvd (Nat.mul_pos hd (by decide : 0 < 6)) (Nat.lcm_dvd_mul d 6)
    dsimp [D]
    exact_mod_cast (show d.lcm 6 ≤ 6 * d by simpa only [Nat.mul_comm] using ht')
  have hBig : (6 : ℝ) ≤ (X : ℝ) ^ (θ / 2) := hthreshold X hX₂
  have hdRange : (D : ℝ) ≤ (X : ℝ) ^ θ := by
    calc
      _ ≤ 6 * (d : ℝ) := hmod
      _ ≤ (X : ℝ) ^ (θ / 2) * (X : ℝ) ^ (θ / 2) :=
        mul_le_mul hBig hdX (Nat.cast_nonneg _) (Real.rpow_nonneg hXp.le _)
      _ = _ := by rw [← Real.rpow_add hXp, show θ / 2 + θ / 2 = θ by ring]
  have hCount := hbound X hX₁ D a q hD h6D hdRange ha haSix hacop
    (ChenTwoPrimeCover.endpoints_bound hqSet) hq6 hq.1 hq.2
  rw [hres] at hCount
  have hsub : fixedRightHits X D (n % D) q ⊆ fixedRightHits X d (n % d) q := by
    intro z hz
    obtain ⟨hZ, hZr, hrest⟩ := mem_filter.mp hz
    have he : z ≡ n [MOD D] := hZr
    exact mem_filter.mpr ⟨hZ, he.of_dvd hdD, hrest⟩
  have hdb : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hDb : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsquare := pow_le_pow_left₀ hDb.le hmod 2
  have hden := mul_le_mul_of_nonneg_right hsquare (sq_nonneg (scaleLog X))
  calc
    _ = K * (X : ℝ) / ((6 * (d : ℝ)) ^ 2 * scaleLog X ^ 2) := by
      field_simp [hdb.ne', (scale_log_pos X).ne']
      ring
    _ ≤ K * (X : ℝ) / ((D : ℝ) ^ 2 * scaleLog X ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (sq_pos_of_pos hDb) (sq_pos_of_pos (scale_log_pos X))) hden
    _ ≤ _ := hCount.trans (Nat.cast_le.mpr (card_le_card hsub))

end ChenUniformHits
