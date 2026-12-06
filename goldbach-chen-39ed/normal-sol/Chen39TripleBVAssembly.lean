import Chen39TripleBVApplication

/-! The actual CRT remainder, centered at the coprime reverse stock. -/

namespace Chen39TripleBVAssembly

open Finset Filter OAI.LargePrimeGaps
open Chen39TripleSwitch (lowerShift upperShift)
open Chen39TripleSwitchBV Chen39TripleBVPrimitive Chen39TripleBVApplication
open Chen39TripleBVCompression (SieveRow rowModulus rowResidues rowSupported blockModulus
  smallFactorCount rowCondition classMass)
open scoped Topology Classical

noncomputable def conductorEnvelope (P X Z Y q : ℕ) : ℝ :=
  let f := pairedStock Z Y X * highPrimeStock Y X
  (highStockAbs P (upperShift X) f q + highStockAbs P (lowerShift X) f q +
    lowWindowAbs P Z Y X (lowerShift X) (upperShift X) q) / (2 * (q.totient : ℝ))

theorem conductorEnvelope_nonneg (P X Z Y q : ℕ) : 0 ≤ conductorEnvelope P X Z Y q := by
  unfold conductorEnvelope highStockAbs lowWindowAbs
  exact div_nonneg (add_nonneg (add_nonneg (sum_nonneg fun _ _ => norm_nonneg _)
    (sum_nonneg fun _ _ => norm_nonneg _)) (sum_nonneg fun _ _ => norm_nonneg _)) (by positivity)

theorem conductorEnvelope_bounds_class {P X Z Y q a : ℕ} (hX : 480 ≤ X)
    (hq : 0 < q) (ha : a.Coprime q) :
    |switchError X Z Y q a| ≤ conductorEnvelope P X Z Y q := by
  let : NeZero q := ⟨hq.ne'⟩
  exact switch_error_le_conductor_bands hX ha P

/-- Sum the two endpoint contributions and the one low-conductor window on
exactly the supported set of moduli. -/
theorem conductorEnvelope_sum_le {P X Z Y Q : ℕ} (mods : Finset ℕ) (hMods : mods ⊆ Icc 1 Q)
    {H L : ℝ}
    (hHigh : ∀ u ∈ ({lowerShift X, upperShift X} : Finset ℕ),
      (∑ q ∈ Icc 1 Q,
        highStockAbs P u (pairedStock Z Y X * highPrimeStock Y X) q / (q.totient : ℝ)) ≤ H)
    (hLow : (∑ q ∈ mods, lowWindowAbs P Z Y X (lowerShift X) (upperShift X) q /
        (q.totient : ℝ)) ≤ L) :
    (∑ q ∈ mods, conductorEnvelope P X Z Y q) ≤ H + L / 2 := by
  let f := pairedStock Z Y X * highPrimeStock Y X
  have h₀ (u : ℕ) :
      (∑ q ∈ mods, highStockAbs P u f q / (q.totient : ℝ)) ≤
      ∑ q ∈ Icc 1 Q, highStockAbs P u f q / (q.totient : ℝ) :=
    sum_le_sum_of_subset_of_nonneg hMods fun _ _ _ => by
      unfold highStockAbs
      exact div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have h₁ := (h₀ (upperShift X)).trans (hHigh _ (by simp))
  have h₂ := (h₀ (lowerShift X)).trans (hHigh _ (by simp))
  have hSplit (q : ℕ) : conductorEnvelope P X Z Y q =
      (highStockAbs P (upperShift X) f q / (q.totient : ℝ) +
        highStockAbs P (lowerShift X) f q / (q.totient : ℝ) +
        lowWindowAbs P Z Y X (lowerShift X) (upperShift X) q / (q.totient : ℝ)) / 2 := by
    unfold conductorEnvelope
    simp only [f, ← add_div, div_div, mul_comm (2 : ℝ)]
  simp_rw [hSplit]
  rw [← sum_div, sum_add_distrib, sum_add_distrib]
  linarith only [h₁, h₂, hLow]

theorem actual_moduli_in_range {X w D₁ D₂ Q : ℕ} (Rows : Finset SieveRow)
    (hRows : ∀ R ∈ Rows, rowSupported w R)
    (hSize : ∀ R ∈ Rows, blockModulus R.1 ≤ D₁ ∧ blockModulus R.2 ≤ D₂)
    (h₁ : (D₁ : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ))
    (h₂ : (D₂ : ℝ) ≤ (X : ℝ) ^ (249 / 500 : ℝ))
    (hQ : 1050 * (X : ℝ) ^ (499 / 1000 : ℝ) ≤ (Q : ℝ)) (hX : 0 < X) :
    Rows.image rowModulus ⊆ Icc 1 Q := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hTop : 1050 * D₁ * D₂ ≤ Q := by
    have hTopR : ((1050 * D₁ * D₂ : ℕ) : ℝ) ≤ Q := by
      calc
        _ = 1050 * ((D₁ : ℝ) * D₂) := by push_cast; ring
        _ ≤ 1050 * ((X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (249 / 500 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by norm_num)
        _ ≤ _ := by
          rw [← Real.rpow_add hx, show (1 / 1000 + 249 / 500 : ℝ) = 499 / 1000 by norm_num]
          exact hQ
    exact_mod_cast hTopR
  intro q hq
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hq
  have hD₁ : 0 < blockModulus R.1 := Finset.prod_pos (fun p hp => ((hRows R hR).1 p hp).1.pos)
  have hD₂ : 0 < blockModulus R.2 := Finset.prod_pos (fun p hp => ((hRows R hR).2 p hp).1.pos)
  obtain ⟨hR₁, hR₂⟩ := hSize R hR
  exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (by decide) hD₁) hD₂,
    (Nat.mul_le_mul (Nat.mul_le_mul_left 1050 hR₁) hR₂).trans hTop⟩

theorem high_primes_coprime_actual_moduli {w Y X : ℕ} (Rows : Finset SieveRow)
    (hRows : ∀ R ∈ Rows, rowSupported w R)
    (hCut : ∀ R ∈ Rows, ∀ p ∈ R.2, p < Y) (hw : w < Y) (hY : 7 < Y) :
    ∀ q ∈ Rows.image rowModulus, ∀ v ∈ highPrimes Y X, v.Coprime q := by
  intro q hq v hv
  obtain ⟨R, hR, rfl⟩ := mem_image.mp hq
  obtain ⟨hvB, hp⟩ := mem_filter.mp hv
  have hvY := (mem_Icc.mp hvB).1
  have hwheel : v.Coprime 1050 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    change v ∣ 2 * 3 * 5 * 5 * 7 at hd
    simp only [hp.dvd_mul] at hd
    rcases hd with (((hd | hd) | hd) | hd) | hd <;>
      have hh := Nat.le_of_dvd (by decide) hd <;> omega
  have hblock {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime ∧ p < Y) :
      v.Coprime (blockModulus S) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hpS
    exact hp.coprime_iff_not_dvd.mpr (fun hd =>
      (not_lt_of_ge (hvY.trans (Nat.le_of_dvd (hs p hpS).1.pos hd))) (hs p hpS).2)
  exact (hwheel.mul_right (hblock (fun p hpS =>
    ⟨((hRows R hR).1 p hpS).1, ((hRows R hR).1 p hpS).2.2.trans_lt hw⟩))).mul_right
      (hblock fun p hpS => ⟨((hRows R hR).2 p hpS).1, hCut R hR p hpS⟩)

/-- Clip the analytic envelope by a pointwise mass bound and use only the
second moment of the CRT multiplicities of the actual rows. -/
theorem signed_reverse_sieve_le {P X Z Y n w : ℕ} (hX : 480 ≤ X)
    (Rows : Finset SieveRow) (hRows : ∀ R ∈ Rows, rowSupported w R)
    (weight : SieveRow → ℝ) (hWeight : ∀ R ∈ Rows, |weight R| ≤ 1)
    (cap : ℕ → ℝ) (hCap : ∀ q ∈ Rows.image rowModulus, 0 ≤ cap q)
    (hPoint : ∀ q ∈ Rows.image rowModulus, ∀ a < q, a.Coprime q →
      |switchError X Z Y q a| ≤ cap q)
    {C₁ C₂ A K : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hFirst : (∑ q ∈ Rows.image rowModulus, conductorEnvelope P X Z Y q) ≤
      C₁ * (X : ℝ) / Real.log (X : ℝ) ^ (2 * A + K))
    (hSecond : (∑ q ∈ Rows.image rowModulus,
      ((5 : ℝ) ^ smallFactorCount w q) ^ 2 * cap q) ≤
        C₂ * (X : ℝ) * Real.log (X : ℝ) ^ K) :
    |∑ R ∈ Rows, weight R * ∑ a ∈ rowResidues n R, switchError X Z Y (rowModulus R) a| ≤
      Real.sqrt (C₁ * C₂) * (X : ℝ) / Real.log (X : ℝ) ^ A := by
  let mods := Rows.image rowModulus
  let E (q : ℕ) := min (conductorEnvelope P X Z Y q) (cap q)
  have hqpos (q : ℕ) (hq : q ∈ mods) : 0 < q := by
    obtain ⟨R, hR, rfl⟩ := mem_image.mp hq
    exact Nat.mul_pos (Nat.mul_pos (by decide)
      (Finset.prod_pos (fun p hp => ((hRows R hR).1 p hp).1.pos)))
        (Finset.prod_pos (fun p hp => ((hRows R hR).2 p hp).1.pos))
  have hE (q : ℕ) (hq : q ∈ mods) : 0 ≤ E q :=
    le_min (conductorEnvelope_nonneg P X Z Y q) (hCap q hq)
  have hBound (q : ℕ) (hq : q ∈ mods) (a : ℕ) (ha : a < q) (hc : a.Coprime q) :
      |switchError X Z Y q a| ≤ E q :=
    le_min (conductorEnvelope_bounds_class hX (hqpos q hq) hc) (hPoint q hq a ha hc)
  have hSum₁ : (∑ q ∈ mods, E q) ≤ C₁ * (X : ℝ) / Real.log (X : ℝ) ^ (2 * A + K) :=
    (sum_le_sum fun q _ => min_le_left (conductorEnvelope P X Z Y q) (cap q)).trans hFirst
  have hSum₂ : (∑ q ∈ mods, ((5 : ℝ) ^ smallFactorCount w q) ^ 2 * E q) ≤
      C₂ * (X : ℝ) * Real.log (X : ℝ) ^ K :=
    (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans hSecond
  let x : ℝ := X
  let ell := Real.log x
  have hell : 0 < ell := Real.log_pos (by dsimp [x]; exact_mod_cast (show 1 < X by omega))
  have hX' : 0 ≤ x := Nat.cast_nonneg _
  refine (switch_bv_of_unweighted_envelope Rows hRows weight hWeight E hE hBound).trans ?_
  calc
    _ ≤ Real.sqrt (C₁ * x / ell ^ (2 * A + K)) * Real.sqrt (C₂ * x * ell ^ K) :=
      mul_le_mul (Real.sqrt_le_sqrt hSum₁) (Real.sqrt_le_sqrt hSum₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (C₁ * C₂) * (x / ell ^ A) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hPow : ell ^ (2 * A + K) = (ell ^ A) ^ (2 : ℕ) * ell ^ K := by
        rw [Real.rpow_add hell, show 2 * A = A * (2 : ℕ) by push_cast; ring,
          Real.rpow_mul_natCast hell.le]
      rw [hPow, show C₁ * x / ((ell ^ A) ^ (2 : ℕ) * ell ^ K) * (C₂ * x * ell ^ K) =
          (C₁ * C₂) * (x / ell ^ A) ^ (2 : ℕ) by
            field_simp [ne_of_gt hell, ne_of_gt (Real.rpow_pos_of_pos hell A),
              ne_of_gt (Real.rpow_pos_of_pos hell K)]]
      rw [Real.sqrt_mul (mul_nonneg hC₁ hC₂), Real.sqrt_sq (by positivity)]
    _ = _ := by rw [← mul_div_assoc]

/-- A single unsigned stock on the actual product values. The multiplicity
is the number of ordered low-high-high triples divided by two. -/
noncomputable def switchStockWeight (X Z Y t : ℕ) : ℝ :=
  (∑ x ∈ (lowPrimes Z Y ×ˢ highPrimes Y X) ×ˢ highPrimes Y X,
    if value x = t then (1 : ℝ) else 0) / 2

theorem switch_stock_filter_eq_mass (X Z Y : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ t ∈ (Ioc (lowerShift X) (upperShift X)).filter p, switchStockWeight X Z Y t) =
      windowMass (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X)
        (lowerShift X) (upperShift X) p / 2 := by
  unfold switchStockWeight windowMass
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro x _
  simp only [sum_ite_eq, mem_filter, mem_Ioc, and_assoc]
  split_ifs <;> rfl

noncomputable def rowStockRemainder (X Z Y n : ℕ) (R : SieveRow) : ℝ :=
  let I := Ioc (lowerShift X) (upperShift X)
  (∑ t ∈ I with rowCondition n R t, switchStockWeight X Z Y t) -
    ((rowResidues n R).card : ℝ) *
      ((∑ t ∈ I with t.Coprime (rowModulus R), switchStockWeight X Z Y t) /
        ((rowModulus R).totient : ℝ))

/-- The analytic error is exactly the error in one row of the literal
reverse sieve, including its principal coprime mass and multiplicity. -/
theorem rowStockRemainder_eq {X Z Y n w : ℕ} {R : SieveRow} (hRow : rowSupported w R) :
    rowStockRemainder X Z Y n R =
      ∑ a ∈ rowResidues n R, switchError X Z Y (rowModulus R) a := by
  let I := Ioc (lowerShift X) (upperShift X)
  let h := rowModulus R
  have hClass (a : ℕ) (ha : a ∈ rowResidues n R) :
      classMass I (switchStockWeight X Z Y) h a =
        windowMass (lowPrimes Z Y) (highPrimes Y X) (highPrimes Y X)
          (lowerShift X) (upperShift X) (fun t => t ≡ a [MOD h]) / 2 := by
    have hlt : a < h := mem_range.mp (mem_filter.mp ha).1
    unfold classMass
    change (∑ t ∈ I with t % h = a, switchStockWeight X Z Y t) = _
    have hFilt : I.filter (fun t => t % h = a) = I.filter (fun t => t ≡ a [MOD h]) := by
      ext t
      simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hlt]
    rw [hFilt]
    exact switch_stock_filter_eq_mass X Z Y _
  dsimp only [rowStockRemainder]
  rw [Chen39TripleBVCompression.classMass_partition hRow, switch_stock_filter_eq_mass]
  simp_rw [switchError, centeredError, sub_div]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hPart := sum_congr (s₁ := rowResidues n R) rfl hClass
  rw [hPart]
  simp only [div_div, mul_comm (2 : ℝ), h]

#print axioms conductorEnvelope_sum_le
#print axioms actual_moduli_in_range
#print axioms high_primes_coprime_actual_moduli
#print axioms signed_reverse_sieve_le
#print axioms switch_stock_filter_eq_mass
#print axioms rowStockRemainder_eq

end Chen39TripleBVAssembly
