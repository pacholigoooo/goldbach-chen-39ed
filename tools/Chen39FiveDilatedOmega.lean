import Chen39FiveDilatedBudgets
import Chen39FiveDilatedSquareTails
import QuantRowsToJoint39Omega

/-! A relative exponential sieve tail for the three uncontrolled forms. -/
namespace Chen39FiveDilatedOmega

open Finset Filter ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.RoughModel ChenSquareSample.ChenMinor
open Chen39FiveDilatedGeometry Chen39FiveDilatedMasks Chen39FiveDilatedScale Chen39FiveDilatedBudgets
open Chen39FiveDilatedSquareTails (sevenProduct)
open Chen39FiveDilatedBox (witnesses)
open Chen39FiveDilatedMoment ChenEightAffineMoment39
open Chen39FiveNormalized (restored)
open QuantRowsToJoint39Omega (logFactorCap log_factor_cap_pays)
open QuantRowsToJoint39Auxiliary (maskExponent)
open scoped Classical BigOperators Topology

open private ChenSquareSample.RoughModel.tau_pos from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d
open private ChenSquareSample.WindowModel.distinct_divisors from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def markedFactors (p q : ℕ) : ℕ :=
  p.primeFactorsList.length + (q+6).primeFactorsList.length + (q+8).primeFactorsList.length

private theorem add_mod_left (n j p : ℕ) : (n+j)%p=(n%p+j)%p := by
  rw [Nat.add_mod n j p,Nat.add_mod (n%p) j p,Nat.mod_mod]

/-- Small-prime cleanliness implies precisely the wheel conditions needed
for the common relative moment. -/
theorem wheel_of_clean {S v Y : ℕ} (hv : 0 < v) (hS : v ≤ S) (hY : 7 ≤ Y)
    (hL : clean false Y v) (hR : clean true Y (rightValue (S-v))) : wheelOk (5*S+1) v := by
  let q := rightValue (S-v)
  have h₂ := (hL 2 (Nat.mem_primesLE.mpr ⟨by omega,by decide⟩)).1
  obtain ⟨h₃,h₃',_⟩ := hL 3 (Nat.mem_primesLE.mpr ⟨by omega,by decide⟩)
  obtain ⟨h₅,h₅',_⟩ := hL 5 (Nat.mem_primesLE.mpr ⟨by omega,by decide⟩)
  obtain ⟨h₇,h₇',h₇''⟩ := hL 7 (Nat.mem_primesLE.mpr ⟨hY,by decide⟩)
  obtain ⟨hQ₇,hQ₇₂,hQ₇₆,hQ₇₈⟩ := hR 7 (Nat.mem_primesLE.mpr ⟨hY,by decide⟩)
  change ¬ 7∣restored v at h₇''
  change ¬ 7∣q at hQ₇
  change ¬ 7∣q+2 at hQ₇₂
  change ¬ 7∣q+6 at hQ₇₆
  change ¬ 7∣q+8 at hQ₇₈
  have hq : q%7=((5*S+1)%7+7-(5*(v%7))%7)%7 := by dsimp only [q,rightValue]; omega
  simp only [Nat.dvd_iff_mod_eq_zero,restored] at h₂ h₃ h₃' h₅ h₅' h₇ h₇' h₇'' hQ₇ hQ₇₂ hQ₇₆ hQ₇₈
  have hMul7 : (5*v-2)%7=(5*(v%7)+5)%7 := by omega
  rw [add_mod_left v 2 7] at h₇'
  rw [hMul7] at h₇''
  rw [add_mod_left q 2 7] at hQ₇₂
  rw [add_mod_left q 6 7] at hQ₇₆
  rw [add_mod_left q 8 7] at hQ₇₈
  have hV₇ : 1 ≤ v%7 ∧ v%7 ≤ 4 := by
    have hLt := Nat.mod_lt v (by decide : 0 < 7)
    generalize v%7=z at h₇ h₇' h₇'' hLt ⊢
    interval_cases z <;> norm_num at *
  have hQ₇' : 2 ≤ q%7 ∧ q%7 ≤ 4 := by
    have hLt := Nat.mod_lt q (by decide : 0 < 7)
    generalize q%7=z at hQ₇ hQ₇₂ hQ₇₆ hQ₇₈ hLt ⊢
    interval_cases z <;> norm_num at *
  have hV₆ : v%6=5 := by
    have h₂' := Nat.mod_mod_of_dvd v (by decide : 2 ∣ 6)
    have hB := Nat.mod_mod_of_dvd v (by decide : 3 ∣ 6)
    rw [← h₂'] at h₂
    rw [← hB] at h₃
    rw [add_mod_left v 2 3,← hB] at h₃'
    have hLt := Nat.mod_lt v (by decide : 0 < 6)
    generalize v%6=z at h₂ h₃ h₃' hLt ⊢
    interval_cases z <;> norm_num at *
  unfold wheelOk
  rw [← hq]
  exact ⟨hV₆,h₅,by omega,hV₇.1,hV₇.2,hQ₇'.1,hQ₇'.2⟩

private theorem witness_domain {N S Y : ℕ} (hY : 7 ≤ Y) {v : ℕ} (hv : v ∈ witnesses N S Y) :
    v ∈ Ioc N (2*N) ∧ S-v ∈ Ioc N (2*N) ∧ wheelOk (5*S+1) v ∧
      ∀ p ∈ Y.primesLE, (v : ZMod p) ∉ roots S p := by
  obtain ⟨hVI,hUI,_,_,hL,hR⟩ := mem_filter.mp hv
  have hv₀ := (Nat.zero_le N).trans_lt (mem_Ioc.mp hVI).1
  have hvS : v ≤ S := by have := (mem_Ioc.mp hUI).1; omega
  exact ⟨hVI,hUI,wheel_of_clean hv₀ hvS hY hL hR, roots_of_both (right := false) hv₀ hvS hL hR⟩

private theorem squarefree_divisor_power {n : ℕ} (h : Squarefree n) :
    (2 : ℝ)^n.primeFactorsList.length ≤ (n.divisors.card : ℝ) := by
  have hc : n.primeFactors.card = n.primeFactorsList.length :=
    List.toFinset_card_of_nodup h.nodup_primeFactorsList
  rw [← hc]
  exact_mod_cast ChenSquareSample.WindowModel.distinct_divisors (Nat.pos_of_ne_zero h.ne_zero)

private theorem power_marked_le_moment {N S Y v : ℕ} (hw : v ∈ witnesses N S Y)
    (hSQ : Squarefree (sevenProduct S v)) :
    (2 : ℝ)^markedFactors (restored v) (rightValue (S-v)) ≤ moment S 1 v := by
  have hv := mem_filter.mp hw
  have hOne (i : Fin 8) : 1 ≤ ((forms S i v).divisors.card : ℝ) :=
    Nat.one_le_cast.mpr (ChenSquareSample.RoughModel.tau_pos (physical_forms hv.1 hv.2.1 i).1)
  have hDvd (i : Fin 7) : Chen39FiveDilatedSquareTails.forms S i v ∣ sevenProduct S v :=
    dvd_prod_of_mem (fun i => Chen39FiveDilatedSquareTails.forms S i v) (mem_univ i)
  have h₂ : Squarefree (restored v) := hSQ.squarefree_of_dvd (hDvd 2)
  have h₅ : Squarefree (rightValue (S-v)+6) := hSQ.squarefree_of_dvd (hDvd 5)
  have h₆ : Squarefree (rightValue (S-v)+8) := hSQ.squarefree_of_dvd (hDvd 6)
  let f (i : Fin 8) := ((forms S i v).divisors.card : ℝ)
  let I : Finset (Fin 8) := {2,5,6}
  have hProd : (∏ i ∈ I,f i) ≤ ∏ i,f i :=
    prod_le_prod_of_subset_of_one_le₀ (subset_univ I) (fun i _ => zero_le_one.trans (hOne i)) (fun i _ _ => hOne i)
  have hI : ∏ i ∈ I,f i = f 2*f 5*f 6 := by
    have h₂₅ : (2 : Fin 8) ≠ 5 := by decide
    have h₂₆ : (2 : Fin 8) ≠ 6 := by decide
    have h₅₆ : (5 : Fin 8) ≠ 6 := by decide
    simp [I,h₂₅,h₂₆,h₅₆,mul_assoc]
  rw [hI] at hProd
  apply le_trans _ (by simpa only [f,moment,pow_one] using hProd)
  rw [markedFactors,pow_add,pow_add]
  exact mul_le_mul (mul_le_mul (squarefree_divisor_power h₂) (squarefree_divisor_power h₅)
    (by positivity) (Nat.cast_nonneg _)) (squarefree_divisor_power h₆) (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- On the actual line, the points for which the three marked forms have at
least `K` factors cost at most `2⁻ᴷ` times their common relative moment. -/
theorem eventual_factor_tail :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (S Y w K : ℕ) (ζ : ℝ) (A : Finset ℕ),
        let B := 3*long N
        S%6=1 → 7 ≤ Y → Y ≤ w → w ≤ FareyBrun.cut B 131072 →
        0 < ζ → ζ ≤ 1 → ζ*Real.log ((B : ℝ)+3) ≤ Real.log (Y : ℝ) →
        A ⊆ witnesses N S Y → (∀ v ∈ A, Squarefree (sevenProduct S v)) →
        ((A.filter (fun v => K ≤ markedFactors (restored v) (rightValue (S-v)))).card : ℝ) ≤
          C*(N : ℝ)*density (roots S) w*(1/ζ)^D/(2 : ℝ)^K := by
  obtain ⟨C,D,hC,hMom⟩ := physical_divisor_moment 1
  refine ⟨18*C,D,by positivity,?_⟩
  filter_upwards [hMom,eventually_ge_atTop (1 : ℕ)] with N hM hN
  intro S Y w K ζ A B hs hY hYw hw hζ hζ₁ hLog hA hSF
  let P := A.filter (fun v => K ≤ markedFactors (restored v) (rightValue (S-v)))
  let V := density (roots S) w
  have hP (v : ℕ) (hv : v ∈ P) := (mem_filter.mp hv).1
  have hMass := hM S P Y w hs hYw hw (fun v hv => witness_domain hY (hA (hP v hv)))
  have hRatio : logRatio B Y ≤ 1/ζ := full_log_ratio hζ hζ₁ (by omega) hLog
  have hV : 0 ≤ V := (ChenEightDensity39.density_pos _ _ fun p hp => (roots_local S p hp).2).le
  have hB : (B : ℝ) ≤ 18*(N : ℝ) := by exact_mod_cast (show B ≤ 18*N by dsimp only [B,long]; omega)
  have hCap : (∑ v ∈ P,moment S 1 v) ≤ (18*C)*(N : ℝ)*V*(1/ζ)^D := by
    apply hMass.trans
    have hScale : C*(B : ℝ)*V ≤ (18*C)*(N : ℝ)*V :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hC.le) hV).trans_eq (by ring)
    exact mul_le_mul hScale (pow_le_pow_left₀ (Chen39BrunChargeTransfer.log_ratio_nonneg B Y) hRatio D) (by
      exact pow_nonneg (Chen39BrunChargeTransfer.log_ratio_nonneg B Y) D) (by positivity)
  apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) K)).mpr
  calc
    _ = ∑ _v ∈ P,(2 : ℝ)^K := by simp [P,mul_comm]
    _ ≤ ∑ v ∈ P,moment S 1 v := by
      apply sum_le_sum
      intro v hv
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (mem_filter.mp hv).2).trans
        (power_marked_le_moment (hA (hP v hv)) (hSF v (hP v hv)))
    _ ≤ _ := hCap

/-- A fixed additive shift of a logarithmic cap pays any fixed fraction
of the actual common main term, with the `γ/8` cutoff. -/
theorem logarithmic_cap_pays {C c₀ ε : ℝ} (hC : 0 < C) (hc₀ : 0 < c₀) (hε : 0 < ε) (D j : ℕ) :
    ∃ K₀ : ℕ, ∀ Q ≥ 1,
      let ζ := maskExponent (rankAlpha Q) Q j/8
      C*(1/ζ)^D ≤ ε*(c₀*rankAlpha Q^2)^2*(2 : ℝ)^logFactorCap K₀ D Q := by
  let C' := (2 : ℝ)^D*C/(12*100800*ε)
  obtain ⟨K₀,hK⟩ := log_factor_cap_pays (show 0 < C' by dsimp only [C']; positivity) hc₀ D j
  refine ⟨K₀,?_⟩
  intro Q hQ ζ
  have h := mul_le_mul_of_nonneg_left (hK Q hQ) (show 0 ≤ 100800*ε by positivity)
  apply (le_of_eq _).trans (h.trans_eq (by ring))
  dsimp only [C',ζ]
  rw [show (1 : ℝ)/(maskExponent (rankAlpha Q) Q j/8)=2*(1/(maskExponent (rankAlpha Q) Q j/4)) by ring,mul_pow]
  field_simp [hε.ne']

#print axioms wheel_of_clean
#print axioms eventual_factor_tail
#print axioms logarithmic_cap_pays

end Chen39FiveDilatedOmega
