import QuantRowsToJoint39Assembly
import Chen39FiveNormalizedRoots

/-! Two independent exact masks and their two independently bounded Fourier terms. -/
namespace Chen39TwoMaskedAssembly

open Finset Filter ChenSquareSample ChenSquareSample.ChenMinor QuantRowsToJoint39Assembly
open scoped Classical BigOperators Topology

open private ChenPrescribedProgressions.mask ChenPrescribedProgressions.log_power_le from
  Conjectures.Goldbach.ChenPrescribedProgressions
open private Chen39SignedFourier.card_abs_le_of_l2 from Chen39SignedFourier

theorem row_lower_independent (T d a b : ℕ) (νL νR mL mR eL eR δL δR fL fR UL UR : ℕ → ℝ)
    (hν : ∀ n, 0 ≤ νR n) (hm : ∀ n, 0 ≤ mL n)
    (hfL : ∀ n, 0 ≤ fL n) (hfR : ∀ n, 0 ≤ fR n)
    (hUL : ∀ n, fL n ≤ UL n) (hUR : ∀ n, fR n ≤ UR n)
    (hl : ∀ n, mL n+eL n-δL n ≤ νL n) (hr : ∀ n, mR n+eR n-δR n ≤ νR n) :
    rowPair T d a b (fun v => mL v*fL v) (fun u => mR u*fR u) +
      rowPair T d a b (fun v => eL v*UL v) (fun u => νR u*fR u) +
      rowPair T d a b (fun v => mL v*fL v) (fun u => eR u*UR u) -
      rowPair T d a b (fun v => δL v*fL v) (fun u => νR u*fR u) -
      rowPair T d a b (fun v => mL v*fL v) (fun u => δR u*fR u) -
      rowPair T d a b (fun v => |eL v| * (UL v-fL v)) (fun u => νR u*fR u) -
      rowPair T d a b (fun v => mL v*fL v) (fun u => |eR u| * (UR u-fR u)) ≤
      rowPair T d a b (fun v => νL v*fL v) (fun u => νR u*fR u) := by
  simp only [rowPair,pairValue,← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro v _
  dsimp only [ChenPrescribedProgressions.mask]
  by_cases hv : Nat.mod v d = a <;> by_cases hu : Nat.mod (T-v) d = b
  · simp only [ite_eq_left hv,ite_eq_left hu]
    exact Chen39FiveNormalizedRoots.two_mask_pointwise
      (hν (T-v)) (hm v) (hfL v) (hfR (T-v)) (hl v) (hr (T-v)) (hUL v) (hUR (T-v))
  all_goals simp [*]

theorem row_lower (T d a b : ℕ) (ν m e δ fL fR UL UR : ℕ → ℝ)
    (hν : ∀ n, 0 ≤ ν n) (hm : ∀ n, 0 ≤ m n)
    (hfL : ∀ n, 0 ≤ fL n) (hfR : ∀ n, 0 ≤ fR n)
    (hUL : ∀ n, fL n ≤ UL n) (hUR : ∀ n, fR n ≤ UR n)
    (hLower : ∀ n, m n+e n-δ n ≤ ν n) :
    rowPair T d a b (fun v => m v*fL v) (fun u => m u*fR u) +
      rowPair T d a b (fun v => e v*UL v) (fun u => ν u*fR u) +
      rowPair T d a b (fun v => m v*fL v) (fun u => e u*UR u) -
      rowPair T d a b (fun v => δ v*fL v) (fun u => ν u*fR u) -
      rowPair T d a b (fun v => m v*fL v) (fun u => δ u*fR u) -
      rowPair T d a b (fun v => |e v| * (UL v-fL v)) (fun u => ν u*fR u) -
      rowPair T d a b (fun v => m v*fL v) (fun u => |e u| * (UR u-fR u)) ≤
      rowPair T d a b (fun v => ν v*fL v) (fun u => ν u*fR u) :=
  row_lower_independent T d a b ν ν m m e e δ δ fL fR UL UR hν hm hfL hfR hUL hUR hLower hLower

noncomputable def rowErrors (N d a b : ℕ) (ν m uL uR fL fR : ℕ → ℝ) (t : ℝ) : Finset ℕ :=
  ((range (4*N+1)).filter (fun T => t ≤ |rowPair T d a b uL (fun q => ν q*fR q)|)) ∪
    ((range (4*N+1)).filter (fun T => t ≤ |rowPair T d a b (fun p => m p*fL p) uR|))

noncomputable def exceptions (N d : ℕ) (ν m uL uR fL fR : ℕ → ℝ) (t : ℝ) : Finset ℕ :=
  ((range d) ×ˢ (range d)).biUnion fun r => rowErrors N d r.1 r.2 ν m uL uR fL fR t

theorem not_exception {N T d a b : ℕ} {ν m uL uR fL fR : ℕ → ℝ} {t : ℝ}
    (ha : a < d) (hb : b < d) (hT : T ≤ 4*N)
    (hGood : T ∉ exceptions N d ν m uL uR fL fR t) :
    |rowPair T d a b uL (fun q => ν q*fR q)| < t ∧
      |rowPair T d a b (fun p => m p*fL p) uR| < t := by
  have hrow : T ∉ rowErrors N d a b ν m uL uR fL fR t := by
    intro h
    exact hGood (mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨mem_range.mpr ha,mem_range.mpr hb⟩,h⟩)
  simpa [rowErrors,mem_range.mpr (by omega : T < 4*N+1),not_or,not_le] using hrow

theorem exceptions_card {N d : ℕ} {ν m uL uR fL fR : ℕ → ℝ} {L J t : ℝ}
    (hd : 0 < d) (ht : 0 < t) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hνOut : ∀ q, q ∉ Ioc N (2*N) → ν q = 0)
    (hmOut : ∀ q, q ∉ Ioc N (2*N) → m q = 0)
    (hULOut : ∀ q, q ∉ Ioc N (2*N) → uL q = 0)
    (hUROut : ∀ q, q ∉ Ioc N (2*N) → uR q = 0)
    (hν : ∀ q ∈ Ioc N (2*N), |ν q| ≤ L) (hm : ∀ q ∈ Ioc N (2*N), |m q| ≤ L)
    (hfL : ∀ q ∈ Ioc N (2*N), |fL q| ≤ 1) (hfR : ∀ q ∈ Ioc N (2*N), |fR q| ≤ 1)
    (hFourL : FourierBound (Ioc N (2*N)) uL J) (hFourR : FourierBound (Ioc N (2*N)) uR J) :
    ((exceptions N d ν m uL uR fL fR t).card : ℝ) ≤ (d : ℝ)^2*(2*J^2*((N : ℝ)*L^2)/t^2) := by
  have hRow (a b : ℕ) (ha : a < d) (hb : b < d) :
      ((rowErrors N d a b ν m uL uR fL fR t).card : ℝ) ≤ 2*J^2*((N : ℝ)*L^2)/t^2 := by
    have heL := Chen39SignedFourier.weighted_error_l2 (b := b) hd ha hJ hL zero_le_one
      hULOut hνOut hFourL hν hfR
    have heR := Chen39SignedFourier.weighted_error_l2 (b := a) hd hb hJ hL zero_le_one
      hUROut hmOut hFourR hm hfL
    have auxL : (∑ T ∈ range (4*N+1), (rowPair T d a b uL (fun q => ν q*fR q))^2) ≤
        J^2*((N : ℝ)*L^2) := by simpa only [rowPair,Chen39SignedFourier.weightedRowError,mul_one] using heL
    have auxR : (∑ T ∈ range (4*N+1), (rowPair T d a b (fun p => m p*fL p) uR)^2) ≤
        J^2*((N : ℝ)*L^2) := by
      simp_rw [rowPair_swap _ d a b]
      simpa only [rowPair,Chen39SignedFourier.weightedRowError,mul_one] using heR
    have hFL := Chen39SignedFourier.card_abs_le_of_l2 ht auxL
    have hFR := Chen39SignedFourier.card_abs_le_of_l2 ht auxR
    unfold rowErrors
    calc
      _ ≤ _ + _ := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ _ := (add_le_add hFL hFR).trans_eq (by ring)
  let R := (range d) ×ˢ (range d)
  let E := fun p : ℕ × ℕ => rowErrors N d p.1 p.2 ν m uL uR fL fR t
  let B := 2*J^2*((N : ℝ)*L^2)/t^2
  calc
    (_ : ℝ) ≤ ∑ p ∈ R, ((E p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ R, B := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      exact hRow p.1 p.2 (mem_range.mp ha) (mem_range.mp hb)
    _ = _ := by simp [R,B,pow_two]

/-- The power-saving tail for the common eight-root model scale (N/log^6 N). -/
theorem eventual_power_exceptions {κ c A : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ (d : ℕ) (ν m uL uR fL fR : ℕ → ℝ),
      let L := Real.log ((3*N : ℕ) : ℝ)
      let t := c*(N : ℝ)/L^6
      0 < d →
      (∀ q, q ∉ Ioc N (2*N) → ν q = 0) → (∀ q, q ∉ Ioc N (2*N) → m q = 0) →
      (∀ q, q ∉ Ioc N (2*N) → uL q = 0) → (∀ q, q ∉ Ioc N (2*N) → uR q = 0) →
      (∀ q ∈ Ioc N (2*N), |ν q| ≤ A*L) → (∀ q ∈ Ioc N (2*N), |m q| ≤ A*L) →
      (∀ q ∈ Ioc N (2*N), |fL q| ≤ 1) → (∀ q ∈ Ioc N (2*N), |fR q| ≤ 1) →
      FourierBound (Ioc N (2*N)) uL ((N : ℝ)^(1-κ/2)) →
      FourierBound (Ioc N (2*N)) uR ((N : ℝ)^(1-κ/2)) →
      ((exceptions N d ν m uL uR fL fR t).card : ℝ) ≤ (d : ℝ)^2*(N : ℝ)^(1-κ/2) := by
  have hLg := ChenPrescribedProgressions.log_power_le 14 (half_pos hκ)
    (show 0 < c^2/(2*A^2*2^14) by positivity)
  filter_upwards [hLg,eventually_ge_atTop (3 : ℕ)] with N hLg hN
  intro d ν m uL uR fL fR L t hd hνOut hmOut hULOut hUROut hν hm hfL hfR huL huR
  have hPos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 < L := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hLt : L ≤ 2*Real.log (N : ℝ) := by
    have h3N : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have h3Log := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3N
    change Real.log ((3*N : ℕ) : ℝ) ≤ _
    push_cast
    rw [Real.log_mul (by norm_num) hPos.ne']
    linarith only [h3Log]
  have hPow : L^14 ≤ 2^14*Real.log (N : ℝ)^14 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hL.le hLt 14
  have hPow' : 2*A^2*L^14 ≤ c^2*(N : ℝ)^(κ/2) := calc
    _ ≤ (2*A^2*2^14)*Real.log (N : ℝ)^14 := (mul_le_mul_of_nonneg_left hPow (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left hLg (show 0 ≤ 2*A^2*2^14 by positivity)).trans_eq
      field_simp [hA.ne']
  let J := (N : ℝ)^(1-κ/2)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hJ : 0 ≤ J := Real.rpow_nonneg hPos.le _
  have hCard := exceptions_card hd ht (mul_nonneg hA.le hL.le) hJ hνOut hmOut hULOut hUROut
    hν hm hfL hfR huL huR
  apply hCard.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg (d : ℝ))
  have hJ' : J^2*(N : ℝ) = (N : ℝ)^(3-κ) := by
    dsimp only [J]
    rw [show (3-κ : ℝ) = (1-κ/2)*(2 : ℕ)+1 by push_cast; ring,
      Real.rpow_add hPos,Real.rpow_mul_natCast hPos.le,Real.rpow_one]
  calc
    _ = (2*A^2*L^14/c^2)*(N : ℝ)^(1-κ) := by
      rw [show 2*J^2*((N : ℝ)*(A*L)^2) = (2*A^2*L^2)*(J^2*(N : ℝ)) by ring,hJ']
      dsimp only [t]
      rw [show (3-κ : ℝ) = (1-κ)+(2 : ℕ) by push_cast; ring,
        Real.rpow_add hPos,Real.rpow_natCast]
      field_simp [hPos.ne',hL.ne',hc.ne']
    _ ≤ (N : ℝ)^(κ/2)*(N : ℝ)^(1-κ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hPos.le _)
      exact (div_le_iff₀ (by positivity : 0 < c^2)).mpr (hPow'.trans_eq (by ring))
    _ = _ := by rw [← Real.rpow_add hPos]; congr 1; ring

#print axioms row_lower
#print axioms row_lower_independent
#print axioms not_exception
#print axioms exceptions_card
#print axioms eventual_power_exceptions

end Chen39TwoMaskedAssembly
