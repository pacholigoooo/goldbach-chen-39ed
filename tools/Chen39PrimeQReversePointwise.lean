import Chen39PrimeQReverseActual

/-! The named pointwise Chen triple is contained in the paid reverse stock. -/

namespace Chen39PrimeQReversePointwise

open Finset Filter ChenSquareSample.BrunCut
open Chen39PrimeQReverseActual Chen39ReverseBlockWeights Chen39ReverseFareyBrun
open Chen39TripleSwitch (sixRoots switchedUnitRoots)
open Chen39TripleSwitchBV (lowPrimes highPrimes)
open Chen39TripleBVCompression (smallResidues_eq)
open Chen39PrimeQTwoCompanions (primeWindow)
open Chen39TrueChenShiftTransfer (rightWheel)
open ChenAllResidueRows (stripFive)
open ChenSquareSample.ChenMinor (powerFloor)
open QuantRowsToJoint39OneSideP2 (SwitchedTriple)
open scoped Classical Topology
noncomputable section

/-- All physical low gates are read on the same translated product. -/
theorem bad_small_empty {n w q : ℕ} (hqN : q ≤ n)
    (hq : Clean w q) (hv : Clean w (q+2)) (hu : Clean w (stripFive (q+8)))
    (hp : Clean w (n-q)) (hp₂ : Clean w (n-q+2)) :
    badSmall n w (q+6) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hBad
  obtain ⟨hMem,hHit⟩ := mem_filter.mp hBad
  obtain ⟨hPrime,h₇,hpw⟩ := mem_smallPrimes.mp hMem
  have hPrimeW : p ∈ w.primesLE := Nat.mem_primesLE.mpr ⟨hpw,hPrime⟩
  have hz := (smallResidues_eq hPrime).mp hHit
  obtain ⟨hz₀,hzRoots⟩ := mem_erase.mp hz
  have no_zero (k : ℕ) (hn : ¬p∣k) : (k:ZMod p)≠0 :=
    fun hh => hn ((ZMod.natCast_eq_zero_iff k p).mp hh)
  have hnq := no_zero q (hq p hPrimeW)
  have hnv := no_zero (q+2) (hv p hPrimeW)
  have hnu := no_zero (q+8) (fun h =>
    hu p hPrimeW ((Chen39PrimeQWholeWindow.divisor_strip hPrime h₇).2 h))
  have hnp := no_zero (n-q) (hp p hPrimeW)
  have hnp₂ := no_zero (n-q+2) (hp₂ p hPrimeW)
  simp only [sixRoots,mem_insert,mem_singleton] at hzRoots
  rcases hzRoots with h|h|h|h|h|h
  · exact hz₀ h
  · apply hnu
    push_cast at h ⊢
    linear_combination h
  · apply hnv
    push_cast at h ⊢
    linear_combination h
  · apply hnq
    push_cast at h
    linear_combination h
  · apply hnp
    rw [Nat.cast_sub hqN]
    push_cast at h
    linear_combination -h
  · apply hnp₂
    rw [Nat.cast_add,Nat.cast_sub hqN]
    push_cast at h
    linear_combination -h

private theorem cast_cube_root (X : ℕ) :
    ((X:ℝ)^(1/3:ℝ))^3 = X := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X),
    show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]

theorem switch_point_of_triple {X n b w q : ℕ} (hX : 480 ≤ X)
    (hqW : q ∈ primeWindow X) (hq : q.Prime) (hRow : q%1050=b)
    (hSmall : badSmall n w (q+6)=∅)
    (hT : Clean (powerFloor X (91/1000)) (q+6)) (hTriple : SwitchedTriple X (q+6)) :
    q ∈ switchPoints X n b w ⌈(X:ℝ)^(1/11:ℝ)⌉₊ ⌈(X:ℝ)^(1/3:ℝ)⌉₊ := by
  obtain ⟨r,s,v,hr,hs,hv,hr₃,hs₃,hv₃,hsv,hProd⟩ := hTriple
  have hQ : q+6≤X := by
    have hW := (mem_Ioc.mp hqW).2
    omega
  have hX₁ : (1:ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
  have hX₀ : (0:ℝ) ≤ X := Nat.cast_nonneg X
  have hrd : r ∣ q+6 := hProd ▸ dvd_trans (dvd_mul_right r s) (dvd_mul_right (r*s) v)
  have hrd' : powerFloor X (91/1000) < r := by
    by_contra! h
    exact hT r (Nat.mem_primesLE.mpr ⟨h,hr⟩) hrd
  have hL : ⌈(X:ℝ)^(1/11:ℝ)⌉₊ ≤ r := by
    apply Nat.ceil_le.mpr
    refine (Real.rpow_le_rpow_of_exponent_le hX₁ (by norm_num :
      (1/11:ℝ) ≤ 91/1000)).trans ?_
    have hfloor : (⌊(X:ℝ)^(91/1000:ℝ)⌋₊+1:ℕ) ≤ r := by
      simpa only [powerFloor] using (Nat.succ_le_iff.mpr hrd')
    exact ((Nat.lt_floor_add_one ((X:ℝ)^(91/1000:ℝ))).le).trans
      (by exact_mod_cast hfloor)
  have hrs : r<s := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 3).trans hr₃)) hs₃
  have hrv : r<v := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h 3).trans hr₃)) hv₃
  have hProd' : r^3<r*s*v := by
    rw [pow_succ,pow_two]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hrs hr.pos) hr.pos).trans_le
      (Nat.mul_le_mul_left _ hrv.le)
  have hrHi : r < ⌈(X:ℝ)^(1/3:ℝ)⌉₊ := by
    apply Nat.lt_ceil.mpr
    by_contra! h
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hX₀ _) h 3
    rw [cast_cube_root] at hh
    have hh' : X≤r^3 := by exact_mod_cast hh
    exact (not_le_of_gt ((hProd'.trans_le (hProd ▸ hQ)).trans_le hh')) le_rfl
  have high_cut (p : ℕ) (hp : X < p^3) : ⌈(X:ℝ)^(1/3:ℝ)⌉₊ ≤ p := by
    apply Nat.ceil_le.mpr
    by_contra! h
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg p) h.le 3
    rw [cast_cube_root] at hh
    exact (not_le_of_gt hp) (by exact_mod_cast hh)
  have hsd : s ∣ q+6 := hProd ▸ (dvd_mul_left s r).trans (dvd_mul_right _ v)
  have hvd : v ∣ q+6 := hProd ▸ dvd_mul_left v _
  have hPos : 0 < q+6 := by omega
  have hsX := (Nat.le_of_dvd hPos hsd).trans hQ
  have hvX := (Nat.le_of_dvd hPos hvd).trans hQ
  apply mem_filter.mpr
  exact ⟨hqW,hq,hRow,hSmall,r,mem_filter.mpr ⟨mem_Ico.mpr ⟨hL,hrHi⟩,hr⟩,
    s,mem_filter.mpr ⟨mem_Icc.mpr ⟨high_cut s hs₃,hsX⟩,hs⟩,
    v,mem_filter.mpr ⟨mem_Icc.mpr ⟨high_cut v hv₃,hvX⟩,hv⟩,hsv,hProd.symm⟩

/-- The actual indicator in the pointwise Chen inequality has the
unconditional switched upper bound, on the same physical prime set. -/
theorem pointwise_debit (K : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, let w := sharedCut K X
      let S := ⌊(X:ℝ)^(249/1000:ℝ)⌋₊
      ∀ n : ℕ, ∀ F : Finset ℕ, (∀ q ∈ F, q ∈ primeWindow X ∧ q.Prime ∧
        q%1050=rightWheel n ∧ q≤n ∧ Clean w q ∧ Clean w (q+2) ∧
        Clean w (stripFive (q+8)) ∧ Clean w (n-q) ∧ Clean w (n-q+2) ∧
        Clean (powerFloor X (91/1000)) (q+6)) →
        (∑ q ∈ F with SwitchedTriple X (q+6), Real.log q)/2 ≤
          Real.log X/2 *
            (((548263/1000000:ℝ)/24 * (X:ℝ) / Real.log X) /
                (1050:ℕ).totient * forwardFareyModel n K w *
                ((Real.exp Real.eulerMascheroniConstant+η)*largeSiftDensity w S) +
              ε*(X:ℝ)/Real.log X^(6:ℝ) + 12) := by
  filter_upwards [actual_weighted_switch_debit K hε hη,eventually_ge_atTop (480:ℕ)]
    with X hBound hX
  dsimp only
  intro n F hF
  refine (div_le_div_of_nonneg_right ?_ (by norm_num)).trans (hBound n)
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hQ
    obtain ⟨hq,hT⟩ := mem_filter.mp hQ
    obtain ⟨hW,hPrime,hRow,hN,hq₀,hv,hu,hp,hp₂,hClean⟩ := hF q hq
    exact switch_point_of_triple hX hW hPrime hRow
      (bad_small_empty hN hq₀ hv hu hp hp₂) hClean hT
  · intro q hq _
    have hPrime := (mem_filter.mp hq).2.1
    exact Real.log_nonneg (by exact_mod_cast hPrime.one_lt.le)

#print axioms switch_point_of_triple
#print axioms pointwise_debit

end
end Chen39PrimeQReversePointwise
