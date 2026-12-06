import QuantRowsToJoint39MarkedModel
import QuantRowsToJoint39MarkedOverlap

/-! Arithmetic conditions for the two-mark common model. The labels only
alter their designated extra right forms and do not shorten the original
physical reflection window. -/

namespace QuantRowsToJoint39MarkedModel

open Finset
open ChenSquareSample.BrunCut QuantRowsToJoint39WideWheel QuantRowsToJoint39MarkedOverlap
open scoped Classical

open private QuantRowsToJoint39FourMoment.prime_dvd_1050_iff from QuantRowsToJoint39FourMoment

theorem physical_indices {N T D c : ℕ} (hN : 16*D ≤ N) (hc : c < D)
    (hTlo : 5*N ≤ 2*T) (hThi : 2*T ≤ 7*N) :
    ∃ lo hi : ℕ, lo ≤ hi ∧ N ≤ 8 * (D * (hi-lo+1)) ∧
      ∀ i ∈ Icc lo hi,
        D*i+c ≤ T ∧ D*i+c ∈ Ioc N (2*N) ∧ T-(D*i+c) ∈ Ioc N (2*N) := by
  have hD : 0 < D := (Nat.zero_le c).trans_lt hc
  let L := max (N+1) (T-2*N)
  let U := min (2*N) (T-(N+1))
  let lo := L/D+1
  let hi := U/D-1
  have hLU : L ≤ U ∧ N ≤ 2*(U-L)+4 := by dsimp [L,U]; omega
  have hDU : D ≤ U := by dsimp [U]; omega
  have hUQuot : 1 ≤ U/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa using hDU)
  have hlo_eq : D*lo = D*(L/D)+D := by simp [lo,Nat.mul_add]
  have hhi_eq : D*hi+D = D*(U/D) := by
    rw [←Nat.mul_succ]
    congr 1
    dsimp only [hi]
    omega
  have hLrem := Nat.mod_lt L hD
  have hUrem := Nat.mod_lt U hD
  have hLdiv := Nat.div_add_mod L D
  have hUdiv := Nat.div_add_mod U D
  have hBoundsLo : L < D*lo ∧ D*lo ≤ L+D := by omega
  have hBoundsHi : D*hi+D ≤ U ∧ U < D*hi+2*D := by omega
  have hle : lo ≤ hi := Nat.le_of_mul_le_mul_left (show D*lo ≤ D*hi by omega) hD
  have hSeries : D*(hi-lo+1)+D*lo = D*hi+D := by
    rw [←Nat.mul_add, ←Nat.mul_succ]
    congr 1
    omega
  have hLen : N ≤ 8 * (D * (hi-lo+1)) := by omega
  refine ⟨lo,hi,hle,hLen,?_⟩
  intro i hiI
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hiI
  have hli := Nat.mul_le_mul_left D hlo
  have hih := Nat.mul_le_mul_left D hhi
  have hAddrLo : L ≤ D*i+c := by omega
  have hAddrHi : D*i+c ≤ U := by omega
  dsimp only [L,U] at hAddrLo hAddrHi
  simp only [mem_Ioc]
  omega

private theorem add_div_shift {p T q j k : ℕ} (hq : q ≤ T)
    (hd : p ∣ q+j) (hT : ¬p ∣ T+(j+k)) : ¬ p ∣ T-q+k := by
  intro h
  have hsum := Nat.dvd_add hd h
  have he : q+j+(T-q+k) = T+(j+k) := by omega
  exact hT (he ▸ hsum)

private theorem distinct_right_shift {p q i j : ℕ} (hij : i < j) (hp : j-i < p)
    (hd : p ∣ q+j) : ¬ p ∣ q+i := by
  intro hd'
  have h := Nat.dvd_sub hd hd'
  have he : q+j-(q+i) = j-i := by omega
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by omega : 0 < j-i) (he ▸ h))

/-- The mod-1050 compatibility and avoidance of four simple target
divisors are enough for every auxiliary marking progression. -/
theorem allowed_marking_progression {T b r s Y : ℕ}
    (hComp : compatibleRow T b) (hr : r.Prime) (hs : s.Prime) (hne : r ≠ s)
    (hr₈ : 8 < r) (hs₈ : 8 < s) (hrY : Y < r) (hsY : Y < s)
    (hR₁ : ¬ r ∣ T+6) (hR₂ : ¬ r ∣ T+8)
    (hS₁ : ¬ s ∣ T+8) (hS₂ : ¬ s ∣ T+10) :
    ∃ c < 1050*(r*s), ∀ q ≤ T, q % (1050*(r*s)) = c →
      (T-q) % 1050 = leftSlot T b ∧ q % 1050 = b ∧ markMask r s q = 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ 1050*(r*s) →
        ¬p ∣ q ∧ ¬p ∣ q+2 ∧ ¬p ∣ T-q ∧ ¬p ∣ T-q+2 ∧
          (7 < p → p ≤ Y → ¬p ∣ q+6 ∧ ¬p ∣ q+8) := by
  have hrC : Nat.Coprime 1050 r :=
    ((hr.coprime_iff_not_dvd).mpr (fun h =>
      (not_le_of_gt (by omega : 7 < r))
        ((QuantRowsToJoint39FourMoment.prime_dvd_1050_iff hr).mp h))).symm
  have hsC : Nat.Coprime 1050 s :=
    ((hs.coprime_iff_not_dvd).mpr (fun h =>
      (not_le_of_gt (by omega : 7 < s))
        ((QuantRowsToJoint39FourMoment.prime_dvd_1050_iff hs).mp h))).symm
  have hCo : Nat.Coprime 1050 (r*s) := hrC.mul_right hsC
  obtain ⟨j,hj,hMark⟩ := crt_mark hr₈ hs₈ ((Nat.coprime_primes hr hs).mpr hne)
  let z := Nat.chineseRemainder hCo b j
  have hz : z.val < 1050*(r*s) := Nat.chineseRemainder_lt_mul hCo b j (by decide) (mul_ne_zero hr.ne_zero hs.ne_zero)
  refine ⟨z.val,hz,?_⟩
  intro q hq hqMod
  have he : q ≡ z.val [MOD 1050*(r*s)] := hqMod.trans (Nat.mod_eq_of_lt hz).symm
  obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hCo).mpr he
  have hb : q % 1050 = b :=
    (show q % 1050 = b % 1050 from h₁.trans z.property.1).trans (Nat.mod_eq_of_lt hComp.1)
  have hM : q % (r*s) = j :=
    (show q % (r*s) = j % (r*s) from h₂.trans z.property.2).trans (Nat.mod_eq_of_lt hj)
  obtain ⟨hrQ,hsQ⟩ := (hMark q).mp hM
  obtain ⟨hp,_,hq₀,hq₂,hp₀,hp₂⟩ := row_data hComp hq hb
  refine ⟨hp,hb,by simp [markMask,hrQ,hsQ],?_⟩
  intro p hP hDp
  rcases hP.dvd_mul.mp hDp with hSmall | hMarked
  · have hp7 := (QuantRowsToJoint39FourMoment.prime_dvd_1050_iff hP).mp hSmall
    have hmem := Nat.mem_primesLE.mpr ⟨hp7,hP⟩
    exact ⟨hq₀ p hmem,hq₂ p hmem,hp₀ p hmem,hp₂ p hmem,fun h _ => (not_lt_of_ge hp7 h).elim⟩
  rcases hP.dvd_mul.mp hMarked with hd | hd
  · have hpr := (Nat.prime_dvd_prime_iff_eq hP hr).mp hd
    subst p
    have hz₀ := distinct_right_shift (q := q) (i := 0) (by decide : 0 < 6)
      (by omega : 6-0 < r) hrQ
    exact ⟨by simpa only [add_zero] using hz₀,
      distinct_right_shift (i := 2) (by decide) (by omega) hrQ,
      by simpa only [add_zero] using add_div_shift (k := 0) hq hrQ hR₁,
      add_div_shift (k := 2) hq hrQ hR₂, fun _ h => (not_le_of_gt hrY h).elim⟩
  · have hps := (Nat.prime_dvd_prime_iff_eq hP hs).mp hd
    subst p
    have hz₀ := distinct_right_shift (q := q) (i := 0) (by decide : 0 < 8)
      (by omega : 8-0 < s) hsQ
    exact ⟨by simpa only [add_zero] using hz₀,
      distinct_right_shift (i := 2) (by decide) (by omega) hsQ,
      by simpa only [add_zero] using add_div_shift (k := 0) hq hsQ hS₁,
      add_div_shift (k := 2) hq hsQ hS₂, fun _ h => (not_le_of_gt hsY h).elim⟩

#print axioms physical_indices
#print axioms allowed_marking_progression

end QuantRowsToJoint39MarkedModel