import Mathlib

/-!
# A model for congruence matches with no common summand

Both rows use the same periodic set. Every small permitted modulus has a
matching pair of witnesses for each large target, and no element of the
set has its translate by six in the set.
-/

namespace ChenMatchingPeriodicModel

open Filter Finset
open scoped Topology

private def cycle : Finset (Fin 32) := {1, 3, 5, 7, 10, 13, 15, 18, 20, 22, 24, 26, 28, 30}

private theorem cycle_max : ∀ a : Fin 32, a ∈ cycle → a.val ≤ 30 := by decide

private theorem cycle_successor_avoided :
    ∀ a b : Fin 32, a ∈ cycle → b ∈ cycle → a.val + 1 ≠ b.val := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
private theorem cycle_covers_sums (u : Fin 32) :
    ∃ a b : Fin 32, a ∈ cycle ∧ b ∈ cycle ∧ (a.val + b.val) % 32 = u.val := by
  fin_cases u <;> decide

def Periodic (p : ℕ) : Prop := ∃ a ∈ cycle, p % 192 = 6 * a.val + 5

def Matched (d n : ℕ) : Prop :=
  ∃ p q r s : ℕ, Periodic p ∧ Periodic q ∧ Periodic r ∧ Periodic s ∧
    p + q = n ∧ r + s = n + 6 ∧ p % d = r % d

def Shared (n : ℕ) : Prop :=
  ∃ p q : ℕ, Periodic p ∧ Periodic q ∧ Periodic (q + 6) ∧ p + q = n

theorem no_gap_six {q : ℕ} (hq : Periodic q) : ¬ Periodic (q + 6) := by
  obtain ⟨a, ha, hqa⟩ := hq
  rintro ⟨b, hb, hqb⟩
  have hA := cycle_max a ha
  have hmod : (q + 6) % 192 = 6 * a.val + 5 + 6 := by
    rw [Nat.add_mod, hqa]
    apply Nat.mod_eq_of_lt
    omega
  exact cycle_successor_avoided a b ha hb (by omega)

theorem never_shared (n : ℕ) : ¬ Shared n := by
  rintro ⟨_, _, _, hq, hq₆, _⟩
  exact no_gap_six hq hq₆

theorem row_with_prescribed_first_residue {d n : ℕ} (a : ℕ) (hd : 0 < d)
    (hCoprime : (192 : ℕ).Coprime d) (hn : n % 6 = 4) (hSize : 192 * d ≤ n) :
    ∃ p q : ℕ, Periodic p ∧ Periodic q ∧ p + q = n ∧ p % d = a % d := by
  let u := (n - 10) / 6
  have hu : n = 6 * u + 10 := by dsimp [u]; omega
  obtain ⟨x, y, hx, hy, hxy⟩ := cycle_covers_sums ⟨u % 32, Nat.mod_lt _ (by decide)⟩
  let c := 6 * x.val + 5
  let e := 6 * y.val + 5
  have hc : c < 192 := by dsimp [c]; have := x.isLt; omega
  have he : e < 192 := by dsimp [e]; have := y.isLt; omega
  have hmod : (x.val + y.val) ≡ u [MOD 32] := hxy
  have hce : c + e ≡ n [MOD 192] := by
    have hs : c + e = 6 * (x.val + y.val) + 10 := by dsimp [c, e]; omega
    rw [hs, hu]
    exact (hmod.mul_left' 6).add_right 10
  let p := Nat.chineseRemainder hCoprime c a
  have hpB : (p : ℕ) < 192 * d := Nat.chineseRemainder_lt_mul hCoprime c a (by decide) hd.ne'
  let q := n - (p : ℕ)
  have hSum : (p : ℕ) + q = n := Nat.add_sub_of_le (hpB.le.trans hSize)
  have hRight : q ≡ e [MOD 192] :=
    p.property.1.add_left_cancel (hSum ▸ hce.symm)
  have hpMod : p.val % 192 = c % 192 := p.property.1
  have hqMod : q % 192 = e % 192 := hRight
  have hPM := hpMod.trans (Nat.mod_eq_of_lt hc)
  have hQM := hqMod.trans (Nat.mod_eq_of_lt he)
  exact ⟨p, q, ⟨x, hx, hPM⟩, ⟨y, hy, hQM⟩, hSum, p.property.2⟩

/-- Both prescribed residues can be obtained whenever their sum is compatible. -/
theorem row_with_prescribed_residues {d n a b : ℕ} (hd : 0 < d) (hCoprime : (192 : ℕ).Coprime d)
    (hn : n % 6 = 4) (hSize : 192 * d ≤ n) (hResidues : n ≡ a + b [MOD d]) :
    ∃ p q : ℕ, Periodic p ∧ Periodic q ∧ p + q = n ∧ p % d = a % d ∧ q % d = b % d := by
  obtain ⟨p, q, hp, hq, hSum, hPmod⟩ := row_with_prescribed_first_residue a hd hCoprime hn hSize
  have hP : p ≡ a [MOD d] := hPmod
  have hQ : q ≡ b [MOD d] := hP.add_left_cancel (hSum ▸ hResidues)
  exact ⟨p, q, hp, hq, hSum, hPmod, hQ⟩

theorem matched_every_permitted_modulus {d n : ℕ} (hd : 0 < d) (hd30 : d.Coprime 30)
    (hn : n % 6 = 4) (hSize : 192 * d ≤ n) : Matched d n := by
  have h₂ : d.Coprime 2 := hd30.coprime_dvd_right (by decide)
  have h₃ : d.Coprime 3 := hd30.coprime_dvd_right (by decide)
  have h₁₉₂ : (192 : ℕ).Coprime d := ((Nat.Coprime.pow_right 6 h₂).mul_right h₃).symm
  obtain ⟨p, q, hp, hq, hsum, hPmod⟩ := row_with_prescribed_first_residue 1 hd h₁₉₂ hn hSize
  obtain ⟨r, s, hr, hs, hsum', hRmod⟩ := row_with_prescribed_first_residue 1 hd h₁₉₂
    (n := n + 6) (by omega) (by omega)
  exact ⟨p, q, r, s, hp, hq, hr, hs, hsum, hsum', hPmod.trans hRmod.symm⟩

theorem all_small_moduli_and_no_shared : ∀ᶠ X : ℕ in atTop,
    ∀ n ∈ Icc (X + X / 2 + 1) (2 * X), n % 6 = 4 →
      (∀ d : ℕ, d.Coprime 30 → 7 ≤ d → (d : ℝ) ≤ Real.log (X : ℝ) → Matched d n) ∧
      ¬ Shared n := by
  have hLog := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 192 by norm_num)
  have hCast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hCast.eventually hLog] with X hSmall
  change ‖Real.log (X : ℝ)‖ ≤ 1 / 192 * ‖(X : ℝ)‖ at hSmall
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs] at hSmall
  have hLogLe : 192 * Real.log (X : ℝ) ≤ (X : ℝ) := by
    linarith only [hSmall, le_abs_self (Real.log (X : ℝ))]
  intro n hn hn₆
  refine ⟨?_, never_shared n⟩
  intro d hd30 hd₇ hdLog
  have hDReal : 192 * (d : ℝ) ≤ (X : ℝ) := by linarith only [hdLog, hLogLe]
  have hD : 192 * d ≤ X := by exact_mod_cast hDReal
  exact matched_every_permitted_modulus (by omega) hd30 hn₆ (hD.trans (by
    have := (mem_Icc.mp hn).1
    omega))

#print axioms all_small_moduli_and_no_shared

end ChenMatchingPeriodicModel
