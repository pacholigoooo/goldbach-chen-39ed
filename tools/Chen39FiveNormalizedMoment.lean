import Chen39FiveNormalizedRoots
import ChenEightAffineMoment39

/-! The relative affine moment on the actual normalized physical box. -/
namespace Chen39FiveNormalizedMoment

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel
open Chen39FiveNormalized Chen39FiveNormalizedRoots ChenEightAffineMoment39
open scoped Classical BigOperators Topology

open private ChenSquareSample.RoughModel.primes_eq from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def forms (s : ℕ) : Fin 8 → ℕ → ℕ :=
  ![id, (fun v => v+2), restored, (fun v => s-v), (fun v => s-v+2),
    (fun v => restored (s-v)), (fun v => 5*(s-v)+4), (fun v => 5*(s-v)+6)]

private theorem physical_forms {N s v : ℕ} (hN : 3 ≤ N)
    (hv : v ∈ Ioc N (2*N)) (hu : s-v ∈ Ioc N (2*N)) (i : Fin 8) :
    0 < forms s i v ∧ forms s i v ≤ 4*(3*N) := by
  obtain ⟨hv₀,hv₁⟩ := mem_Ioc.mp hv
  obtain ⟨hu₀,hu₁⟩ := mem_Ioc.mp hu
  fin_cases i <;> simp [forms,restored] <;> omega

private theorem residue_forms (s : ℕ) (A : Finset ℕ)
    (hA : ∀ v ∈ A, 1 ≤ v ∧ 1 ≤ s-v) (i : Fin 8) : SingleResidue A (forms s i) := by
  fin_cases i
  · exact residue_positive_slope (a := 1) (b := 0) (c := 0) (Or.inl rfl) (by intro v _; simp [forms])
  · exact residue_positive_slope (a := 1) (b := 2) (c := 0) (Or.inl rfl) (by intro v _; simp [forms])
  · apply residue_positive_slope (a := 5) (b := 0) (c := 2) (Or.inr rfl)
    intro v hv
    have h := (hA v hv).1
    simp [forms,restored]
    omega
  · apply residue_negative_slope (a := 1) (b := s) (Or.inl rfl)
    intro v hv
    have h := (hA v hv).2
    simp [forms]
    omega
  · apply residue_negative_slope (a := 1) (b := s+2) (Or.inl rfl)
    intro v hv
    have h := (hA v hv).2
    simp [forms]
    omega
  · apply residue_negative_slope (a := 5) (b := 5*s-2) (Or.inr rfl)
    intro v hv
    have h := (hA v hv).2
    simp [forms,restored]
    omega
  · apply residue_negative_slope (a := 5) (b := 5*s+4) (Or.inr rfl)
    intro v hv
    have h := (hA v hv).2
    simp [forms]
    omega
  · apply residue_negative_slope (a := 5) (b := 5*s+6) (Or.inr rfl)
    intro v hv
    have h := (hA v hv).2
    simp [forms]
    omega

/-- The residue roots are exactly the divisibility tests for the eight natural
forms. Positivity prevents truncated subtraction from introducing extra roots. -/
theorem nat_roots_iff {s v p : ℕ} (hp : p.Prime) (h7 : 7 < p) (hv : 1 ≤ v) (hu : 1 ≤ s-v) :
    (v : ZMod p) ∉ roots s p ↔ ∀ i, ¬ p ∣ forms s i v := by
  have hvS : v ≤ s := by omega
  have hP : ((restored v : ℕ) : ZMod p) = 5*(v : ZMod p)-2 := by
    simp only [restored,Nat.cast_sub (show 2 ≤ 5*v by omega),Nat.cast_mul,Nat.cast_ofNat]
  have hQ : ((restored (s-v) : ℕ) : ZMod p) = 5*((s : ZMod p)-v)-2 := by
    simp only [restored,Nat.cast_sub (show 2 ≤ 5*(s-v) by omega),Nat.cast_sub hvS,Nat.cast_mul,Nat.cast_ofNat]
  have h := avoid_roots_iff (s := s) hp h7 (v : ZMod p)
  have he : (v : ZMod p) ∉ roots s p ↔
    ¬p ∣ v ∧ ¬p ∣ v+2 ∧ ¬p ∣ restored v ∧ ¬p ∣ s-v ∧ ¬p ∣ s-v+2 ∧
      ¬p ∣ restored (s-v) ∧ ¬p ∣ 5*(s-v)+4 ∧ ¬p ∣ 5*(s-v)+6 := by
    simpa only [← ZMod.natCast_eq_zero_iff,hP,hQ,Nat.cast_sub hvS,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat] using h
  rw [he]
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ i
    fin_cases i <;> simpa [forms]
  · intro H
    exact ⟨H 0,H 1,H 2,H 3,H 4,H 5,H 6,H 7⟩

private theorem clean_forms {s v y : ℕ} (hs : s % 6 = 4) (hv : 1 ≤ v) (hu : 1 ≤ s-v)
    (hWheel : wheelOk s v) (hSift : ∀ p ∈ y.primesLE, (v : ZMod p) ∉ roots s p)
    (p : ℕ) (hp : p ∈ (max y 7).primesLE) (i : Fin 8) : ¬ p ∣ forms s i v := by
  obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
  by_cases h7 : 7 < p
  · have hpy : p ≤ y := by omega
    exact (nat_roots_iff hprime h7 hv hu).mp (hSift p (Nat.mem_primesLE.mpr ⟨hpy,hprime⟩)) i
  · obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := wheel_units hs (show v ≤ s by omega) hWheel hprime (by omega)
    fin_cases i <;> simpa [forms]

/-- At the normalized scale the old and auxiliary debits can use any
subset of the physical slice, with the same target-dependent Euler product. -/
theorem physical_eight_divisor_moment (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℕ) (A : Finset ℕ) (y z : ℕ), s % 6 = 4 →
        y ≤ z → z ≤ FareyBrun.cut (3*N) 131072 →
        (∀ v ∈ A, v ∈ Ioc N (2*N) ∧ s-v ∈ Ioc N (2*N) ∧ wheelOk s v ∧
          ∀ p ∈ y.primesLE, (v : ZMod p) ∉ roots s p) →
        (∑ v ∈ A, ∏ i, ((forms s i v).divisors.card : ℝ)^m) ≤
          C*((3*N : ℕ) : ℝ)*density (roots s) z*logRatio (3*N) y^D := by
  obtain ⟨C,D,hC,hMom⟩ := relative_eight_affine_moment m
  have hScale : Tendsto (fun N : ℕ => 3*N) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with N hN
    omega
  refine ⟨C,D,hC,?_⟩
  filter_upwards [hScale.eventually hMom,eventually_ge_atTop (3 : ℕ)] with N hMom' hN s A y z hs hyz hz hA
  have hPos (v : ℕ) (hv : v ∈ A) : 1 ≤ v ∧ 1 ≤ s-v := by
    obtain ⟨hv₀,_⟩ := mem_Ioc.mp (hA v hv).1
    obtain ⟨hu₀,_⟩ := mem_Ioc.mp (hA v hv).2.1
    omega
  have hSub : A ⊆ sifted (roots s) y 0 (3*N) := by
    intro v hv
    obtain ⟨_,hv₁⟩ := mem_Ioc.mp (hA v hv).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,?_⟩
    intro p hp
    exact (hA v hv).2.2.2 p (by rwa [← ChenSquareSample.RoughModel.primes_eq])
  exact hMom' (roots s) (forms s) A y z hyz hz (roots_local s) hSub (residue_forms s A hPos)
    (fun i v hv => ⟨(physical_forms hN (hA v hv).1 (hA v hv).2.1 i).1,
      (physical_forms hN (hA v hv).1 (hA v hv).2.1 i).2,
      fun p hp => clean_forms hs (hPos v hv).1 (hPos v hv).2 (hA v hv).2.2.1 (hA v hv).2.2.2 p hp i⟩)

#print axioms nat_roots_iff
#print axioms physical_eight_divisor_moment

end Chen39FiveNormalizedMoment
