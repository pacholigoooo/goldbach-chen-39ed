import Chen39FiveDilatedGeometry
import ChenEightAffineMoment39

/-! Seven actual forms and their common relative divisor bound. -/
namespace Chen39FiveDilatedMoment

open Finset Filter ChenSquareSample ChenSquareSample.RoughModel
open Chen39FiveDilatedGeometry ChenEightAffineMoment39
open Chen39FiveNormalized (restored)
open scoped Classical BigOperators Topology

open private ChenSquareSample.RoughModel.primes_eq from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def forms (S : ℕ) : Fin 8 → ℕ → ℕ :=
  ![id, (fun v => v+2), restored, (fun v => rightValue (S-v)), (fun v => rightValue (S-v)+2),
    (fun v => rightValue (S-v)+6), (fun v => rightValue (S-v)+8), id]

private def rootList (S ℓ : ℕ) : List (ZMod ℓ) :=
  let z : ZMod ℓ := (5 : ZMod ℓ)⁻¹
  [0,-2,2*z,(S : ZMod ℓ)+z,(S : ZMod ℓ)+3*z,(S : ZMod ℓ)+7*z,(S : ZMod ℓ)+9*z]

noncomputable def roots (S ℓ : ℕ) : Finset (ZMod ℓ) := if 7 < ℓ then (rootList S ℓ).toFinset else ∅

private theorem prime_ge_eleven {ℓ : ℕ} (hp : ℓ.Prime) (h7 : 7 < ℓ) : 11 ≤ ℓ := by
  by_contra! h
  interval_cases ℓ
  · exact (by decide : ¬ Nat.Prime 8) hp
  · exact (by decide : ¬ Nat.Prime 9) hp
  · exact (by decide : ¬ Nat.Prime 10) hp

theorem roots_local (S ℓ : ℕ) (hp : ℓ.Prime) : (roots S ℓ).card ≤ 7 ∧ localMass (roots S) ℓ ≤ 4/5 := by
  by_cases h7 : 7 < ℓ
  · have hc : (roots S ℓ).card ≤ 7 := by
      simpa only [roots,ite_eq_left h7,rootList,List.length_cons,List.length_nil] using
        List.toFinset_card_le (rootList S ℓ)
    have hℓ : (11 : ℝ) ≤ ℓ := by exact_mod_cast prime_ge_eleven hp h7
    have hc' : ((roots S ℓ).card : ℝ) ≤ 7 := by exact_mod_cast hc
    refine ⟨hc,?_⟩
    rw [localMass,div_le_iff₀ (Nat.cast_pos.mpr hp.pos)]
    linarith only [hc',hℓ]
  · norm_num [roots,localMass,h7]

theorem roots_local_eight (S ℓ : ℕ) (hp : ℓ.Prime) : (roots S ℓ).card ≤ 8 ∧ localMass (roots S) ℓ ≤ 4/5 :=
  ⟨(roots_local S ℓ hp).1.trans (by decide),(roots_local S ℓ hp).2⟩

set_option maxHeartbeats 3000000 in
private theorem zmod_roots_iff {S ℓ : ℕ} (hp : ℓ.Prime) (h7 : 7 < ℓ) (x : ZMod ℓ) :
    let q := 5*((S : ZMod ℓ)-x)+1
    x ∉ roots S ℓ ↔ x ≠ 0 ∧ x+2 ≠ 0 ∧ 5*x-2 ≠ 0 ∧ q ≠ 0 ∧ q+2 ≠ 0 ∧ q+6 ≠ 0 ∧ q+8 ≠ 0 := by
  intro q
  let _ : Fact ℓ.Prime := ⟨hp⟩
  have hFive : (5 : ZMod ℓ) ≠ 0 := by
    intro h
    have hd : ℓ ∣ 5 := (ZMod.natCast_eq_zero_iff 5 ℓ).mp h
    exact (not_le_of_gt (by omega : 5 < ℓ)) (Nat.le_of_dvd (by decide) hd)
  have e₂ : x = -2 ↔ x+2 = 0 := by constructor <;> intro h <;> linear_combination h
  have e₃ : x = (2 : ZMod ℓ)*(5 : ZMod ℓ)⁻¹ ↔ 5*x-2 = 0 := by
    rw [← div_eq_mul_inv,eq_div_iff hFive,sub_eq_zero,mul_comm x 5]
  have e (a : ZMod ℓ) : x = (S : ZMod ℓ)+a*(5 : ZMod ℓ)⁻¹ ↔ 5*((S : ZMod ℓ)-x)+a = 0 := by
    rw [← div_eq_mul_inv]
    have he : x = (S : ZMod ℓ)+a/(5 : ZMod ℓ) ↔ (S : ZMod ℓ)-x = -a/(5 : ZMod ℓ) := by
      rw [neg_div]
      constructor <;> intro h <;> linear_combination -h
    rw [he,eq_div_iff hFive,mul_comm ((S : ZMod ℓ)-x) 5]
    constructor <;> intro h <;> linear_combination h
  have e₄ : x = (S : ZMod ℓ)+(5 : ZMod ℓ)⁻¹ ↔ q=0 := by simpa only [one_mul,q] using e 1
  have e₅ : x = (S : ZMod ℓ)+3*(5 : ZMod ℓ)⁻¹ ↔ q+2=0 := by
    simpa only [q,add_assoc,show (1 : ZMod ℓ)+2=3 by norm_num] using e 3
  have e₆ : x = (S : ZMod ℓ)+7*(5 : ZMod ℓ)⁻¹ ↔ q+6=0 := by
    simpa only [q,add_assoc,show (1 : ZMod ℓ)+6=7 by norm_num] using e 7
  have e₇ : x = (S : ZMod ℓ)+9*(5 : ZMod ℓ)⁻¹ ↔ q+8=0 := by
    simpa only [q,add_assoc,show (1 : ZMod ℓ)+8=9 by norm_num] using e 9
  simp only [roots,ite_eq_left h7,rootList,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false,
    e₂,e₃,e₄,e₅,e₆,e₇]
  tauto

theorem nat_roots_iff {S v ℓ : ℕ} (hp : ℓ.Prime) (h7 : 7 < ℓ) (hv : 0 < v) (hS : v ≤ S) :
    (v : ZMod ℓ) ∉ roots S ℓ ↔ ∀ i, ¬ ℓ ∣ forms S i v := by
  have h := zmod_roots_iff (S := S) hp h7 (v : ZMod ℓ)
  have hP : ((restored v : ℕ) : ZMod ℓ) = 5*(v : ZMod ℓ)-2 := by
    simp only [restored,Nat.cast_sub (show 2 ≤ 5*v by omega),Nat.cast_mul,Nat.cast_ofNat]
  let q := rightValue (S-v)
  have he : (v : ZMod ℓ) ∉ roots S ℓ ↔
      ¬ℓ ∣ v ∧ ¬ℓ ∣ v+2 ∧ ¬ℓ ∣ restored v ∧ ¬ℓ ∣ q ∧ ¬ℓ ∣ q+2 ∧ ¬ℓ ∣ q+6 ∧ ¬ℓ ∣ q+8 := by
    simpa only [← ZMod.natCast_eq_zero_iff,hP,q,rightValue,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub hS,Nat.cast_one] using h
  rw [he]
  constructor
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ i
    fin_cases i <;> simpa [forms,q]
  · intro H
    exact ⟨H 0,H 1,H 2,H 3,H 4,H 5,H 6⟩

theorem clean_at_all_primes {S v y : ℕ} (hs : S%6=1) (hv : 0 < v) (hS : v ≤ S)
    (hw : wheelOk (5*S+1) v) (hSift : ∀ p ∈ y.primesLE, (v : ZMod p) ∉ roots S p)
    (p : ℕ) (hp : p ∈ (max y 7).primesLE) (i : Fin 8) : ¬ p ∣ forms S i v := by
  obtain ⟨hle,hP⟩ := Nat.mem_primesLE.mp hp
  by_cases h7 : 7 < p
  · have hpY : p ≤ y := by omega
    exact (nat_roots_iff hP h7 hv hS).mp (hSift p (Nat.mem_primesLE.mpr ⟨hpY,hP⟩)) i
  · obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := wheel_units (s := 5*S+1) (by omega) (by omega) hw hP (by omega)
    fin_cases i <;> simpa [forms,right_value_eq hS]

theorem physical_forms {N S v : ℕ} (hv : v ∈ Ioc N (2*N)) (hu : S-v ∈ Ioc N (2*N))
    (i : Fin 8) : 0 < forms S i v ∧ forms S i v ≤ 4*(3*(5*N+1)) := by
  obtain ⟨hv₀,hv₁⟩ := mem_Ioc.mp hv
  obtain ⟨hu₀,hu₁⟩ := mem_Ioc.mp hu
  fin_cases i <;> simp [forms,restored,rightValue] <;> omega

private theorem residue_forms (S : ℕ) (A : Finset ℕ) (hA : ∀ v ∈ A, 0 < v ∧ v ≤ S) (i : Fin 8) :
    SingleResidue A (forms S i) := by
  fin_cases i
  · exact residue_positive_slope (a := 1) (b := 0) (c := 0) (Or.inl rfl) (by intro v _; simp [forms])
  · exact residue_positive_slope (a := 1) (b := 2) (c := 0) (Or.inl rfl) (by intro v _; simp [forms])
  · apply residue_positive_slope (a := 5) (b := 0) (c := 2) (Or.inr rfl)
    intro v hv
    have hh := (hA v hv).1
    simp [forms,restored]
    omega
  · apply residue_negative_slope (a := 5) (b := 5*S+1) (Or.inr rfl)
    intro v hv
    have hh := (hA v hv).2
    simp [forms,rightValue]
    omega
  · apply residue_negative_slope (a := 5) (b := 5*S+3) (Or.inr rfl)
    intro v hv
    have hh := (hA v hv).2
    simp [forms,rightValue]
    omega
  · apply residue_negative_slope (a := 5) (b := 5*S+7) (Or.inr rfl)
    intro v hv
    have hh := (hA v hv).2
    simp [forms,rightValue]
    omega
  · apply residue_negative_slope (a := 5) (b := 5*S+9) (Or.inr rfl)
    intro v hv
    have hh := (hA v hv).2
    simp [forms,rightValue]
    omega
  · exact residue_positive_slope (a := 1) (b := 0) (c := 0) (Or.inl rfl) (by intro v _; simp [forms])

theorem physical_divisor_moment (m : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (S : ℕ) (A : Finset ℕ) (y z : ℕ),
        let B := 3*(5*N+1)
        S%6=1 → y ≤ z → z ≤ FareyBrun.cut B 131072 →
        (∀ v ∈ A, v ∈ Ioc N (2*N) ∧ S-v ∈ Ioc N (2*N) ∧ wheelOk (5*S+1) v ∧
          ∀ p ∈ y.primesLE, (v : ZMod p) ∉ roots S p) →
        (∑ v ∈ A, ∏ i, ((forms S i v).divisors.card : ℝ)^m) ≤ 
          C*(B : ℝ)*density (roots S) z*logRatio B y^D := by
  obtain ⟨C,D,hC,hMom⟩ := relative_eight_affine_moment m
  have hScale : Tendsto (fun N : ℕ => 3*(5*N+1)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with N hN
    omega
  refine ⟨C,D,hC,?_⟩
  filter_upwards [hScale.eventually hMom] with N hMom' S A y z B hs hyz hz hA
  have hPos (v : ℕ) (hv : v ∈ A) : 0 < v ∧ v ≤ S := by
    have hv' := (mem_Ioc.mp (hA v hv).1).1
    have hu' := (mem_Ioc.mp (hA v hv).2.1).1
    omega
  have hSub : A ⊆ sifted (roots S) y 0 B := by
    intro v hv
    obtain ⟨_,hv₁⟩ := mem_Ioc.mp (hA v hv).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,by dsimp only [B]; omega⟩,?_⟩
    intro p hp
    exact (hA v hv).2.2.2 p (by rwa [← ChenSquareSample.RoughModel.primes_eq])
  exact hMom' (roots S) (forms S) A y z hyz hz (roots_local_eight S) hSub (residue_forms S A hPos)
    (fun i v hv => ⟨(physical_forms (hA v hv).1 (hA v hv).2.1 i).1,
      (physical_forms (hA v hv).1 (hA v hv).2.1 i).2,
      fun p hp => clean_at_all_primes hs (hPos v hv).1 (hPos v hv).2
        (hA v hv).2.2.1 (hA v hv).2.2.2 p hp i⟩)

#print axioms nat_roots_iff
#print axioms clean_at_all_primes
#print axioms physical_divisor_moment

end Chen39FiveDilatedMoment
