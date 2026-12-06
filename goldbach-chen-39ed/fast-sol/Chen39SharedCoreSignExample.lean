import Chen39SharedCoreSign
import Chen39SharedCoreAudit

namespace Chen39SharedCoreSign

open Finset ArithmeticFunction Chen39HardPairGeometry
open Chen39CofactorParity (paritySign)
open Chen39HardUnion (select)
open scoped Classical

open private sign_of_factor_count from Chen39CofactorParity

/-- The two exact left masks and the exact shared prime core can hold with
both optional forms genuine semiprimes and with zero signed score. -/
theorem signed_zero_with_both_masks :
    let X := 21147
    let n := 31966
    let u := 3701
    n ∈ ChenPowerRows.window X ∧ n % 5 = 1 ∧ u % 210 = 131 ∧
      core u ∧ armA X n u ∧ armB X n u ∧
      (farRight u).primeFactorsList.length = 2 ∧ (5 * u + 4).primeFactorsList.length = 2 ∧
      paritySign (farRight u) = 1 ∧ paritySign (5 * u + 4) = 1 ∧
      signedLower X n u = 0 ∧ ¬ physicalUnion X n u := by
  dsimp only
  have hCore : core 3701 := by norm_num [core,nearRight]
  have hA : armA 21147 31966 3701 := by
    have hP : Chen (31966 - farRight 3701) := by
      change Nat.Prime 13469 ∧ P2 (19 * 709)
      exact ⟨by norm_num,((show Nat.Prime 19 by norm_num).mul_isAlmostPrime_two
        (show Nat.Prime 709 by norm_num)).2.le⟩
    have hR : P2 (5 * 3701 - 6) := by
      change P2 (13 * 1423)
      exact ((show Nat.Prime 13 by norm_num).mul_isAlmostPrime_two
        (show Nat.Prime 1423 by norm_num)).2.le
    exact ⟨by norm_num [inRightWindow,farRight,mem_Ioc],by decide,hP,hR⟩
  have hB : armB 21147 31966 3701 := by
    have hP : Chen (31966 - nearRight 3701) := by
      change Nat.Prime 13463 ∧ P2 (5 * 2693)
      exact ⟨by norm_num,((show Nat.Prime 5 by norm_num).mul_isAlmostPrime_two
        (show Nat.Prime 2693 by norm_num)).2.le⟩
    have hR : P2 (5 * 3701 + 6) := by
      change P2 (107 * 173)
      exact ((show Nat.Prime 107 by norm_num).mul_isAlmostPrime_two
        (show Nat.Prime 173 by norm_num)).2.le
    exact ⟨by norm_num [inRightWindow,nearRight,mem_Ioc],by decide,hP,hR⟩
  have hFA : (farRight 3701).primeFactorsList.length = 2 := by
    change (53 * 349 : ℕ).primeFactorsList.length = 2
    exact ((show Nat.Prime 53 by norm_num).mul_isAlmostPrime_two
      (show Nat.Prime 349 by norm_num)).2
  have hFB : (5 * 3701 + 4 : ℕ).primeFactorsList.length = 2 := by
    change (83 * 223 : ℕ).primeFactorsList.length = 2
    exact ((show Nat.Prime 83 by norm_num).mul_isAlmostPrime_two
      (show Nat.Prime 223 by norm_num)).2
  have hSignA : paritySign (farRight 3701) = 1 := by
    rw [sign_of_factor_count (by decide : 0 < farRight 3701) hFA]
    norm_num
  have hSignB : paritySign (5 * 3701 + 4) = 1 := by
    rw [sign_of_factor_count (by decide : 0 < 5 * 3701 + 4) hFB]
    norm_num
  have hBadA : ¬ (farRight 3701).Prime := by
    intro h
    have h₁ := cardFactors_eq_one_iff_prime.mpr h
    change (farRight 3701).primeFactorsList.length = 1 at h₁
    omega
  have hBadB : ¬ Nat.Prime (5 * 3701 + 4) := by
    intro h
    have h₁ := cardFactors_eq_one_iff_prime.mpr h
    change (5 * 3701 + 4 : ℕ).primeFactorsList.length = 1 at h₁
    omega
  have hZero : signedLower 21147 31966 3701 = 0 := by
    rw [signedLower,scoreA,scoreB,prime_by_sign_eq (by decide : 1 < farRight 3701),
      prime_by_sign_eq (by decide : 1 < 5 * 3701 + 4)]
    simp [select,hBadA,hBadB]
  have hN : 31966 ∈ ChenPowerRows.window 21147 :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by decide⟩,by decide⟩
  refine ⟨hN,by decide,by decide,hCore,hA,hB,hFA,hFB,hSignA,hSignB,hZero,?_⟩
  simp only [physical_union_iff (by decide : 5 ≤ 3701),hBadA,hBadB,and_false,or_self]
  exact not_false

theorem witness_outside_audit_window : Witness 88396 17 ∧ ¬ inRightWindow 58004 17 := by
  have hP : Chen (88396 - 17) := by
    change Nat.Prime 88379 ∧ P2 (31 * 2851)
    exact ⟨by norm_num,((show Nat.Prime 31 by norm_num).mul_isAlmostPrime_two
      (show Nat.Prime 2851 by norm_num)).2.le⟩
  have hQ : Chen 17 := by
    have hp : Nat.Prime 19 := by decide
    have he : (19 : ℕ).primeFactorsList.length = 1 := cardFactors_eq_one_iff_prime.mpr hp
    exact ⟨by decide,he.le.trans (by decide)⟩
  have hQ₆ : Chen (17 + 6) := by
    change Nat.Prime 23 ∧ P2 (5 * 5)
    have h₅ : Nat.Prime 5 := by decide
    exact ⟨by decide,(h₅.mul_isAlmostPrime_two h₅).2.le⟩
  exact ⟨⟨by decide,hP,hQ,hQ₆⟩,by norm_num [inRightWindow,mem_Ioc]⟩

theorem audit_window_empty_with_original_witness :
    (∃ q, Witness 88396 q) ∧
      ∀ q, inRightWindow 58004 q → ¬ Witness 88396 q := by
  refine ⟨⟨17,witness_outside_audit_window.1⟩,?_⟩
  intro q hJ hW
  obtain ⟨hL,hU⟩ := mem_Ioc.mp hJ
  have hp : 88396 - q ∈ Ioc (3 * 58004 / 5) (2 * (3 * 58004 / 5)) := by
    rw [mem_Ioc]
    omega
  exact Chen39SharedCoreAudit.no_original_witness (88396 - q) q
    ⟨by norm_num [mem_Ioc],by decide,hJ,hp,Nat.sub_add_cancel hW.1,
      hW.2.1.1,hW.2.2.1.1,hW.2.2.2.1,hW.2.1.2,hW.2.2.1.2,hW.2.2.2.2⟩

#print axioms signed_zero_with_both_masks
#print axioms witness_outside_audit_window
#print axioms audit_window_empty_with_original_witness

end Chen39SharedCoreSign
