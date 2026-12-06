import Chen39CompanionCrossDeficit
import ChenSixUpper39

/-! The four real low-root tests for two different right witnesses to the
same target. The mixed moment uses these, without changing either witness.
-/

set_option autoImplicit false

namespace Chen39CompanionCrossSieve

open Finset ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open Chen39CompanionCrossDeficit
open scoped Classical

noncomputable section

def leftPairRoots (q r p : ℕ) : Finset (ZMod p) :=
  if 7<p then {(q:ZMod p),(q:ZMod p)-2,(r:ZMod p),(r:ZMod p)-2} else ∅

theorem left_pair_roots_card (q r p : ℕ) : (leftPairRoots q r p).card≤4 := by
  by_cases h : 7<p
  · rw [leftPairRoots,ite_eq_left h]
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (le_of_eq (card_singleton _)))
  · rw [leftPairRoots,ite_eq_right h,card_empty]
    decide

theorem left_pair_roots_local (q r p : ℕ) :
    (leftPairRoots q r p).card≤6 ∧ localMass (leftPairRoots q r) p≤4/5 := by
  refine ⟨(left_pair_roots_card q r p).trans (by decide),?_⟩
  by_cases h : 7<p
  · have h₈ : (8:ℝ)≤p := by exact_mod_cast (show 8≤p by omega)
    have hC : ((leftPairRoots q r p).card:ℝ)≤4 := by exact_mod_cast left_pair_roots_card q r p
    apply (div_le_iff₀ (show 0<(p:ℝ) by linarith only [h₈])).mpr
    linarith only [hC,h₈]
  · norm_num [localMass,leftPairRoots,h]

def LeftCleanAt (z n q : ℕ) : Prop :=
  q≤n ∧ Clean z (n-q) ∧ Clean z (n-q+2)

private theorem no_low_root_single {z n q p : ℕ} (h : LeftCleanAt z n q) (hp : p ∈ z.primesLE) :
    (n:ZMod p)≠q ∧ (n:ZMod p)≠(q:ZMod p)-2 := by
  obtain ⟨hN,h₀,h₂⟩ := h
  constructor
  · intro hq
    apply h₀ p hp
    apply (ZMod.natCast_eq_zero_iff (n-q) p).mp
    rw [Nat.cast_sub hN,hq,sub_self]
  · intro hq
    apply h₂ p hp
    apply (ZMod.natCast_eq_zero_iff (n-q+2) p).mp
    rw [Nat.cast_add,Nat.cast_sub hN,hq]
    push_cast
    ring

theorem overlap_subset_left_pair_sifted {T : Finset ℕ} {S₁ S₂ : ℕ→Finset ℕ}
    {p : ℕ×ℕ} {z L U : ℕ} (hT : T⊆Icc L U)
    (h1 : ∀ n∈T,∀ q∈S₁ n,LeftCleanAt z n q)
    (h2 : ∀ n∈T,∀ q∈S₂ n,LeftCleanAt z n q) :
    overlap T S₁ S₂ p ⊆ sifted (leftPairRoots p.1 p.2) z L U := by
  intro n hn
  obtain ⟨hN,hq,hr⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hT hN,?_⟩
  intro s hs hR
  have hs' : s∈z.primesLE := by
    obtain ⟨hI,hP⟩ := mem_filter.mp hs
    exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hI).2,hP⟩
  have hAvoidQ := no_low_root_single (h1 n hN p.1 hq) hs'
  have hAvoidR := no_low_root_single (h2 n hN p.2 hr) hs'
  by_cases h₇ : 7<s
  · rw [leftPairRoots,ite_eq_left h₇] at hR
    simp only [mem_insert,mem_singleton] at hR
    rcases hR with he|he|he|he
    · exact hAvoidQ.1 he
    · exact hAvoidQ.2 he
    · exact hAvoidR.1 he
    · exact hAvoidR.2 he
  · simp [leftPairRoots,h₇] at hR

/-- Unconditional overlap count, with the exact local densities of the two
left pairs and the physical target interval. -/
theorem left_pair_overlap_upper {T : Finset ℕ} {S₁ S₂ : ℕ→Finset ℕ}
    {p : ℕ×ℕ} {z L U : ℕ} (hz : 2≤z) (hLU : L≤U) (hT : T⊆Icc L U)
    (h1 : ∀ n∈T,∀ q∈S₁ n,LeftCleanAt z n q)
    (h2 : ∀ n∈T,∀ q∈S₂ n,LeftCleanAt z n q) :
    ((overlap T S₁ S₂ p).card:ℝ) ≤
      4*((U-L+1:ℕ):ℝ)*density (leftPairRoots p.1 p.2) z + (z:ℝ)^4128 := by
  refine (Nat.cast_le.mpr (card_le_card (overlap_subset_left_pair_sifted hT h1 h2))).trans ?_
  have h := ChenSixUpper39.interval_upper_six (leftPairRoots p.1 p.2) hz hLU
    (fun s _ => left_pair_roots_local _ _ s)
  simpa only [Nat.cast_pow,←pow_mul] using h

/-- The same overlap with a fixed target-wheel class, retaining only
Euler factors from primes coprime to that wheel. -/
theorem left_pair_wheel_overlap_upper {T : Finset ℕ} {S₁ S₂ : ℕ→Finset ℕ}
    {p : ℕ×ℕ} {z U d b : ℕ} (hT : T⊆Icc 0 U)
    (hWheel : ∀ n∈T,n ≡ b [MOD d])
    (h1 : ∀ n∈T,∀ q∈S₁ n,LeftCleanAt z n q)
    (h2 : ∀ n∈T,∀ q∈S₂ n,LeftCleanAt z n q) :
    ((overlap T S₁ S₂ p).card:ℝ) ≤
      4*(((U/d:ℕ):ℝ)+1)*
        (∏ ℓ ∈ z.primesLE.filter (fun ℓ => ¬ ℓ∣d), (1-localMass (leftPairRoots p.1 p.2) ℓ))
          +(z:ℝ)^4128 := by
  have hSub : overlap T S₁ S₂ p ⊆
      (sifted (leftPairRoots p.1 p.2) z 0 U).filter (fun n => n ≡ b [MOD d]) := by
    intro n hn
    exact mem_filter.mpr ⟨overlap_subset_left_pair_sifted hT h1 h2 hn,hWheel n (mem_filter.mp hn).1⟩
  refine (Nat.cast_le.mpr (card_le_card hSub)).trans ?_
  have h := ChenSixUpper39.sifted_progression_six (leftPairRoots p.1 p.2)
    z U b d (fun s _ => left_pair_roots_local _ _ s)
  simpa only [Nat.cast_pow,←pow_mul] using h

/-- Actual double deficit dominated termwise by the preceding four-root
counts. This applies to any set of selected pairs of right endpoints. -/
theorem cross_le_left_pair_sieve {T R₁ R₂ : Finset ℕ} {S₁ S₂ : ℕ→Finset ℕ} {z L U w₁ w₂ : ℕ}
    (hz : 2≤z) (hLU : L≤U) (hw1 : 5≤w₁) (hw2 : 5≤w₂)
    (hT : T⊆Icc L U) (h1 : ∀ n∈T,S₁ n⊆R₁) (h2 : ∀ n∈T,S₂ n⊆R₂)
    (hc1 : ∀ n∈T,∀ q∈S₁ n,LeftCleanAt z n q) (hc2 : ∀ n∈T,∀ q∈S₂ n,LeftCleanAt z n q)
    (hr1 : ∀ q∈R₁,HardData w₁ q) (hr2 : ∀ q∈R₂,HardData w₂ q) (keep : ℕ×ℕ→Prop) :
    (∑ n∈T,crossAt w₁ w₂ S₁ S₂ keep n) ≤
      ∑ p∈(R₁ ×ˢ R₂).filter keep,
        (4*((U-L+1:ℕ):ℝ)*density (leftPairRoots p.1 p.2) z+(z:ℝ)^4128)*
          (pointDeficit w₁ p.1*pointDeficit w₂ p.2) := by
  rw [cross_deficit_exact h1 h2 w₁ w₂ keep]
  apply sum_le_sum
  intro p hp
  obtain ⟨hq,hr⟩ := mem_product.mp (mem_filter.mp hp).1
  exact mul_le_mul_of_nonneg_right (left_pair_overlap_upper hz hLU hT hc1 hc2)
    (mul_nonneg (hard_point_deficit_bounds hw1 (hr1 p.1 hq)).1
                (hard_point_deficit_bounds hw2 (hr2 p.2 hr)).1)

end

end Chen39CompanionCrossSieve

#print axioms Chen39CompanionCrossSieve.left_pair_overlap_upper
#print axioms Chen39CompanionCrossSieve.left_pair_wheel_overlap_upper
#print axioms Chen39CompanionCrossSieve.cross_le_left_pair_sieve

