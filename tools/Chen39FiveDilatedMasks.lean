import Chen39FiveDilatedMoment
import Chen39FiveNormalizedMask

/-! The exact masks on each actual integer endpoint. -/
namespace Chen39FiveDilatedMasks

open Finset ChenSquareSample ChenSquareSample.RoughModel ChenSquareSample.BrunCut
open Chen39FiveNormalized (restored)
open Chen39FiveDilatedGeometry Chen39FiveDilatedMoment
open scoped Classical BigOperators

def endpoint (S : ℕ) (right : Bool) (v : ℕ) : ℕ := if right then rightValue (S-v) else v

def predicates (right : Bool) : Chen39PeriodicBrunMask.LocalPredicate := fun p x =>
  if right then x=0 ∨ x+2=0 ∨ x+6=0 ∨ x+8=0 else Chen39FiveNormalizedMask.localHit false p x

def clean (right : Bool) (Y n : ℕ) : Prop :=
  ∀ p ∈ Y.primesLE, ¬ p∣n ∧ ¬ p∣n+2 ∧
    (if right then ¬ p∣n+6 ∧ ¬ p∣n+8 else ¬ p∣restored n)

noncomputable def exactMask (right : Bool) (Y n : ℕ) : ℝ :=
  Chen39PeriodicBrunMask.selector (predicates right) Y n

noncomputable def upperMask (right : Bool) (Y H b n : ℕ) : ℝ :=
  Chen39PeriodicBrunMask.upper (predicates right) Y H b n

theorem hit_iff {p n : ℕ} (right : Bool) (hn : 0<n) : predicates right p (n : ZMod p) ↔
    p ∣ n ∨ p ∣ n+2 ∨ (if right then p ∣ n+6 ∨ p ∣ n+8 else p ∣ restored n) := by
  cases right
  · simpa only [predicates,Bool.false_eq_true,ite_false,false_and,or_false] using
      (Chen39FiveNormalizedMask.hit_iff false (p := p) hn)
  · simp only [predicates,ite_true,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_ofNat]

theorem clean_iff {Y y n : ℕ} (right : Bool) (hn : 0<n) (hy : y ≤ Y) :
    Clean y (Chen39PeriodicBrunMask.argument (predicates right) Y n) ↔ clean right y n := by
  rw [Chen39PeriodicBrunMask.clean_iff hy,clean]
  apply forall_congr'
  intro p
  apply imp_congr_right
  intro _
  rw [hit_iff right hn]
  cases right <;> simp only [ite_true,ite_false,Bool.false_eq_true,not_or]

theorem exactMask_eq {Y n : ℕ} (right : Bool) (hn : 0<n) : exactMask right Y n = if clean right Y n then 1 else 0 := by
  rw [exactMask,Chen39PeriodicBrunMask.selector,clean_iff right hn le_rfl]

theorem bounds (right : Bool) (Y n : ℕ) : 0 ≤ exactMask right Y n ∧ exactMask right Y n ≤ 1 := by
  unfold exactMask Chen39PeriodicBrunMask.selector
  split_ifs <;> norm_num

theorem exact_le_upper {Y : ℕ} (hY : 2 ≤ Y) (right : Bool) (H b n : ℕ) : exactMask right Y n ≤ upperMask right Y H b n :=
  (Chen39PeriodicBrunMask.selector_bounds (P := predicates right) hY H b n).2

theorem clean_mono {r : Bool} {y z n : ℕ} (h : y ≤ z) (hC : clean r z n) : clean r y n := by
  intro p hp
  obtain ⟨hpL,hpP⟩ := Nat.mem_primesLE.mp hp
  exact hC p (Nat.mem_primesLE.mpr ⟨hpL.trans h,hpP⟩)

theorem clean_of_forms {S v Y : ℕ} (h : ∀ p ∈ Y.primesLE, ∀ i, ¬ p∣forms S i v) :
    clean false Y v ∧ clean true Y (rightValue (S-v)) := by
  constructor
  · intro p hp
    exact ⟨h p hp 0,h p hp 1,h p hp 2⟩
  · intro p hp
    exact ⟨h p hp 3,h p hp 4,h p hp 5,h p hp 6⟩

theorem roots_of_both {S v Y : ℕ} {right : Bool} (hv : 0<v) (hS : v ≤ S)
    (h₁ : clean right Y (endpoint S right v)) (h₂ : clean (!right) Y (endpoint S (!right) v)) :
    ∀ p ∈ Y.primesLE, (v : ZMod p) ∉ roots S p := by
  have hPair : clean false Y v ∧ clean true Y (rightValue (S-v)) := by
    cases right
    · exact ⟨h₁,h₂⟩
    · exact ⟨h₂,h₁⟩
  intro p hp
  by_cases h7 : 7<p
  · apply (nat_roots_iff (Nat.prime_of_mem_primesLE hp) h7 hv hS).mpr
    obtain ⟨h₀,h₁,h₂⟩ := hPair.1 p hp
    obtain ⟨h₃,h₄,h₅,h₆⟩ := hPair.2 p hp
    intro i
    fin_cases i <;> simpa [forms]
  · rw [roots,ite_eq_right h7]
    exact notMem_empty _

#print axioms clean_iff
#print axioms roots_of_both

end Chen39FiveDilatedMasks
