import QuantRowsToJoint39WideCount

/-! Four right residue classes suffice to meet every original target class. -/

namespace Chen39FourRowCover

open Finset ChenSquareSample.BrunCut QuantRowsToJoint39WideWheel

def Covers (S : Finset ℕ) : Prop := ∀ n : ℕ, n%6=4 → ∃ r ∈ S, compatibleRow n r

def fourRows : Finset ℕ := {11,311,137,437}

private abbrev smallClean (t : ℕ) := ¬2∣t ∧ ¬3∣t ∧ ¬5∣t ∧ ¬7∣t

private abbrev test (n r : ℕ) := r<1050 ∧
  ((r%30=11 ∨ (r%30=17 ∧ (r+8)%25 ≠ 0)) ∧ ¬7∣r ∧ ¬7∣r+2 ∧ ¬7∣r+6 ∧ ¬7∣r+8) ∧
  smallClean (leftSlot n r) ∧ smallClean (leftSlot n r+2)

private instance (t : ℕ) : Decidable (smallClean t) := by
  unfold smallClean
  infer_instance

private instance (n r : ℕ) : Decidable (test n r) := by
  unfold test
  infer_instance

private theorem clean_iff (t : ℕ) : Clean 7 t ↔ smallClean t := by
  have he : (7:ℕ).primesLE = {2,3,5,7} := by decide
  simp [Clean,he,smallClean]

private theorem test_iff (n r : ℕ) : compatibleRow n r ↔ test n r := by
  simp only [compatibleRow,wideWheel,clean_iff,test]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem covers_table : ∀ t : Fin 1050, t.val%6=4 →
    test t 11 ∨ test t 311 ∨ test t 137 ∨ test t 437 := by decide

private theorem periodic {n r : ℕ} (hr : r<1050) :
    compatibleRow (n%1050) r ↔ compatibleRow n r := by
  have he : leftSlot (n%1050) r = leftSlot n r := by unfold leftSlot; omega
  simp only [compatibleRow,he]

theorem four_cover : Covers fourRows := by
  intro n hn
  let t : Fin 1050 := ⟨n%1050,Nat.mod_lt _ (by decide)⟩
  have h6 : t.val%6=4 := by dsimp only [t]; omega
  have select {r : ℕ} (h : test t r) : compatibleRow n r :=
    (periodic h.1).mp ((test_iff t r).mpr h)
  rcases covers_table t h6 with h|h|h|h
  · exact ⟨11,by decide,select h⟩
  · exact ⟨311,by decide,select h⟩
  · exact ⟨137,by decide,select h⟩
  · exact ⟨437,by decide,select h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem separated : ∀ r : Fin 1050,
    (test 1150 r → ¬test 1240 r ∧ ¬test 1066 r ∧ ¬test 1156 r) ∧
    (test 1240 r → ¬test 1066 r ∧ ¬test 1156 r) ∧ (test 1066 r → ¬test 1156 r) := by decide

/-- No three fixed right classes can cover every target under the four
small-prime tests, even when all allowed lifts modulo 25 are available. -/
theorem minimal {S : Finset ℕ} (h : Covers S) : 4 ≤ S.card := by
  obtain ⟨a,haS,ha⟩ := h 1150 (by decide)
  obtain ⟨b,hbS,hb⟩ := h 1240 (by decide)
  obtain ⟨c,hcS,hc⟩ := h 1066 (by decide)
  obtain ⟨d,hdS,hd⟩ := h 1156 (by decide)
  have haN := (separated ⟨a,ha.1⟩).1 ((test_iff _ _).mp ha)
  have hbN := (separated ⟨b,hb.1⟩).2.1 ((test_iff _ _).mp hb)
  have hcN := (separated ⟨c,hc.1⟩).2.2 ((test_iff _ _).mp hc)
  have hb' := (test_iff _ _).mp hb
  have hc' := (test_iff _ _).mp hc
  have hd' := (test_iff _ _).mp hd
  have hab : a ≠ b := fun e => haN.1 (e ▸ hb')
  have hac : a ≠ c := fun e => haN.2.1 (e ▸ hc')
  have had : a ≠ d := fun e => haN.2.2 (e ▸ hd')
  have hbc : b ≠ c := fun e => hbN.1 (e ▸ hc')
  have hbd : b ≠ d := fun e => hbN.2 (e ▸ hd')
  have hcd : c ≠ d := fun e => hcN (e ▸ hd')
  have hsub : ({a,b,c,d}:Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact haS
    · exact hbS
    · exact hcS
    · exact hdS
  simpa [hab,hac,had,hbc,hbd,hcd] using card_le_card hsub

#print axioms four_cover
#print axioms minimal

end Chen39FourRowCover
