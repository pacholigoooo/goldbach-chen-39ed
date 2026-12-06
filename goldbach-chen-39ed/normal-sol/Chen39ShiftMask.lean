import Mathlib

/-! The collision and influence counts for suppressing the single shift six. -/

namespace Chen39ShiftMask

open Finset
open scoped Classical

def selected (bits : ℕ → Bool) (q : ℕ) : Prop := bits q = true ∧ bits (q + 6) = false

theorem no_selected_pair_six {bits : ℕ → Bool} {q : ℕ} (hq : selected bits q) :
    ¬selected bits (q + 6) := by
  intro hs
  exact Bool.false_ne_true (hq.2.symm.trans hs.1)

def coordinates (q : ℕ) : Finset ℕ := {q, q + 6}

private theorem collision_iff {a b : ℕ} :
    ¬Disjoint (coordinates a) (coordinates b) ↔ a = b ∨ a = b + 6 ∨ a + 6 = b := by
  rw [coordinates, coordinates, disjoint_insert_left, disjoint_singleton_left]
  simp only [mem_insert, mem_singleton, not_and_or, not_not]
  omega

theorem right_coordinates_disjoint {q h : ℕ} (hh₀ : 0 < h) (hh₆ : h ≠ 6) :
    Disjoint (coordinates q) (coordinates (q + h)) := by
  by_contra hbad
  have := collision_iff.mp hbad
  omega

def collides (n h q : ℕ) : Prop :=
  ¬Disjoint (coordinates (n - q)) (coordinates q) ∨
    ¬Disjoint (coordinates (n - q)) (coordinates (q + h))

private def collisionCandidates (n h : ℕ) : Fin 6 → ℕ :=
  ![n / 2, (n - 6) / 2, (n + 6) / 2, (n - h) / 2, (n - h - 6) / 2, (n + 6 - h) / 2]

/-- With the two right anchors disjoint, at most six possible left anchors collide
    with a right anchor, even after imposing interval or congruence restrictions. -/
theorem card_collides_le_six (S : Finset ℕ) (n h : ℕ) (hS : ∀ q ∈ S, q ≤ n) :
    ((S.filter (collides n h)).card) ≤ 6 := by
  classical
  have hSub : S.filter (collides n h) ⊆ univ.image (collisionCandidates n h) := by
    intro q hq
    obtain ⟨hMem, hCollision⟩ := mem_filter.mp hq
    have hRange := hS q hMem
    simp only [collides, collision_iff] at hCollision
    rcases hCollision with (he | he | he) | (he | he | he)
    · exact mem_image.mpr ⟨0, mem_univ _, by simp [collisionCandidates]; omega⟩
    · exact mem_image.mpr ⟨1, mem_univ _, by simp [collisionCandidates]; omega⟩
    · exact mem_image.mpr ⟨2, mem_univ _, by simp [collisionCandidates]; omega⟩
    · exact mem_image.mpr ⟨3, mem_univ _, by simp [collisionCandidates]; omega⟩
    · exact mem_image.mpr ⟨4, mem_univ _, by simp [collisionCandidates]; omega⟩
    · exact mem_image.mpr ⟨5, mem_univ _, by simp [collisionCandidates]; omega⟩
  apply (card_le_card hSub).trans
  exact (card_image_le (f := collisionCandidates n h)).trans (by simp)

def tripleCoordinates (n h q : ℕ) : Finset ℕ :=
  coordinates (n - q) ∪ coordinates q ∪ coordinates (q + h)

private def influencedCandidates (n h i : ℕ) : Fin 6 → ℕ :=
  ![n - i, n + 6 - i, i, i - 6, i - h, i - h - 6]

/-- One bit can change at most six summands of a shifted triple sum. -/
theorem card_influenced_le_six (S : Finset ℕ) (n h i : ℕ) (hS : ∀ q ∈ S, q ≤ n) :
    ((S.filter fun q => i ∈ tripleCoordinates n h q).card) ≤ 6 := by
  classical
  have hSub : (S.filter fun q => i ∈ tripleCoordinates n h q) ⊆
      univ.image (influencedCandidates n h i) := by
    intro q hq
    obtain ⟨hMem, hCoordinates⟩ := mem_filter.mp hq
    have hRange := hS q hMem
    simp only [tripleCoordinates, coordinates, mem_union, mem_insert, mem_singleton] at hCoordinates
    rcases hCoordinates with ((he | he) | (he | he)) | (he | he)
    · exact mem_image.mpr ⟨0, mem_univ _, by simp [influencedCandidates]; omega⟩
    · exact mem_image.mpr ⟨1, mem_univ _, by simp [influencedCandidates]; omega⟩
    · exact mem_image.mpr ⟨2, mem_univ _, by simp [influencedCandidates]; omega⟩
    · exact mem_image.mpr ⟨3, mem_univ _, by simp [influencedCandidates]; omega⟩
    · exact mem_image.mpr ⟨4, mem_univ _, by simp [influencedCandidates]; omega⟩
    · exact mem_image.mpr ⟨5, mem_univ _, by simp [influencedCandidates]; omega⟩
  apply (card_le_card hSub).trans
  exact (card_image_le (f := influencedCandidates n h i)).trans (by simp)

#print axioms no_selected_pair_six
#print axioms card_collides_le_six
#print axioms card_influenced_le_six

end Chen39ShiftMask
