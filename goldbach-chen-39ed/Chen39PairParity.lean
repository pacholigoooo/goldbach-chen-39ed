import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace Chen39PairParity

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- Exact separation of observed data from the possible data under a linear constraint. -/
theorem measurement_separation (S : Submodule K V) (A : V →ₗ[K] W) (b : W) :
    (∀ x ∈ S, A x ≠ b) ↔
    ∃ f : W →ₗ[K] K, f b ≠ 0 ∧ ∀ x ∈ S, f (A x) = 0 := by
  constructor
  · intro h
    have hb : b ∉ S.map A := by
      rintro ⟨x, hx, heq⟩
      exact h x hx heq
    obtain ⟨f, hfb, hker⟩ := Submodule.exists_le_ker_of_notMem hb
    exact ⟨f, hfb, fun x hx => hker ⟨x, hx, rfl⟩⟩
  · rintro ⟨f, hfb, hf⟩ x hx heq
    exact hfb (heq ▸ hf x hx)

variable {ι : Type*}

/-- Left indicators which vanish on every eligible right edge of a target. -/
def zeroOn (E : Set ι) : Submodule K (ι → K) where
  carrier := {x | ∀ i ∈ E, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy i hi := by simp [Pi.add_apply, hx i hi, hy i hi]
  smul_mem' a _ hx i hi := by simp [Pi.smul_apply, hx i hi]

/-- Over the two-element field the nonzero witness is a true bit. -/
theorem forced_coordinate_iff (E : Set ι) (A : (ι → K) →ₗ[K] W) (b : W) :
    (∀ x, A x = b → ∃ i ∈ E, x i ≠ 0) ↔
    ∃ f : W →ₗ[K] K, f b ≠ 0 ∧
      ∀ x, (∀ i ∈ E, x i = 0) → f (A x) = 0 := by
  classical
  change _ ↔ ∃ f : W →ₗ[K] K, f b ≠ 0 ∧ ∀ x ∈ zeroOn E, f (A x) = 0
  rw [← measurement_separation]
  constructor
  · intro h x hx heq
    obtain ⟨i, hi, hxi⟩ := h x heq
    exact hxi (hx i hi)
  · intro h x heq
    by_contra! hzero
    exact h x hzero heq

#print axioms measurement_separation
#print axioms forced_coordinate_iff

end Chen39PairParity
