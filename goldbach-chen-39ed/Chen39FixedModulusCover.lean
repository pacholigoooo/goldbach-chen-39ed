import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! A fixed residue can eliminate nearly all members of any finite inventory
from the set of possible prime left endpoints. -/

namespace Chen39FixedModulusCover

open Finset
noncomputable section

variable {M : ℕ} [NeZero M]

def survivors (F : Finset ℕ) (r : ZMod M) : Finset ℕ := by
  classical exact F.filter fun q => IsUnit (r - (q : ZMod M))

private theorem unit_translates (q : ℕ) :
    ((univ : Finset (ZMod M)).filter fun r => IsUnit (r - (q : ZMod M))).card = M.totient := by
  classical
  let shift : (ZMod M)ˣ ↪ ZMod M :=
    ⟨fun u => (u : ZMod M) + q, fun _ _ h => Units.ext (add_right_cancel h)⟩
  have translated : (univ : Finset (ZMod M)).filter (fun r => IsUnit (r - (q : ZMod M))) =
      (univ : Finset (ZMod M)ˣ).map shift := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      refine ⟨h.unit, ?_⟩
      change (h.unit : ZMod M) + q = r
      rw [h.unit_spec, sub_add_cancel]
    · rintro ⟨u, rfl⟩
      change IsUnit (((u : ZMod M) + q) - q)
      simp
  rw [translated, card_map, card_univ, ZMod.card_units_eq_totient]

theorem residue_average (F : Finset ℕ) :
    ∑ r : ZMod M, (survivors F r).card = F.card * M.totient := by
  classical
  calc
    _ = ∑ r : ZMod M, ∑ q ∈ F, if IsUnit (r - (q : ZMod M)) then 1 else 0 := by
      apply sum_congr rfl
      intro r _
      exact (sum_boole _ _).symm
    _ = ∑ q ∈ F, ∑ r : ZMod M, if IsUnit (r - (q : ZMod M)) then 1 else 0 := sum_comm
    _ = ∑ _q ∈ F, M.totient := by
      apply sum_congr rfl
      intro q _
      rw [sum_boole, unit_translates]
      simp
    _ = _ := by simp

theorem exists_sparse_residue (F : Finset ℕ) :
    ∃ r : ZMod M, M * (survivors F r).card ≤ F.card * M.totient := by
  classical
  by_contra! h
  have hsum := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun r _ => h r)
  have hr : (∑ r : ZMod M, M * (survivors F r).card) = M * (F.card*M.totient) := by
    rw [← mul_sum, residue_average]
  simp [hr,ZMod.card] at hsum

theorem no_prime_after_removal {F : Finset ℕ} {r : ZMod M} {q n : ℕ}
    (hq : q ∈ F) (removed : q ∉ survivors F r) (hn : (n : ZMod M) = r)
    (hqn : q ≤ n) (hM : M < n-q) : ¬(n-q).Prime := by
  classical
  intro hp
  apply removed
  refine mem_filter.mpr ⟨hq, ?_⟩
  rw [← hn, ← Nat.cast_sub hqn, ZMod.isUnit_iff_coprime]
  exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos M) hM)

/-- This obstruction also covers small positive left endpoints. -/
theorem no_prime_of_one_mod_six_factor {n q l : ℕ} (hq : q ≤ n)
    (hn6 : n%6 = 4) (hq6 : q%6 = 5) (hl : l.Prime) (hl6 : l%6 = 1)
    (hd : l ∣ n-q) : ¬(n-q).Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exact hl.ne_one h
  · omega

#print axioms residue_average
#print axioms exists_sparse_residue
#print axioms no_prime_after_removal
#print axioms no_prime_of_one_mod_six_factor

end
end Chen39FixedModulusCover
