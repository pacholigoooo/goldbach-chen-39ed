import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Chen39AlignedRightBank

private theorem cast_large_prime {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (h : r < p) :
    (p : ZMod r) ≠ 0 := by
  intro he
  have hd := (ZMod.natCast_eq_zero_iff p r).mp he
  exact (Nat.ne_of_lt h) ((Nat.dvd_prime_two_le hp hr.two_le).mp hd)

private theorem five_ne {r : ℕ} (h : 5 < r) : (5 : ZMod r) ≠ 0 := by
  change (↑(5 : ℕ) : ZMod r) ≠ 0
  intro hz
  exact (Nat.not_le.mpr h) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 5 r).mp hz))

/-- For each prime from 11 through 2k the same local residue serves the whole A bank. -/
theorem branchA {r q u : ℕ} (hr : r.Prime) (hr5 : 5 < r)
    (hu : u.Prime) (htu : r < u) (ht : (q+6).Prime) (hqt : r < q+6)
    (ha : q+8 = 5*u) :
    (-8 - (q : ZMod r)) ≠ 0 ∧ (-8 - (q : ZMod r) + 2) ≠ 0 := by
  let : Fact r.Prime := ⟨hr⟩
  have had : (q : ZMod r)+8 = 5*(u : ZMod r) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun z : ℕ => (z : ZMod r)) ha
  have ht' : (q : ZMod r)+6 ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using cast_large_prime hr ht hqt
  have hu' := cast_large_prime hr hu htu
  constructor
  · intro hz
    apply mul_ne_zero (five_ne hr5) hu'
    linear_combination -hz - had
  · intro hz
    apply ht'
    linear_combination -hz

/-- The B bank has a common residue from its own forced quotient. -/
theorem branchB {r q u : ℕ} (hr : r.Prime) (hr5 : 5 < r)
    (hu : u.Prime) (htu : r < u) (hq : q.Prime) (hrq : r < q)
    (hb : q+2 = 5*u) :
    (-2 - (q : ZMod r)) ≠ 0 ∧ (-2 - (q : ZMod r) + 2) ≠ 0 := by
  let : Fact r.Prime := ⟨hr⟩
  have hbd : (q : ZMod r)+2 = 5*(u : ZMod r) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun z : ℕ => (z : ZMod r)) hb
  constructor
  · intro hz
    apply mul_ne_zero (five_ne hr5) (cast_large_prime hr hu htu)
    linear_combination -hz - hbd
  · intro hz
    apply cast_large_prime hr hq hrq
    linear_combination -hz

/-- Beyond twice the bank size the two forbidden residues per shift cannot fill a prime field. -/
theorem beyond_two_roots {r : ℕ} [NeZero r] (S : Finset (ZMod r)) (h : 2*S.card < r) :
    ∃ a : ZMod r, ∀ q ∈ S, a ≠ q ∧ a ≠ q-2 := by
  classical
  let F := S ∪ S.image (fun q => q-2)
  have hc : F.card < (Finset.univ : Finset (ZMod r)).card := by
    rw [Finset.card_univ, ZMod.card]
    calc
      F.card ≤ S.card + (S.image (fun q => q-2)).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ < r := by omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨a, fun q hq => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ha (Finset.mem_union_left _ hq)
  · rintro rfl
    exact ha (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))

#print axioms branchA
#print axioms branchB
#print axioms beyond_two_roots

end Chen39AlignedRightBank
