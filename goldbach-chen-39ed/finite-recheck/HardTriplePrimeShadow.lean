import Mathlib

namespace Chen39HardTriplePrimeShadow

-- Bits from least to most significant are the parent, middle, A and B child.
abbrev Table := List (ℕ × ℕ)

def twoTable : Table :=
  [(3,4),(13,2),(5,2),(9,2),(14,2),(6,2),(10,2),(4,2),(8,2),(0,5)]

def threeTable : Table :=
  [(3,3),(13,1),(5,2),(9,2),(1,1),(14,1),(6,2),(10,2),(2,1),
   (12,1),(4,2),(8,2),(0,7)]

def productTable : Table :=
  [(3,12),(13,4),(5,8),(9,8),(1,4),(14,3),(6,6),(10,6),
   (12,2),(4,4),(8,4),(0,20)]

def mass (tab : Table) (mask : ℕ) : ℕ :=
  ((tab.filter (fun row => row.1 &&& mask == mask)).map Prod.snd).sum

theorem two_certificate :
    (List.range 16).map (mass twoTable) =
      [25,10,10,4,10,4,4,0,10,4,4,0,4,2,2,0] := by decide

theorem three_certificate :
    (List.range 16).map (mass threeTable) =
      [27,9,9,3,9,3,3,0,9,3,3,0,3,1,1,0] := by decide

theorem product_certificate :
    (List.range 16).map (mass productTable) =
      [81,36,27,12,27,12,9,0,27,12,9,0,9,4,3,0] := by decide

private def bit (x : Bool) : ℕ := if x then 1 else 0

/-- Averaging this pointwise inequality with pairwise independent bits yields
    6p² ≤ 2p+p². -/
theorem pair_pointwise (u m a b : Bool)
    (ha : ¬(u = true ∧ m = true ∧ a = true))
    (hb : ¬(u = true ∧ m = true ∧ b = true)) :
    bit u*bit a + bit u*bit b + bit m*bit a + bit m*bit b + 2*bit u*bit m ≤
      bit u + bit m + bit a*bit b := by
  cases u <;> cases m <;> cases a <;> cases b <;> simp_all [bit]

theorem max_pair_probability {p : ℝ} (hp : 0 < p) (h : 6*p^2 ≤ 2*p+p^2) :
    p ≤ 2/5 := by
  by_contra! hlarge
  nlinarith [mul_pos hp (sub_pos.mpr hlarge)]

/-- At a parent-only base row the two distinct child events have union at most
    the probability of that base row. -/
theorem triple_pointwise (u m a b : Bool)
    (ha : ¬(u = true ∧ m = true ∧ a = true))
    (hb : ¬(u = true ∧ m = true ∧ b = true)) :
    bit u*bit a + bit u*bit b + bit u*bit m ≤ bit u + bit u*bit a*bit b := by
  cases u <;> cases m <;> cases a <;> cases b <;> simp_all [bit]

theorem triple_probability_polynomial {p : ℝ} (hp : 0 < p) (h : 3*p^2 ≤ p+p^3) :
    0 ≤ p^2-3*p+1 := by
  by_contra! hneg
  nlinarith [mul_neg_of_pos_of_neg hp hneg]

theorem separated_images (u v : ℤ) :
    5*u-8 ≠ 5*v-2 ∧ 5*u-8 ≠ 5*v+4 ∧ 5*u-2 ≠ 5*v+4 := by omega

theorem increasing_packet {u : ℤ} (hu : 5 ≤ u) :
    u < 5*u-8 ∧ u < 5*u-2 ∧ u < 5*u+4 := by omega

theorem actual_quartet :
    Nat.Prime 71 ∧ Nat.Prime (5*71-8) ∧ Nat.Prime (5*71-2) ∧ Nat.Prime (5*71+4) ∧
    Nat.Prime (5*71-6) ∧ (5*71+6 = 19*19) ∧ Nat.Prime 19 := by norm_num

end Chen39HardTriplePrimeShadow

#print axioms Chen39HardTriplePrimeShadow.two_certificate
#print axioms Chen39HardTriplePrimeShadow.three_certificate
#print axioms Chen39HardTriplePrimeShadow.product_certificate
#print axioms Chen39HardTriplePrimeShadow.pair_pointwise
#print axioms Chen39HardTriplePrimeShadow.max_pair_probability
#print axioms Chen39HardTriplePrimeShadow.triple_pointwise
#print axioms Chen39HardTriplePrimeShadow.triple_probability_polynomial
#print axioms Chen39HardTriplePrimeShadow.separated_images
#print axioms Chen39HardTriplePrimeShadow.increasing_packet
#print axioms Chen39HardTriplePrimeShadow.actual_quartet
