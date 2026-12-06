import Mathlib

namespace Chen39MixedPairSieve

theorem small_two_factors {p s t w : ℕ} (hp : p+2 = s*t)
    (hs : s ≤ w) (ht : t ≤ w) : p+2 ≤ w^2 := by
  simpa [hp, pow_two] using Nat.mul_le_mul hs ht

theorem residue_target {n p q k s : ℤ} (hn : n = p+q)
    (hfixed : s ∣ n+k) (hmarked : s ∣ q+k) : s ∣ p := by
  have h := dvd_sub hfixed hmarked
  convert h using 1
  omega

theorem hard_row_excludes_twenty_three (k : ℤ) :
    (16+1050*k-23)%7 = 0 := by omega

theorem large_mark_slack {b α g : ℝ} (hb : b ≤ 1) (ha : α ≤ 1/2)
    (hg : 2*g ≤ b-α) : α+g ≤ 3/4 := by linarith

theorem one_small_local_ratio {s : ℝ} (hs : 2 < s) :
    (1/s - 1/s^2) / (1 - 2/s) = (s-1)/(s*(s-2)) := by
  have h0 : s ≠ 0 := by linarith
  have h2 : s-2 ≠ 0 := by linarith
  have hnot : 1-2/s ≠ 0 := by
    intro h
    field_simp [h0] at h
    linarith
  field_simp [h0, h2, hnot]

theorem minimum_tag_stock {ι : Type*} (I : Finset ι) (A B : ι → ℝ) (d : ℝ) :
    (∑ i ∈ I, if B i ≤ d*A i then B i else d*A i) =
      ∑ i ∈ I, min (B i) (d*A i) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : B i ≤ d*A i
  · simp [hi]
  · simp [hi, min_eq_right (le_of_not_ge hi)]

theorem numerical_primes :
    Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 17 ∧ Nat.Prime 19 ∧ Nat.Prime 23 ∧
    Nat.Prime 29 ∧ Nat.Prime 37 ∧ Nat.Prime 41 ∧ Nat.Prime 47 ∧ Nat.Prime 53 ∧
    Nat.Prime 71 ∧ Nat.Prime 103 ∧ Nat.Prime 227 ∧ Nat.Prime 229 ∧ Nat.Prime 233 ∧
    Nat.Prime 257 ∧ Nat.Prime 263 ∧ Nat.Prime 347 ∧ Nat.Prime 349 ∧ Nat.Prime 353 ∧
    Nat.Prime 359 ∧ Nat.Prime 719 ∧ Nat.Prime 773 ∧ Nat.Prime 839 ∧ Nat.Prime 1049 ∧
    Nat.Prime 1051 ∧ Nat.Prime 2909 ∧ Nat.Prime 3863 := by norm_num

theorem numerical_witnesses :
    1049+17 = (1066:ℕ) ∧ 1049+2 = 1051 ∧ 17+2 = 19 ∧ 17+8 = 5*5 ∧
    839+227 = 1066 ∧ 839+2 = 29*29 ∧ 227+2 = 229 ∧ 227+8 = 5*47 ∧
    719+347 = 1066 ∧ 719+2 = 7*103 ∧ 347+2 = 349 ∧ 347+8 = 5*71 ∧
    2909+257 = 3166 ∧ 2909+2 = 41*71 ∧ 257+2 = 7*37 ∧ 257+8 = 5*53 ∧
    3863+353 = 4216 ∧ 3863+2 = 5*773 ∧ 353+2 = 5*71 ∧ 353+8 = 19*19 ∧
    1066%1050 = 16 ∧ 3166%1050 = 16 ∧ 4216%1050 = 16 := by decide

#print axioms small_two_factors
#print axioms residue_target
#print axioms hard_row_excludes_twenty_three
#print axioms large_mark_slack
#print axioms one_small_local_ratio
#print axioms minimum_tag_stock
#print axioms numerical_primes
#print axioms numerical_witnesses

end Chen39MixedPairSieve
