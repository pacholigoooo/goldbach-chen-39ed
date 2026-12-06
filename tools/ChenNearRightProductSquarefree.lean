import ChenNearRightSquarefreeLogCount

/-!
Counting cross-edge collisions between the two affine factors of the left
Chen prime and the four shifted factors of the right Chen prime.
For each pair of offsets, the common prime divides one fixed target shift.
-/

namespace ChenNearRightProductSquarefree

open Finset Filter
open ChenNearRightRoughLogCount ChenNearRightSquarefreeLogCount
open scoped Classical
open private ChenPrescribedProgressions.log_power_le from Conjectures.Goldbach.ChenPrescribedProgressions

private def leftOffsets : Finset ℕ := {0, 2}
private def rightOffsets : Finset ℕ := {0, 2, 6, 8}

private noncomputable def largePrimeDivisors (X D : ℕ) (η : ℝ) : Finset ℕ :=
  D.primeFactors.filter (fun r => (X : ℝ) ^ η < (r : ℝ))

private def shiftedMultiples (n j r : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun q => r ∣ q + j)

private noncomputable def collisionsFor (X n : ℕ) (η : ℝ) (i j : ℕ) : Finset ℕ :=
  (largePrimeDivisors X (n + i + j) η).biUnion (shiftedMultiples n j)

/-- A union of residue classes containing all cross-edge collisions at large primes. -/
noncomputable def crossCollisionBad (X n : ℕ) (η : ℝ) : Finset ℕ :=
  leftOffsets.biUnion (fun i => rightOffsets.biUnion (collisionsFor X n η i))

/-- Each large common prime supplies one congruence class for the right index. -/
theorem mem_crossCollisionBad {X n q i j r : ℕ} {η : ℝ}
    (hn : 0 < n) (hq : q ≤ n) (hi : i = 0 ∨ i = 2)
    (hj : j = 0 ∨ j = 2 ∨ j = 6 ∨ j = 8)
    (hr : r.Prime) (hLarge : (X : ℝ) ^ η < (r : ℝ))
    (hLeft : r ∣ n - q + i) (hRight : r ∣ q + j) :
    q ∈ crossCollisionBad X n η := by
  have hD : r ∣ n + i + j := by
    rw [← show (n - q + i) + (q + j) = n + i + j by omega]
    exact dvd_add hLeft hRight
  have hPD : r ∈ (n + i + j).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr, hD, by omega⟩
  have hi' : i ∈ leftOffsets := by simpa [leftOffsets] using hi
  have hj' : j ∈ rightOffsets := by simpa [rightOffsets] using hj
  exact mem_biUnion.mpr ⟨i, hi', mem_biUnion.mpr ⟨j, hj',
    mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨hPD, hLarge⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hq), hRight⟩⟩⟩⟩

private theorem large_prime_card_le {X D : ℕ} {η : ℝ} (hX : 1 < X) (hD : 0 < D)
    (hDX : D ≤ X ^ 2) (hη : 0 < η) :
    ((largePrimeDivisors X D η).card : ℝ) ≤ 2 / η := by
  let S := largePrimeDivisors X D η
  have hx₀ : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hx₁ : 1 < (X : ℝ) := by exact_mod_cast hX
  have hprod : (((X : ℝ) ^ η) ^ S.card) ≤ (D : ℝ) := by
    calc
      _ = ∏ _r ∈ S, (X : ℝ) ^ η := (prod_const _).symm
      _ ≤ ∏ r ∈ S, (r : ℝ) := by
        apply prod_le_prod₀
        · intro _ _
          positivity
        · intro r hr
          exact (mem_filter.mp hr).2.le
      _ ≤ (D : ℝ) := by
        have hs : S ⊆ D.primeFactors := filter_subset _ _
        have hdvd : (∏ r ∈ S, r) ∣ D :=
          (prod_dvd_prod_of_subset S D.primeFactors (fun r => r) hs).trans
          (Nat.prod_primeFactors_dvd D)
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd hD hdvd)
  have hPow : (X : ℝ) ^ (η * (S.card : ℝ)) ≤ (X : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_mul_natCast hx₀, Real.rpow_ofNat]
    exact hprod.trans (by exact_mod_cast hDX)
  have he := (Real.rpow_le_rpow_left_iff hx₁).mp hPow
  exact (le_div_iff₀ hη).mpr (by simpa only [mul_comm] using he)

private theorem shifted_multiples_card_le (n j r : ℕ) :
    (shiftedMultiples n j r).card ≤ (n + j) / r + 1 := by
  rw [← Finset.card_range ((n + j) / r + 1)]
  apply card_le_card_of_injOn (fun q : ℕ => (q + j) / r)
  · intro q hq
    have hqn := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right (by omega)))
  · intro q hq t ht heq
    have hq' := Nat.div_mul_cancel (mem_filter.mp hq).2
    have ht' := Nat.div_mul_cancel (mem_filter.mp ht).2
    change (q + j) / r = (t + j) / r at heq
    rw [heq] at hq'
    omega

private theorem collisions_for_card_le {X n i j : ℕ} {η : ℝ}
    (hX : 120 ≤ X) (hn : 0 < n) (hnX : n ≤ 2 * X) (hi : i ≤ 2) (hj : j ≤ 8)
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    ((collisionsFor X n η i j).card : ℝ) ≤ (8 / η) * (X : ℝ) ^ (1 - η) := by
  let P := largePrimeDivisors X (n + i + j) η
  let x : ℝ := X
  have hx : 0 < x := Nat.cast_pos.mpr (by omega)
  have hx₁ : 1 ≤ x := Nat.one_le_cast.mpr (by omega)
  have hD : n + i + j ≤ X ^ 2 := by
    calc
      _ ≤ 3 * X := by omega
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right X (by omega)
  have hP : (P.card : ℝ) ≤ 2 / η := large_prime_card_le (by omega) (by omega) hD hη
  have hAnn : (1 : ℝ) ≤ x ^ (1 - η) := Real.one_le_rpow hx₁ (sub_nonneg.mpr hη₁)
  have hEach (r : ℕ) (hr : r ∈ P) :
      ((shiftedMultiples n j r).card : ℝ) ≤ 4 * x ^ (1 - η) := by
    have hrL : x ^ η ≤ (r : ℝ) := (mem_filter.mp hr).2.le
    have hrX : 0 < x ^ η := Real.rpow_pos_of_pos hx _
    have hn3 : ((n + j : ℕ) : ℝ) ≤ 3 * x := by
      change ((n + j : ℕ) : ℝ) ≤ 3 * (X : ℝ)
      exact_mod_cast (show n + j ≤ 3 * X by omega)
    have hQ : ((n + j : ℕ) : ℝ) / r ≤ 3 * x ^ (1 - η) := by
      calc
        _ ≤ ((n + j : ℕ) : ℝ) / x ^ η :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hrX hrL
        _ ≤ (3 * x) / x ^ η := div_le_div_of_nonneg_right hn3 hrX.le
        _ = _ := by rw [mul_div_assoc, Real.rpow_sub hx, Real.rpow_one]
    have hNat : ((shiftedMultiples n j r).card : ℝ) ≤ (((n + j) / r + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (shifted_multiples_card_le n j r)
    push_cast at hNat
    have hDiv := Nat.cast_div_le (α := ℝ) (m := n + j) (n := r)
    linarith only [hNat, hDiv, hQ, hAnn]
  calc
    _ ≤ ∑ r ∈ P, ((shiftedMultiples n j r).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := P) (t := shiftedMultiples n j))
    _ ≤ ∑ _r ∈ P, 4 * x ^ (1 - η) := sum_le_sum hEach
    _ = (P.card : ℝ) * (4 * x ^ (1 - η)) := by simp
    _ ≤ (2 / η) * (4 * x ^ (1 - η)) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by ring

/-- The large common primes cost only a power-saving number of endpoints,
uniformly for every target in the original size range. -/
theorem cross_collision_card_le {X n : ℕ} {η : ℝ} (hX : 120 ≤ X)
    (hn : 0 < n) (hnX : n ≤ 2 * X) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ((crossCollisionBad X n η).card : ℝ) ≤ (64 / η) * (X : ℝ) ^ (1 - η) := by
  let K := (8 / η) * (X : ℝ) ^ (1 - η)
  have hL : leftOffsets.card = 2 := by decide
  have hR : rightOffsets.card = 4 := by decide
  have hRow (i : ℕ) (hi : i ∈ leftOffsets) :
      (((rightOffsets.biUnion (collisionsFor X n η i)).card) : ℝ) ≤ 4 * K := by
    have hi' : i ≤ 2 := by
      have hh : i = 0 ∨ i = 2 := by simpa [leftOffsets] using hi
      omega
    calc
      _ ≤ ∑ j ∈ rightOffsets, ((collisionsFor X n η i j).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := rightOffsets) (t := collisionsFor X n η i))
      _ ≤ ∑ _j ∈ rightOffsets, K := by
        apply sum_le_sum
        intro j hj
        have hh : j = 0 ∨ j = 2 ∨ j = 6 ∨ j = 8 := by simpa [rightOffsets] using hj
        exact collisions_for_card_le hX hn hnX hi' (by omega) hη hη₁
      _ = _ := by simp [hR]
  calc
    _ ≤ ∑ i ∈ leftOffsets, (((rightOffsets.biUnion (collisionsFor X n η i)).card) : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := leftOffsets)
        (t := fun i => rightOffsets.biUnion (collisionsFor X n η i)))
    _ ≤ ∑ _i ∈ leftOffsets, 4 * K := sum_le_sum hRow
    _ = 2 * (4 * K) := by simp [hL]
    _ = _ := by dsimp only [K]; ring

private noncomputable def leftSquareBad (n R : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun q => n - q ∈ ChenSquareTailLarge.largeSquareTail n 2 R)

/-- A uniform envelope for the loss from both translated squares and cross-edge collisions. -/
noncomputable def productBad (X n : ℕ) (η : ℝ) : Finset ℕ :=
  let R := ⌊(X : ℝ) ^ η⌋₊
  crossCollisionBad X n η ∪ (ChenSquareTailLarge.largeSquareTail n 2 R ∪ leftSquareBad n R)

theorem product_bad_card_le {X n : ℕ} {η : ℝ} (hX : 120 ≤ X)
    (hn : 0 < n) (hnX : n ≤ 2 * X) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hCut : (2 : ℝ) ≤ (X : ℝ) ^ η) :
    ((productBad X n η).card : ℝ) ≤ (64 / η + 12) * (X : ℝ) ^ (1 - η) := by
  let R := ⌊(X : ℝ) ^ η⌋₊
  let Tail := ChenSquareTailLarge.largeSquareTail n 2 R
  have hXpos : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR : (X : ℝ) ^ η / 2 ≤ (R : ℝ) := by
    have hFloor := Nat.lt_floor_add_one ((X : ℝ) ^ η)
    change (X : ℝ) ^ η < (R : ℝ) + 1 at hFloor
    linarith only [hFloor, hCut]
  have hRpos : 0 < R := Nat.cast_pos.mp ((half_pos (Real.rpow_pos_of_pos hXpos η)).trans_le hR)
  have hLeft : (leftSquareBad n R).card ≤ Tail.card := by
    apply card_le_card_of_injOn (fun q : ℕ => n - q)
    · intro q hq
      exact (mem_filter.mp hq).2
    · intro q hq t ht heq
      change n - q = n - t at heq
      have hq' := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)
      have ht' := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ht).1)
      omega
  have hTail : (Tail.card : ℝ) ≤ 6 * (X : ℝ) ^ (1 - η) := by
    refine (ChenSquareTailLarge.large_square_tail_card_le (by decide : 0 < (2 : ℕ)) hRpos).trans ?_
    have hB : ((n + 2 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
      exact_mod_cast (show n + 2 ≤ 3 * X by omega)
    calc
      _ ≤ ((n + 2 : ℕ) : ℝ) / ((X : ℝ) ^ η / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos (Real.rpow_pos_of_pos hXpos _)) hR
      _ ≤ (3 * (X : ℝ)) / ((X : ℝ) ^ η / 2) := div_le_div_of_nonneg_right hB (by positivity)
      _ = _ := by
        rw [div_div_eq_mul_div, show (3 * (X : ℝ)) * 2 = 6 * (X : ℝ) by ring,
          mul_div_assoc, Real.rpow_sub hXpos, Real.rpow_one]
  have hUnion : ((productBad X n η).card : ℝ) ≤
      ((crossCollisionBad X n η).card : ℝ) + (Tail.card : ℝ) + ((leftSquareBad n R).card : ℝ) := by
    have h := (card_union_le (s := crossCollisionBad X n η) (t := Tail ∪ leftSquareBad n R)).trans
      (Nat.add_le_add_left (card_union_le (s := Tail) (t := leftSquareBad n R)) _)
    have h' : ((productBad X n η).card : ℝ) ≤
        ((crossCollisionBad X n η).card : ℝ) + ((Tail.card : ℝ) + ((leftSquareBad n R).card : ℝ)) :=
      by exact_mod_cast h
    linarith only [h']
  have hLeftCast : ((leftSquareBad n R).card : ℝ) ≤ Tail.card := Nat.cast_le.mpr hLeft
  linarith only [hUnion, cross_collision_card_le hX hn hnX hη hη₁,
    hTail, hLeftCast,
    show (64 / η + 12) * (X : ℝ) ^ (1 - η) =
      (64 / η) * (X : ℝ) ^ (1 - η) + 2 * (6 * (X : ℝ) ^ (1 - η)) by ring]

/-- The six values in an ordered representation, with the two Chen shifts included. -/
def fullProduct (n q : ℕ) : ℕ :=
  ((n - q) * (n - q + 2)) * ((q * (q + 2)) * ((q + 6) * (q + 8)))

private theorem shift_coprime {a i j M : ℕ} (hij : i < j) (hM : j - i ≤ M)
    (hClean : ∀ r : ℕ, r.Prime → r ≤ M → ¬ r ∣ a + i) :
    (a + i).Coprime (a + j) := by
  by_contra h
  obtain ⟨r, hr, h₁, h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hd : r ∣ j - i := by
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₂ h₁
  exact hClean r hr ((Nat.le_of_dvd (by omega) hd).trans hM) h₁

private theorem squarefree_of_join {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hc : a.Coprime b) : Squarefree (a * b) :=
  squarefree_mul_iff.mpr ⟨Nat.coprime_iff_isRelPrime.mp hc, ha, hb⟩

/-- Removing the uniform envelope suffices for the entire six-factor product. -/
theorem product_squarefree_of_not_bad {X z n q : ℕ} {β : ℝ}
    (hX : 120 ≤ X) (hn : 0 < n) (hβ : 0 < β)
    (hCut : (8 : ℝ) ≤ (X : ℝ) ^ (β / 2))
    (hq : q ∈ squarefreeAnchored X z n β) (hNot : q ∉ productBad X n (β / 2)) :
    Squarefree (fullProduct n q) := by
  let x : ℝ := X
  let p := n - q
  let η := β / 2
  let R := ⌊x ^ η⌋₊
  let Tail := ChenSquareTailLarge.largeSquareTail n 2 R
  obtain ⟨hAnchor, hExtra⟩ := mem_filter.mp hq
  obtain ⟨hSix, _, hEight⟩ := hExtra
  have hCentral : q ∈ ChenNearRightAbundance.centralNear X z n := (mem_filter.mp hAnchor).1
  have hNear : q ∈ ChenNearRightMultiplicity.nearEndpoints z n := (mem_filter.mp hCentral).1
  obtain ⟨hRange, hLeftChen, hRightChen, hq6, _⟩ := mem_filter.mp hNear
  have hqn := Nat.lt_succ_iff.mp (mem_range.mp hRange)
  have hpn : p ≤ n := Nat.sub_le _ _
  have hRough (r : ℕ) (hr : r.Prime) (hL : (r : ℝ) ≤ x ^ η) :=
    anchor_prime_exclusions_at_X hX hβ hAnchor hr hL
  have hTailSF (t : ℕ) (ht : t ≤ n)
      (hc : ∀ r : ℕ, r.Prime → (r : ℝ) ≤ x ^ η → ¬ r ∣ t + 2)
      (hT : t ∉ Tail) : Squarefree (t + 2) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hd
    by_cases hrL : R < r
    · exact hT (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ht),
        r, hrL, by simpa only [pow_two] using hd⟩)
    · have hR := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) η)
      have hre : (r : ℝ) ≤ x ^ η := (Nat.cast_le.mpr (le_of_not_gt hrL)).trans hR
      exact hc r hr hre ((dvd_mul_right r r).trans hd)
  have hLeftTail : p ∉ Tail := fun hp => hNot (mem_union_right _ (mem_union_right _
    (mem_filter.mpr ⟨hRange, hp⟩ : q ∈ leftSquareBad n R)))
  have hRightTail : q ∉ Tail := fun h => hNot (mem_union_right _ (mem_union_left _ h))
  have hp₂ := hTailSF p hpn (fun r hr hL => (hRough r hr hL).2.2.2) hLeftTail
  have hq₂ := hTailSF q hqn (fun r hr hL => (hRough r hr hL).2.1) hRightTail
  have hCross (i j : ℕ) (hi : i = 0 ∨ i = 2) (hj : j = 0 ∨ j = 2 ∨ j = 6 ∨ j = 8) :
      (p + i).Coprime (q + j) := by
    by_contra h
    obtain ⟨r, hr, hp, hq'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hLarge : x ^ η < (r : ℝ) := by
      apply lt_of_not_ge
      intro hL
      have hFour := hRough r hr hL
      rcases hi with rfl | rfl
      · exact hFour.2.2.1 (by simpa only [Nat.add_zero] using hp)
      · exact hFour.2.2.2 hp
    exact hNot (mem_union_left _ (mem_crossCollisionBad hn hqn hi hj hr hLarge hp hq'))
  have hSmall (r : ℕ) (hr : r.Prime) (hle : r ≤ 8) := hRough r hr ((Nat.cast_le.mpr hle).trans hCut)
  have hLeft : p.Coprime (p + 2) := by
    simpa only [Nat.add_zero] using
      shift_coprime (a := p) (i := 0) (j := 2) (M := 8) (by decide) (by decide)
        (fun r hr hle => by simpa only [Nat.add_zero] using (hSmall r hr hle).2.2.1)
  have hFirst (j : ℕ) (hj₀ : 0 < j) (hj₁ : j ≤ 8) : q.Coprime (q + j) := by
    simpa only [Nat.add_zero] using shift_coprime (a := q) (i := 0) (j := j) (M := 8)
      hj₀ (by omega) (fun r hr hle => by simpa only [Nat.add_zero] using (hSmall r hr hle).1)
  have hSecond (j : ℕ) (hj₀ : 2 < j) (hj₁ : j ≤ 8) : (q + 2).Coprime (q + j) :=
    shift_coprime (M := 8) hj₀ (by omega) (fun r hr hle => (hSmall r hr hle).2.1)
  have hLast : (q + 6).Coprime (q + 8) := by
    apply shift_coprime (M := 2) (by decide) (by decide)
    intro r hr hle hd
    have hr₂ := hr.two_le
    have hrEq : r = 2 := by omega
    have heven := Nat.mod_eq_zero_of_dvd hd
    rw [hrEq] at heven
    omega
  let A := q * (q + 2)
  let B := (q + 6) * (q + 8)
  have hSFLeft : Squarefree (p * (p + 2)) :=
    squarefree_of_join hLeftChen.1.prime.squarefree hp₂ hLeft
  have hSFA : Squarefree A := squarefree_of_join hRightChen.1.prime.squarefree hq₂
    (hFirst 2 (by decide) (by decide))
  have hSFB : Squarefree B := squarefree_of_join hSix hEight hLast
  have hAB : A.Coprime B :=
    (((hFirst 6 (by decide) (by decide)).mul_right (hFirst 8 (by decide) (by decide))).symm.mul_right
      ((hSecond 6 (by decide) (by decide)).mul_right (hSecond 8 (by decide) (by decide))).symm).symm
  have hCrossPair (i : ℕ) (hi : i = 0 ∨ i = 2) : (p + i).Coprime (A * B) :=
    ((hCross i 0 hi (by simp)).mul_right (hCross i 2 hi (by simp))).mul_right
      ((hCross i 6 hi (by simp)).mul_right (hCross i 8 hi (by simp)))
  have hJoin : (p * (p + 2)).Coprime (A * B) := by
    simpa only [Nat.add_zero] using
      ((hCrossPair 0 (by simp)).symm.mul_right (hCrossPair 2 (by simp)).symm).symm
  exact squarefree_of_join hSFLeft (squarefree_of_join hSFA hSFB hAB) hJoin

/-- Genuine near endpoints with the whole product squarefree. -/
noncomputable def productSquarefreeAnchored (X z n : ℕ) (β : ℝ) : Finset ℕ :=
  (squarefreeAnchored X z n β).filter (fun q => Squarefree (fullProduct n q))

theorem moebius_product_sq_of_mem {X z n q : ℕ} {β : ℝ}
    (hq : q ∈ productSquarefreeAnchored X z n β) :
    (ArithmeticFunction.moebius (fullProduct n q)) ^ 2 = 1 :=
  ArithmeticFunction.moebius_sq_eq_one_of_squarefree (mem_filter.mp hq).2

/-- The whole six-factor product is squarefree for at least half the
squarefree-shift witnesses on the very same good targets. -/
theorem near_pairs_logarithmic_product_squarefree :
    ∃ β c K δ : ℝ, 0 < β ∧ β < 1 / 262144 ∧ 0 < c ∧ 0 < K ∧ 0 < δ ∧ δ < 1 ∧
      ∃ X₀ : ℕ, ∀ X ≥ X₀,
        let z := ChenNearRightRows.sieveCut c X
        let H := K * (X : ℝ) /
          (Chen39NextPositive.scaleLog X ^ 4 * Real.log ((z : ℝ) + 2) ^ 6)
        let bad := (ChenPowerRows.window X).filter (fun n =>
          ((centralNearAnchored X z n β).card : ℝ) < H)
        ((bad.card : ℝ) ≤ 16 * (X : ℝ) ^ (1 - δ)) ∧
          ∀ n ∈ ChenPowerRows.window X, n ∉ bad →
            ((squarefreeAnchored X z n β).card : ℝ) / 2 ≤
              ((productSquarefreeAnchored X z n β).card : ℝ) ∧
            H / 4 ≤ ((productSquarefreeAnchored X z n β).card : ℝ) := by
  obtain ⟨β, c, K, δ, hβ, hβsmall, hc, hK, hδ, hδsmall, X₀, hNear⟩ :=
    near_pairs_logarithmic_squarefree
  let η := β / 2
  have hη : 0 < η := half_pos hβ
  have hη₁ : η ≤ 1 := by dsimp only [η]; linarith only [hβsmall]
  let A := (4 : ℝ) ^ 4 * (1 + Real.log (c + 2)) ^ 6
  have hA : 0 < A := by
    have hLog : 0 ≤ Real.log (c + 2) := Real.log_nonneg (by linarith only [hc])
    dsimp only [A]
    positivity
  let C := 64 / η + 12
  have hC : 0 < C := by dsimp only [C]; positivity
  let ε := K / (4 * A * C)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hPower := (tendsto_rpow_atTop hη).comp hNat
  refine ⟨β, c, K, δ, hβ, hβsmall, hc, hK, hδ, hδsmall, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (max 120 X₀), hPower.eventually_ge_atTop 8,
    hLog.eventually_ge_atTop 1, ChenPrescribedProgressions.log_power_le 10 hη hε]
    with X hX hCut hLogX hBudget
  dsimp only
  have hX120 : 120 ≤ X := (le_max_left ..).trans hX
  have hXX₀ : X₀ ≤ X := (le_max_right ..).trans hX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  let z := ChenNearRightRows.sieveCut c X
  let D := Chen39NextPositive.scaleLog X ^ 4 * Real.log ((z : ℝ) + 2) ^ 6
  let L := Real.log (X : ℝ)
  let H := K * (X : ℝ) / D
  change 1 ≤ L at hLogX
  have hL : 0 < L := zero_lt_one.trans_le hLogX
  have hD : 0 < D := by
    have hz : 0 < Real.log ((z : ℝ) + 2) :=
      Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) z])
    exact mul_pos (pow_pos (Chen39NextPositive.scale_log_pos X) _) (pow_pos hz _)
  have hLogLog : 0 ≤ 1 + Real.log L ∧ 1 + Real.log L ≤ L := by
    exact ⟨by linarith only [Real.log_nonneg hLogX],
      by linarith only [Real.log_le_sub_one_of_pos hL]⟩
  have hDenom : D ≤ K / (4 * C) * (X : ℝ) ^ η := by
    calc
      _ ≤ A * (L ^ 4 * (1 + Real.log L) ^ 6) :=
        logarithmic_denominator_comparison hX120 hc
      _ ≤ A * (L ^ 4 * L ^ 6) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLogLog.1 hLogLog.2 6) (pow_nonneg hL.le _))
          hA.le
      _ = A * L ^ 10 := by ring
      _ ≤ A * (ε * (X : ℝ) ^ η) := mul_le_mul_of_nonneg_left hBudget hA.le
      _ = _ := by
        dsimp only [ε]
        field_simp
  have hAbsorb : C * (X : ℝ) ^ (1 - η) ≤ H / 4 := by
    dsimp only [H]
    rw [div_div]
    apply (le_div_iff₀ (mul_pos hD (by norm_num))).mpr
    calc
      _ = (4 * C * (X : ℝ) ^ (1 - η)) * D := by ring
      _ ≤ (4 * C * (X : ℝ) ^ (1 - η)) * (K / (4 * C) * (X : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left hDenom (by positivity)
      _ = K * ((X : ℝ) ^ (1 - η) * (X : ℝ) ^ η) := by field_simp
      _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  obtain ⟨hExc, hCount⟩ := hNear X hXX₀
  refine ⟨hExc, ?_⟩
  intro n hn hGood
  have hI := mem_Icc.mp (mem_filter.mp hn).1
  have hnPos : 0 < n := by omega
  let S := squarefreeAnchored X z n β
  let G := productSquarefreeAnchored X z n β
  have hS : H / 2 ≤ (S.card : ℝ) := (hCount n hn hGood).2
  have hSubset : (S.filter (fun q => ¬ Squarefree (fullProduct n q))) ⊆ productBad X n η := by
    intro q hq
    obtain ⟨hMem, hNotSF⟩ := mem_filter.mp hq
    by_contra hNot
    exact hNotSF (product_squarefree_of_not_bad hX120 hnPos hβ hCut hMem hNot)
  have hRejected : (((S.filter (fun q => ¬ Squarefree (fullProduct n q))).card) : ℝ) ≤ H / 4 := by
    refine (Nat.cast_le.mpr (card_le_card hSubset)).trans ?_
    exact (product_bad_card_le hX120 hnPos hI.2 hη hη₁
      ((by norm_num : (2 : ℝ) ≤ 8).trans hCut)).trans hAbsorb
  have hPart : (G.card : ℝ) + (((S.filter (fun q => ¬ Squarefree (fullProduct n q))).card) : ℝ) =
      (S.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun q => Squarefree (fullProduct n q))
  change (S.card : ℝ) / 2 ≤ (G.card : ℝ) ∧ H / 4 ≤ (G.card : ℝ)
  constructor <;> linarith only [hS, hRejected, hPart]

#print axioms ChenNearRightProductSquarefree.near_pairs_logarithmic_product_squarefree
#print axioms ChenNearRightProductSquarefree.moebius_product_sq_of_mem
#print axioms ChenNearRightProductSquarefree.product_bad_card_le
#print axioms ChenNearRightProductSquarefree.product_squarefree_of_not_bad
#print axioms ChenNearRightProductSquarefree.mem_crossCollisionBad
#print axioms ChenNearRightProductSquarefree.cross_collision_card_le

end ChenNearRightProductSquarefree

