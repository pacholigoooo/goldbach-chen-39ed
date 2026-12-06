import Chen39SharedLeftRuns

namespace Chen39HardTripleStart

open Chen39SharedLeftRuns

private theorem first_four_centers {q : ℕ} (h0 : q.Prime) (h1 : (q+6).Prime)
    (h2 : (q+12).Prime) (h3 : (q+18).Prime) : q = 5 ∨ q % 5 = 1 := by
  have to_five {m : ℕ} (hm : m.Prime) (hd : 5 ∣ m) : m = 5 :=
    ((Nat.dvd_prime hm).mp hd |>.resolve_left (by decide)).symm
  have alt : q % 5 = 1 ∨ 5 ∣ q ∨ 5 ∣ q+6 ∨ 5 ∣ q+12 ∨ 5 ∣ q+18 := by omega
  rcases alt with h | h | h | h | h
  · exact Or.inr h
  · exact Or.inl (to_five h0 h)
  · have := to_five h1 h
    omega
  · have := to_five h2 h
    omega
  · have := to_five h3 h
    omega

theorem hard_three_iff {n : ℕ} (hn : n % 30 = 16) :
    (∃ p, sharedLeft n p 3) ↔ Chen (n-5) := by
  constructor
  · rintro ⟨p, q, hsum, hp, h⟩
    have hq : Chen q := by simpa using (h 0 (by decide)).1
    have h1 : (q+6).Prime := by simpa using (h 0 (by decide)).2.1
    have h2 : (q+12).Prime := by simpa [Nat.add_assoc] using (h 1 (by decide)).2.1
    have h3 : (q+18).Prime := (h 2 (by decide)).2.1
    rcases first_four_centers hq.1 h1 h2 h3 with heq | hmod
    · rwa [show n-5 = p by omega]
    · have hdiv : 5 ∣ p := by omega
      have hp5 : p = 5 := ((Nat.dvd_prime hp.1).mp hdiv |>.resolve_left (by decide)).symm
      rwa [show n-5 = q by omega]
  · intro h
    obtain ⟨q, hsum, hp, hall⟩ :=
      (four_iff n (n-5)).mpr ⟨h, by omega⟩
    exact ⟨n-5, q, hsum, hp, fun j hj => hall j (by omega)⟩

theorem hard_three_gives_four {n : ℕ} (hn : n % 30 = 16)
    (h : ∃ p, sharedLeft n p 3) : sharedLeft n (n-5) 4 :=
  (four_iff n (n-5)).mpr ⟨(hard_three_iff hn).mp h, by omega⟩

theorem proper_divisor_blocks {n d : ℕ} (hn : n % 30 = 16)
    (hd : 1 < d) (hdiv : d ∣ n-5) (hbig : d+5<n) : ¬ ∃ p, sharedLeft n p 3 := by
  intro h
  have hprime := ((hard_three_iff hn).mp h).1
  have := (Nat.dvd_prime hprime).mp hdiv
  omega

/-- Select the anchor within a three-target run and the right start modulo 7.
    A left prime and its companion avoid both small wheel primes. -/
theorem choose_three_member : ∀ a : Fin 5, ∀ b : Fin 7,
    ∃ j : Fin 3, ∃ v : Fin 7, 4 ≤ v.val ∧
      (1+j.val)%5 ≠ a.val ∧ (1+j.val)%5 ≠ (a.val+2)%5 ∧
      (v.val+6*j.val)%7 ≠ b.val ∧ (v.val+6*j.val)%7 ≠ (b.val+2)%7 := by
  decide

/-- Two consecutive targets can keep their specified starting position. -/
theorem choose_pair_start : ∀ a : Fin 5, ∀ b : Fin 7,
    ∃ u : Fin 5, ∃ v : Fin 7, (u.val = 1 ∨ u.val = 2) ∧
      (v.val = 3 ∨ v.val = 4 ∨ v.val = 5) ∧
      u.val ≠ a.val ∧ u.val ≠ (a.val+2)%5 ∧
      v.val ≠ b.val ∧ v.val ≠ (b.val+2)%7 := by
  decide

/-- The anchored point may always be restricted to the first two targets.
    The two right starts used here are fixed actual four-center patterns. -/
theorem four_anchor_wheel : ∀ a : Fin 5, ∀ b : Fin 7,
    ∃ j : Fin 2, ∃ i : Fin 2, let y : ℕ := if i.val = 0 then 122021 else 278801
      (y+6*j.val)%5 ≠ a.val ∧ (y+6*j.val)%5 ≠ (a.val+2)%5 ∧
      (y+6*j.val)%7 ≠ b.val ∧ (y+6*j.val)%7 ≠ (b.val+2)%7 := by decide

private theorem prime_of_one_factor {m : ℕ} (hm : 2 ≤ m)
    (hlen : m.primeFactorsList.length ≤ 1) : m.Prime := by
  have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
  cases he : m.primeFactorsList with
  | nil => simp [he] at hprod; omega
  | cons a s =>
    have tail : s = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [he, List.length_cons] at hlen
      omega
    have ha := Nat.prime_of_mem_primeFactorsList (show a ∈ m.primeFactorsList by simp [he])
    have heq : a = m := by simpa [he, tail] using hprod
    exact heq ▸ ha

private theorem prime_cofactor_iff {s t : ℕ} (hs : s.Prime) (ht : 2 ≤ t) :
    (s*t).primeFactorsList.length ≤ 2 ↔ t.Prime := by
  have hlen := (Nat.perm_primeFactorsList_mul hs.ne_zero (by omega : t ≠ 0)).length_eq
  rw [Nat.primeFactorsList_prime hs, List.length_append] at hlen
  simp only [List.length_cons, List.length_nil] at hlen
  constructor
  · exact fun h => prime_of_one_factor ht (by omega)
  · intro h
    rw [Nat.primeFactorsList_prime h] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    omega

theorem triple_136_iff (t : ℕ) :
    (∃ p, sharedLeft (136+210*t) p 3) ↔
      (131+210*t).Prime ∧ (19+30*t).Prime := by
  rw [hard_three_iff (by omega : (136+210*t)%30=16)]
  change ((136+210*t-5).Prime ∧ (136+210*t-5+2).primeFactorsList.length ≤ 2) ↔ _
  rw [show 136+210*t-5 = 131+210*t by omega,
      show 131+210*t+2 = 7*(19+30*t) by omega,
      prime_cofactor_iff (by decide : Nat.Prime 7) (by omega : 2 ≤ 19+30*t)]

theorem triple_166_impossible (t : ℕ) : ¬ ∃ p, sharedLeft (166+210*t) p 3 := by
  apply proper_divisor_blocks (d := 7) <;> omega

private theorem exhaust_two {d m : ℕ} (hd : 2 ≤ d.primeFactorsList.length)
    (hm : m ≠ 0) (hdiv : d ∣ m) (hΩ : m.primeFactorsList.length ≤ 2) : m = d := by
  obtain ⟨t, he⟩ := hdiv
  have hd0 : d ≠ 0 := by rintro rfl; simp_all
  have ht0 : t ≠ 0 := by rintro rfl; simp_all
  have lengths := (Nat.perm_primeFactorsList_mul hd0 ht0).length_eq
  rw [← he, List.length_append] at lengths
  have nil := List.eq_nil_of_length_eq_zero (show t.primeFactorsList.length = 0 by omega)
  have h1 := ((Nat.primeFactorsList_eq_nil t).mp nil).resolve_left ht0
  simpa only [h1, mul_one] using he

private abbrev unitCondition (t : ℕ) : Prop :=
  ¬ 5 ∣ t ∧ ¬ 7 ∣ t ∧ ¬ 25 ∣ t+2 ∧ ¬ 35 ∣ t+2

private theorem large_center {t : ℕ} (ht : 35 < t) (hc : Chen t) : unitCondition t := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (Nat.dvd_prime hc.1).mp h
    omega
  · have := (Nat.dvd_prime hc.1).mp h
    omega
  · have h25 : 2 ≤ (25 : ℕ).primeFactorsList.length := by
      rw [show (25 : ℕ) = 5^2 by decide, (by decide : Nat.Prime 5).primeFactorsList_pow,
        List.length_replicate]
    have := exhaust_two h25 (by omega) h hc.2
    omega
  · have len := (Nat.perm_primeFactorsList_mul (a := 5) (b := 7) (by decide) (by decide)).length_eq
    rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 5),
      Nat.primeFactorsList_prime (by decide : Nat.Prime 7), List.length_append] at len
    have h35 : 2 ≤ (35 : ℕ).primeFactorsList.length := by
      change 2 ≤ (5*7 : ℕ).primeFactorsList.length
      simpa only [List.length_cons, List.length_nil] using len.ge
    have := exhaust_two h35 (by omega) h hc.2
    omega

private def regular (a k : ℕ) : Bool :=
  (List.range (k+1)).all (fun i => decide (unitCondition (a+6*i)))

private def small (a k : ℕ) : Bool :=
  decide (a+6*k < 35)

/-- Every true right start projects into the finite wheel or a checked small row. -/
theorem right_projects {q k : ℕ} (hq6 : q%6=5) (h : ∀ i ≤ k, Chen (q+6*i)) :
    (regular (q%1050) k || small (q%1050) k) = true := by
  by_cases hq : q ≤ 35
  · have hmod : q%1050 = q := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    apply Bool.or_eq_true_iff.mpr
    right
    apply decide_eq_true
    by_contra! hn
    have h35 : ¬ Chen 35 := fun hc => (by decide : ¬ Nat.Prime 35) hc.1
    have cases : q=5 ∨ q=11 ∨ q=17 ∨ q=23 ∨ q=29 ∨ q=35 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h35 (h 5 (by omega))
    · exact h35 (h 4 (by omega))
    · exact h35 (h 3 (by omega))
    · exact h35 (h 2 (by omega))
    · exact h35 (h 1 (by omega))
    · exact h35 (h 0 (by omega))
  · apply Bool.or_eq_true_iff.mpr
    left
    simp only [regular, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro i hi
    have hu := large_center (by omega : 35 < q+6*i) (h i (by omega))
    unfold unitCondition at *
    omega

private def rowCount (k : ℕ) : ℕ :=
  ((List.range 175).filter (fun i => regular (5+6*i) k || small (5+6*i) k)).length

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem projected_counts : (List.range 5).map (fun i => rowCount (i+1)) = [60,31,14,1,0] := by
  decide

end Chen39HardTripleStart

#print axioms Chen39HardTripleStart.hard_three_iff
#print axioms Chen39HardTripleStart.hard_three_gives_four
#print axioms Chen39HardTripleStart.proper_divisor_blocks
#print axioms Chen39HardTripleStart.choose_three_member
#print axioms Chen39HardTripleStart.choose_pair_start
#print axioms Chen39HardTripleStart.four_anchor_wheel
#print axioms Chen39HardTripleStart.triple_136_iff
#print axioms Chen39HardTripleStart.triple_166_impossible
#print axioms Chen39HardTripleStart.right_projects
#print axioms Chen39HardTripleStart.projected_counts
