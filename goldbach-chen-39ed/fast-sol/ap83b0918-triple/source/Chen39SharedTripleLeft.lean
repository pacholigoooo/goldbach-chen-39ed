import Chen39SharedCoreLag

namespace Chen39ModFiveAP83

open Filter Finset MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section

open private Chen39ModFiveAP83.masked_cross_energy from Chen39ModFiveAP83Correlation

def markedCore (mark : ℕ → Prop) (L U u : ℕ) : ℂ :=
  if mark u then coreCoefficient L U u else 0

def markedTriple (mark : ℕ → Prop) (i j : Arm) (L U : ℕ) (x y : ℝ) : ℂ :=
  spectrum i L U x * (spectrum j L U y *
    conj (GoldbachWindow.poly (U+1) (markedCore mark L U) (x+y)))

theorem marked_triple_mass (mark : ℕ → Prop) (i j : Arm) (L U : ℕ) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, markedTriple mark i j L U x y) =
      ((∑ u ∈ Ioc L U, if mark u then phaseWeight (argument i u) *
        (phaseWeight (argument j u) * phaseWeight u) else 0 : ℝ) : ℂ) := by
  have h : ((range (U+1)).filter (· ∈ Ioc L U)) = Ioc L U := by
    ext u
    simp only [mem_filter,mem_range,mem_Ioc]
    omega
  change (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    GoldbachWindow.poly (U+1) (coefficient i L U) x *
      (GoldbachWindow.poly (U+1) (coefficient j L U) y *
        conj (GoldbachWindow.poly (U+1) (markedCore mark L U) (x+y)))) = _
  rw [triple_poly_integral,Complex.ofReal_sum,← h,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : u ∈ Ioc L U
  · have hc (a : Arm) : coefficient a L U u = (phaseWeight (argument a u) : ℂ) := by
      rw [coefficient,ite_eq_left hu]
      rfl
    rw [ite_eq_left hu]
    by_cases hm : mark u
    · rw [hc i,hc j,markedCore,ite_eq_left hm,coreCoefficient,ite_eq_left hu,
        Complex.conj_ofReal,ite_eq_left hm,Complex.ofReal_mul,Complex.ofReal_mul]
    · simp [markedCore,hm]
  · simp [coefficient,hu]

theorem marked_triple_positive {mark : ℕ → Prop} {i j : Arm} {L U : ℕ}
    (h : 0 < (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, markedTriple mark i j L U x y).re) :
    ∃ u ∈ Ioc L U, mark u ∧ (argument i u).Prime ∧ (argument j u).Prime ∧ u.Prime := by
  classical
  rw [marked_triple_mass,Complex.ofReal_re] at h
  by_contra! hn
  refine (not_le_of_gt h) (sum_nonpos fun u hu => ?_)
  by_cases hm : mark u
  · rw [ite_eq_left hm]
    have hnot := hn u hu hm
    by_cases hi : (argument i u).Prime
    · by_cases hj : (argument j u).Prime
      · have hb : ¬u.Prime := hnot hi hj
        simp [phaseWeight,hb]
      · simp [phaseWeight,hj]
    · simp [phaseWeight,hi]
  · simp [hm]

def markedAffineLag (A : Set ℝ) (mark : ℕ → Prop) (i j : Arm) (L U : ℕ) (h : ℤ) : ℂ :=
  lagCoefficient (A.indicator (fun x => ∫ y in (0 : ℝ)..1, markedTriple mark i j L U x y)) h

private theorem marked_energy (A : Set ℝ) (hA : MeasurableSet A) (mark : ℕ → Prop)
    (i j : Arm) {X : ℕ} (hX : 240 ≤ X) (s : Finset ℤ) {K : ℝ}
    (hSup : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∈ A →
      ‖spectrum i (uLower X) (uUpper X) x‖ ≤ K) :
    (∑ h ∈ s, ‖markedAffineLag A mark i j (uLower X) (uUpper X) h‖ ^ 2) ≤
      K^2 * (Real.log 4 * (X : ℝ) * Real.log (X : ℝ)^3) := by
  let L := uLower X
  let U := uUpper X
  let a := fun u => markedCore mark L U u * conj (coefficient j L U u)
  have hp : Continuous (GoldbachWindow.poly (U+1) a) := by
    unfold GoldbachWindow.poly GoldbachFourthMoment.phase
    fun_prop
  have hE := Chen39ModFiveAP83.masked_cross_energy s A hA (spectrum_cont i L U) hp hSup
  rw [GoldbachWindow.parseval] at hE
  have hi (x : ℝ) : (∫ y in (0 : ℝ)..1, markedTriple mark i j L U x y) =
      spectrum i L U x * conj (GoldbachWindow.poly (U+1) a x) :=
    triple_poly_inner (U+1) (markedCore mark L U) (coefficient i L U) (coefficient j L U) x
  have ham (u : ℕ) : ‖a u‖ ^ 2 ≤ ‖pairCoefficient j L U u‖ ^ 2 := by
    by_cases hm : mark u
    · simp [a,markedCore,hm,pairCoefficient]
    · simp [a,markedCore,hm]
  have hSum := sum_le_sum (fun u (_ : u ∈ range (U+1)) => ham u)
  exact (by simpa only [markedAffineLag,hi] using hE :
    (∑ h ∈ s, ‖markedAffineLag A mark i j L U h‖^2) ≤ K^2 * ∑ u ∈ range (U+1), ‖a u‖^2).trans
    (mul_le_mul_of_nonneg_left (hSum.trans (physical_pair_energy hX j)) (sq_nonneg _))

/-- Uniform in the mark, including marks containing the actual left Chen test. -/
theorem marked_affine_minor_lag_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (mark : ℕ → Prop) (i j : Arm) (s : Finset ℤ),
      (∑ h ∈ s, ‖markedAffineLag (commonMinor (uLower X) (uUpper X))
        mark i j (uLower X) (uUpper X) h‖ ^ 2) ≤
          C * (X : ℝ) ^ 3 / Real.log (X : ℝ) ^ 5 := by
  obtain ⟨K,hK,h⟩ := physical_minor_sup_from_main
  refine ⟨K^2 * Real.log 4, mul_pos (pow_pos hK _) (Real.log_pos (by norm_num)), ?_⟩
  filter_upwards [h,eventually_ge_atTop (240 : ℕ)] with X hX h240 mark i j s
  let A := commonMinor (uLower X) (uUpper X)
  refine (marked_energy A (common_minor_measurable _ _) mark i j h240 s (hX i)).trans_eq ?_
  have hXr : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  field_simp [(Real.log_pos hXr).ne']

def armMark (upper : Bool) (n u : ℕ) : Prop :=
  let q := if upper then 5*u-2 else 5*u-8
  let t := if upper then 5*u+6 else 5*u-6
  q ≤ n ∧ (n-q).Prime ∧ (n-q+2).primeFactorsList.length ≤ 2 ∧ t.primeFactorsList.length ≤ 2

private theorem prime_five_companion {u : ℕ} (hu : u.Prime) :
    (5*u).primeFactorsList.length ≤ 2 := by
  have hFive : (5 : ℕ).Prime := by decide
  have h := (Nat.perm_primeFactorsList_mul hFive.ne_zero hu.ne_zero).length_eq
  rw [List.length_append,Nat.primeFactorsList_prime hFive,Nat.primeFactorsList_prime hu] at h
  simpa using le_of_eq h

/-- A positive marked integral gives an exact witness in the calibrated
right interval. The left endpoint models the actual target and branch. -/
theorem marked_physical_union_of_positive {X n : ℕ} (hX : 240 ≤ X)
    (hn : n ∈ Ioc (X+X/2) (2*X))
    (h : 0 < (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      markedTriple (armMark false n) 1 0 (uLower X) (uUpper X) x y).re ∨
        0 < (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      markedTriple (armMark true n) 1 2 (uLower X) (uUpper X) x y).re) :
    ∃ q ∈ Ioc (5*X/6) (7*X/8), n-q ∈ Ioc (3*X/5) (2*(3*X/5)) ∧ q ≤ n ∧
      (n-q).Prime ∧ (n-q+2).primeFactorsList.length ≤ 2 ∧ q.Prime ∧
      (q+2).primeFactorsList.length ≤ 2 ∧ (q+6).Prime ∧
      (q+8).primeFactorsList.length ≤ 2 := by
  have hleft (q : ℕ) (hq : q ∈ Ioc (5*X/6) (7*X/8)) :
      n-q ∈ Ioc (3*X/5) (2*(3*X/5)) := by
    rw [mem_Ioc] at hn hq ⊢
    omega
  rcases h with hA | hB
  · obtain ⟨u,hu,hm,hT,hO,hp⟩ := marked_triple_positive hA
    have hu₂ := physical_arguments_right X u hu
    obtain ⟨h0,h1,_⟩ := actual_arguments hu₂
    rw [h0] at hO
    rw [h1] at hT
    have hQ := ((common_physical_window hu₂).mp hu).1
    obtain ⟨hQn,hL,hP,hC⟩ := hm
    have hF := prime_five_companion hp
    refine ⟨5*u-8,hQ,hleft _ hQ,hQn,hL,hP,hO,?_,?_,?_⟩
    · rwa [show 5*u-8+2 = 5*u-6 by omega]
    · rwa [show 5*u-8+6 = 5*u-2 by omega]
    · rwa [show 5*u-8+8 = 5*u by omega]
  · obtain ⟨u,hu,hm,hT,hO,hp⟩ := marked_triple_positive hB
    have hu₂ := physical_arguments_right X u hu
    obtain ⟨_,h1,h2⟩ := actual_arguments hu₂
    rw [h1] at hT
    rw [h2] at hO
    have hQ := ((common_physical_window hu₂).mp hu).2
    obtain ⟨hQn,hL,hP,hC⟩ := hm
    have hF := prime_five_companion hp
    refine ⟨5*u-2,hQ,hleft _ hQ,hQn,hL,hP,hT,?_,?_,?_⟩
    · rwa [show 5*u-2+2 = 5*u by omega]
    · rwa [show 5*u-2+6 = 5*u+4 by omega]
    · rwa [show 5*u-2+8 = 5*u+6 by omega]

#print axioms marked_triple_mass
#print axioms marked_affine_minor_lag_energy
#print axioms marked_physical_union_of_positive

end
end Chen39ModFiveAP83
