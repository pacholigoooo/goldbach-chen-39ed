import Chen39OfficialMixedPrimeShifts
import Chen39ModFiveAP83Correlation

/-! A target coefficient with the same genuine pair of right Chen primes for
all frequencies. The varying integer is the represented sum. -/
namespace Chen39FixedRightTargetArcs

open Finset MeasureTheory InsideProgression Chen39ProgressionMixedArc
open GoldbachFourthMoment (phase phase_add)
open scoped Classical ComplexConjugate
noncomputable section

open private GoldbachWindow.mode_integral from Conjectures.Goldbach.FrontierGrhMediumZones

def chen (q : ℕ) : Prop := q.Prime ∧ (q+2).primeFactorsList.length ≤ 2

def stock (d b M : ℕ) : Finset ℕ := (range (M+1)).filter fun k =>
  chen (d*k+b) ∧ chen (d*k+b+6)

def rightCoefficient (R : Finset ℕ) (k : ℕ) : ℂ := if k∈R then 1 else 0

def rightSpectrum (M : ℕ) (R : Finset ℕ) : ℝ→ℂ := GoldbachWindow.poly (M+1) (rightCoefficient R)

def targetArc (A : Set ℝ) (d a M : ℕ) (R : Finset ℕ) (m : ℤ) : ℂ :=
  lag A (insideSum d a M) (fun t => conj (rightSpectrum M R t)) m

private theorem right_second {M : ℕ} {R : Finset ℕ} (hR : R⊆range (M+1)) :
    (∫ t in (0:ℝ)..1, ‖conj (rightSpectrum M R t)‖^2) = R.card := by
  simp only [Complex.norm_conj,rightSpectrum,GoldbachWindow.parseval]
  have he : (range (M+1)).filter (·∈R) = R := by ext k; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨hR h,h⟩⟩
  calc ∑ k∈range (M+1), ‖rightCoefficient R k‖^2 = ∑ k∈range (M+1), if k∈R then (1:ℝ) else 0 := by
         apply sum_congr rfl
         intro k _
         by_cases h : k∈R <;> simp [rightCoefficient,h]
       _ = _ := by rw [←sum_filter,he]; simp

theorem target_energy :
    ∃ K : ℝ, 0<K ∧ ∃ N₀ : ℕ, ∀ N≥N₀, ∀ d : ℕ, 3≤d →
      (d:ℝ)*Real.log N^48 ≤ Real.sqrt N → ∀ a : ℕ, a<d → a.Coprime d →
      ∀ R⊆range (N/d+1), ∀ H : Finset ℤ,
        ∑ m∈H, ‖targetArc (Chen39OfficialMixedPrimeShifts.minor N d) d a (N/d) R m‖^2 ≤
          (K*((N/d:ℕ):ℝ)/Real.log N^4)^2*R.card := by
  obtain ⟨K,hK,T,hT⟩ := uniform_of_grh LFunction_eq_zero_re
  refine ⟨K,hK,T,?_⟩
  intro N hN d hd hsize a ha hca R hR H
  have hs : Continuous (insideSum d a (N/d)) := by unfold insideSum GoldbachWindow.poly phase; fun_prop
  have hr : Continuous (rightSpectrum (N/d) R) := by unfold rightSpectrum GoldbachWindow.poly phase; fun_prop
  have h := mean_square (A:=Chen39OfficialMixedPrimeShifts.minor N d)
    (T:=fun t => conj (rightSpectrum (N/d) R t)) (measurable_majorArcs _ _).compl hs
    (Complex.continuous_conj.comp hr) (hT N hN d hd hsize a ha hca) H
  rw [right_second hR] at h
  exact h

/-- Parseval controls the exceptional target sums with the right gap held at six. -/
theorem exceptional_targets :
    ∃ K : ℝ, 0<K ∧ ∃ N₀ : ℕ, ∀ N≥N₀, ∀ d : ℕ, 3≤d →
      (d:ℝ)*Real.log N^48 ≤ Real.sqrt N → ∀ a : ℕ, a<d → a.Coprime d →
      ∀ b : ℕ, ∀ R⊆stock d b (N/d), R.Nonempty → ∀ (H : Finset ℤ) (ε : ℝ), 0<ε →
        (((H.filter fun m => ε*(R.card:ℝ) ≤
          ‖targetArc (Chen39OfficialMixedPrimeShifts.minor N d) d a (N/d) R m‖).card):ℝ) ≤
          (K*((N/d:ℕ):ℝ)/Real.log N^4)^2/(ε^2*R.card) := by
  obtain ⟨K,hK,T,hT⟩ := target_energy
  refine ⟨K,hK,T,?_⟩
  intro N hN d hd hsize a ha hca b R hR hpos H ε hε
  let E := H.filter fun m => ε*(R.card:ℝ) ≤
          ‖targetArc (Chen39OfficialMixedPrimeShifts.minor N d) d a (N/d) R m‖
  let V := K*((N/d:ℕ):ℝ)/Real.log N^4
  have hcard : (0:ℝ)<R.card := Nat.cast_pos.mpr (card_pos.mpr hpos)
  have hE : (E.card:ℝ)*(ε*(R.card:ℝ))^2 ≤ V^2*(R.card:ℝ) := calc
    _ = ∑ _m∈E,(ε*(R.card:ℝ))^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ m∈E,‖targetArc (Chen39OfficialMixedPrimeShifts.minor N d) d a (N/d) R m‖^2 :=
      sum_le_sum (fun _ hm => pow_le_pow_left₀ (by positivity) (mem_filter.mp hm).2 2)
    _ ≤ _ := hT N hN d hd hsize a ha hca R (hR.trans (filter_subset ..)) E
  change (E.card:ℝ) ≤ V^2/(ε^2*R.card)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right (a:=(R.card:ℝ)) _ hcard
  linarith only [hE]

/-- Only pairs with j+k=m appear in the complete target coefficient. -/
theorem full_coefficient (d a M : ℕ) (R : Finset ℕ) (m : ℕ) :
    targetArc Set.univ d a M R m =
      ∑ j∈range (M+1), ∑ k∈range (M+1),
        if j+k=m then (insideWeight d a j:ℂ)*rightCoefficient R k else 0 := by
  let term (j k : ℕ) (t : ℝ) :=
    ((insideWeight d a j:ℂ)*rightCoefficient R k)*phase (((j:ℝ)+k-m)*t)
  have hc (j k : ℕ) : Continuous (term j k) := by unfold term phase; fun_prop
  have he (t : ℝ) : phase (-(m:ℝ)*t)*((insideSum d a M t)*(rightSpectrum M R t)) =
      ∑ j∈range (M+1),∑ k∈range (M+1),term j k t := by
    unfold insideSum rightSpectrum GoldbachWindow.poly
    rw [sum_mul_sum]
    simp only [mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    dsimp only [term]
    rw [show ((j:ℝ)+k-m)*t = -(m:ℝ)*t+((j:ℝ)*t+(k:ℝ)*t) by ring,phase_add,phase_add]
    ring
  change Chen39ModFiveAP83.lagCoefficient
    (cross Set.univ (insideSum d a M) (fun t => conj (rightSpectrum M R t))) m = _
  rw [Chen39ModFiveAP83.lag_coefficient_integral]
  simp only [cross,Set.indicator_univ,starRingEnd_self_apply,Int.cast_natCast] 
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun j _ => (continuous_finsetSum _ (fun k _ => hc j k)).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hc j k).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro k _
  have h := GoldbachWindow.mode_integral ((j:ℤ)+k-m)
  simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast] at h
  dsimp only [term]
  rw [intervalIntegral.integral_const_mul,h]
  by_cases heq : j+k=m
  · have hz : (j:ℤ)+k-m = 0 := by omega
    simp [heq,hz]
  · have hz : (j:ℤ)+k-m ≠ 0 := by omega
    simp [heq,hz]

theorem endpoint_identity {d a b M j k m : ℕ} {R : Finset ℕ}
    (hR : R⊆stock d b M) (hk : k∈R) (hm : j+k=m) :
    (d*j+a)+(d*k+b)=d*m+a+b ∧ chen (d*k+b) ∧ chen (d*k+b+6) := by
  obtain ⟨_,hp,hp'⟩ := mem_filter.mp (hR hk)
  exact ⟨by rw [←hm]; ring,hp,hp'⟩

#print axioms full_coefficient
#print axioms exceptional_targets
#print axioms endpoint_identity

end
end Chen39FixedRightTargetArcs
