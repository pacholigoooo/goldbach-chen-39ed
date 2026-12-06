import HardTripleStart
import SharedLeftSpectrumData

namespace Chen39SharedLeftSpectrumExact

open Chen39SharedLeftRuns Chen39HardTripleStart Chen39SpectrumData
open private Chen39HardTripleStart.regular Chen39HardTripleStart.small from HardTripleStart

private def trial (n bound : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < (bound+1)^2) &&
    (List.range (bound-1)).all (fun i => decide (¬ i+2 ∣ n))

private theorem trial_sound {n bound : ℕ} (h : trial n bound = true) : n.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hn, hb⟩, hall⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
  intro m hm hs
  have bs := Nat.sqrt_lt'.mpr hb
  have htest := hall (m-2) (by omega)
  simpa only [show m-2+2 = m by omega] using htest

private def good (c : Certificate) : Bool :=
  decide (trial c.value c.bound = true ∧ trial c.g c.gBound = true ∧
    (c.f = 1 ∨ trial c.f c.fBound = true) ∧ c.value+2 = c.f*c.g)

private theorem good_sound {c : Certificate} (h : good c = true) : Chen c.value := by
  simp only [good, decide_eq_true_eq] at h
  obtain ⟨hc, hg, hf, he⟩ := h
  have hg' := trial_sound hg
  refine ⟨trial_sound hc, ?_⟩
  rw [he]
  rcases hf with hf | hf
  · rw [hf, one_mul, Nat.primeFactorsList_prime hg']
    simp
  · have hf' := trial_sound hf
    have len := (Nat.perm_primeFactorsList_mul hf'.ne_zero hg'.ne_zero).length_eq
    rw [Nat.primeFactorsList_prime hf', Nat.primeFactorsList_prime hg', List.length_append] at len
    simp only [List.length_cons, List.length_nil] at len
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem sheet_checked : sheet.all good = true := by decide

private def known (n : ℕ) : Bool := sheet.any (fun c => c.value == n)

private theorem known_sound {n : ℕ} (h : known n = true) : Chen n := by
  obtain ⟨c, hc, hn⟩ := List.any_eq_true.mp h
  have hc' := good_sound ((List.all_eq_true.mp sheet_checked) c hc)
  simpa only [beq_iff_eq.mp hn] using hc'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem starts_checked : ∀ j : Fin 5,
    (starts (j.val+1)).all (fun q => decide (q%6=5) &&
      (List.range (j.val+2)).all (fun i => known (q+6*i))) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem table_is_wheel : ∀ j : Fin 5, ∀ b : Fin 175,
    (starts (j.val+1)).any (fun q => q%1050 == 5+6*b.val) =
      (Chen39HardTripleStart.regular (5+6*b.val) (j.val+1) ||
        Chen39HardTripleStart.small (5+6*b.val) (j.val+1)) := by decide

def attainable (a k : ℕ) : Prop :=
  ∃ q, q%6=5 ∧ q%1050=a ∧ ∀ i ≤ k, Chen (q+6*i)

/-- For all possible rows and all lengths one through five, the genuine spectrum
    is exactly the verified finite witness sheet. -/
theorem exact_spectrum (j : Fin 5) (b : Fin 175) :
    attainable (5+6*b.val) (j.val+1) ↔
      (starts (j.val+1)).any (fun q => q%1050 == 5+6*b.val) = true := by
  constructor
  · rintro ⟨q, h6, hr, hq⟩
    rw [table_is_wheel]
    simpa only [hr] using right_projects h6 hq
  · intro h
    obtain ⟨q, hx, hr⟩ := List.any_eq_true.mp h
    have hcheck := (List.all_eq_true.mp (starts_checked j)) q hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcheck
    exact ⟨q, hcheck.1, beq_iff_eq.mp hr, fun i hi => known_sound (hcheck.2 i (by omega))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem attained_counts : (List.range 5).map (fun j =>
    ((List.range 175).filter (fun b => (starts (j+1)).any (fun q => q%1050 == 5+6*b))).length) =
      [60,31,14,1,0] := by decide

end Chen39SharedLeftSpectrumExact

#print axioms Chen39SharedLeftSpectrumExact.exact_spectrum
#print axioms Chen39SharedLeftSpectrumExact.attained_counts
