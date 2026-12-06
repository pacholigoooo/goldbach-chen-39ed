import Chen39TrueMassGap
import Chen39FilteredLowerTail

namespace Chen39PrimeDegreeCorrection

open Finset ArithmeticFunction Chen39FilteredEndpoint Chen39FilteredHyperbola
  Chen39HighPowerInventory Chen39HyperbolaWeights Chen39TrueMassGap Sol39Chen
open private Chen39FilteredEndpoint.cmono from Chen39FilteredEndpoint
open private Chen39FilteredHyperbola.triple_mono Chen39FilteredHyperbola.term_off from Chen39FilteredHyperbola
open private Chen39HyperbolaWeights.chenLog_nonneg from Chen39HyperbolaWeights
open scoped Classical
noncomputable section

private theorem removed_mono {r s t : ℕ} (hrs : r ≤ s) (h : removed r t) : removed s t := by
  obtain ⟨e,he,b,hb,ht⟩ := h
  exact ⟨e,mem_Ico.mpr ⟨(mem_Ico.mp he).1,((mem_Ico.mp he).2).trans_le hrs⟩,b,hb,ht⟩

private theorem filtered_mono {r s : ℕ} (hrs : r ≤ s) (t : ℕ) : filtered s t ≤ filtered r t := by
  by_cases hr : removed r t
  · simp [filtered,hr,removed_mono hrs hr]
  · by_cases hs : removed s t <;> simp [filtered,hr,hs,vonMangoldt_nonneg]

private theorem composite_unchanged {r : ℕ} (hr : 2 ≤ r) (hcomp : ¬r.Prime) (t : ℕ) :
    filtered (r+1) t=filtered r t := by
  have hiff : removed (r+1) t ↔ removed r t := by
    refine ⟨?_,removed_mono (by omega)⟩
    rintro ⟨e,he,b,hb,ht⟩
    have hdeg := mem_Ico.mp he
    by_cases hlt : e<r
    · exact ⟨e,mem_Ico.mpr ⟨hdeg.1,hlt⟩,b,hb,ht⟩
    have heq : e=r := by omega
    subst e
    obtain ⟨j,hjr,hj,hjr'⟩ := Nat.exists_dvd_of_not_prime2 hr hcomp
    have hk : 0<r/j := Nat.div_pos (by omega) (by omega)
    have hsplit : (b^(r/j))^j=t := by rw [←pow_mul,Nat.div_mul_cancel hjr,ht]
    exact ⟨j,mem_Ico.mpr ⟨hj,hjr'⟩,b^(r/j),mem_Icc.mpr
      ⟨(mem_Icc.mp hb).1.trans (Nat.le_pow hk),hsplit ▸ Nat.le_pow (by omega : 0<j)⟩,hsplit⟩
  simp only [filtered,hiff]

def correction (e n : ℕ) : ℝ :=
  tripleMass (filtered e) n-tripleMass (filtered (e+1)) n

theorem correction_nonneg (e n : ℕ) : 0 ≤ correction e n := by
  apply sub_nonneg.mpr
  apply sum_le_sum
  intro q _
  have h (a) := Chen39FilteredEndpoint.cmono (filtered_nonneg (e+1)) (filtered_nonneg e)
    (filtered_mono (r:=e) (s:=e+1) (by omega)) a
  have hn := Chen39HyperbolaWeights.chenLog_nonneg (filtered_nonneg (e+1))
  exact Chen39FilteredHyperbola.triple_mono (hn _) (hn _) (hn _) (h _) (h _) (h _)

theorem correction_of_composite {e : ℕ} (he : 2 ≤ e) (hp : ¬e.Prime) (n : ℕ) :
    correction e n=0 := by
  simp [correction,funext (composite_unchanged he hp)]

/-- Every factor in these three contributions is evaluated at the same q. -/
theorem correction_three_terms (e n : ℕ) :
    let F := chenLog (filtered e)
    let G := chenLog (filtered (e+1))
    correction e n=∑ q ∈ Ioo 0 n, ((F (n-q)-G (n-q))*F q*F (q+6)
      + G (n-q)*(F q-G q)*F (q+6)+G (n-q)*G q*(F (q+6)-G (q+6))) := by
  unfold correction tripleMass
  rw [←sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

private theorem initially (t : ℕ) : filtered 2 t=vonMangoldt t := by
  have hn : ¬removed 2 t := by rintro ⟨e,he,_⟩; simp at he
  simp [filtered,hn]

private theorem last_mass (n : ℕ) : tripleMass (filtered (Nat.log 2 (n+8)+2)) n=tripleMass primeLog n := by
  let B := n+8
  let r := Nat.log 2 B+2
  have hempty : sites B r=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨e,he,_⟩ := mem_biUnion.mp ha
    obtain ⟨hk,hh⟩ := mem_filter.mp he
    have hu := mem_range.mp hk
    dsimp only [r] at hh
    omega
  apply sum_congr rfl
  intro q hq
  apply Chen39FilteredHyperbola.term_off hq
  change q ∉ trouble n B r
  simp [trouble,hempty]

def paid (k n : ℕ) : ℝ :=
  ∑ i ∈ (range k).filter (fun i => (i+2).Prime), correction (i+2) n

theorem partial_mass (k n : ℕ) :
    tripleMass vonMangoldt n-paid k n=tripleMass (filtered (k+2)) n := by
  have hfull : paid k n=∑ i∈range k,correction (i+2) n := by
    rw [paid,sum_filter]
    exact sum_congr rfl fun i _ => by
      by_cases hp : (i+2).Prime
      · simp [hp]
      · simp [hp,correction_of_composite (by omega) hp]
  rw [hfull]
  clear hfull
  induction k with
  | zero => simp [funext initially]
  | succ k ih =>
    rw [sum_range_succ,←sub_sub,ih]
    change tripleMass (filtered (k+2)) n -
      (tripleMass (filtered (k+2)) n-tripleMass (filtered (k+2+1)) n) =
      tripleMass (filtered (k+2+1)) n
    ring

theorem exact_mass (n : ℕ) :
    tripleMass vonMangoldt n-paid (Nat.log 2 (n+8)) n=tripleMass primeLog n :=
  (partial_mass _ n).trans (last_mass n)

theorem original_iff {n : ℕ} (hn : 4 ≤ n) :
    HasRepresentation n ↔
      gap n ≤ tripleMass vonMangoldt n-paid (Nat.log 2 (n+8)) n := by
  rw [exact_mass,representation_iff_gap hn]

theorem unpaid_bound (k n : ℕ) :
    0 ≤ paid (Nat.log 2 (n+8)) n-paid k n ∧
    paid (Nat.log 2 (n+8)) n-paid k n ≤ threshold k n := by
  have he := exact_mass n
  have hk := partial_mass k n
  obtain ⟨h₁,h₂⟩ := Chen39FilteredHyperbola.triple_mass_error k n
  constructor <;> linarith only [he,hk,h₁,h₂]

def lowNet (X : ℕ) : Finset ℕ :=
  (Icc (X+X/2+1) (2*X)).filter fun n => n%6=4 ∧
    tripleMass vonMangoldt n-paid (Nat.log 2 (n+8)) n < gap n

theorem failure_set_eq (X : ℕ) (hX : 4 ≤ X) :
    ((Icc (X+X/2+1) (2*X)).filter fun n => n%6=4 ∧ ¬HasRepresentation n)=lowNet X := by
  ext n
  simp only [lowNet,mem_filter]
  by_cases hw : n ∈ Icc (X+X/2+1) (2*X)
  · have hl := (mem_Icc.mp hw).1
    simp only [original_iff (show 4≤n by omega),not_le]
  · simp [hw]

def NetLowerTail : Prop :=
  ∃ δ C : ℝ, 0<δ ∧ δ<1 ∧ 0<C ∧ ∃ T : ℕ, ∀ X ≥ T,
    ((lowNet X).card:ℝ) ≤ C*(X:ℝ)^(1-δ)

theorem frozen_iff_net_lower_tail : FrozenRightBound ↔ NetLowerTail := by
  constructor
  · rintro ⟨δ,C,hd,hd',hC,T,h⟩
    refine ⟨δ,C,hd,hd',hC,max T 4,fun X hX => ?_⟩
    rw [←failure_set_eq X (by omega)]
    exact h X (by omega)
  · rintro ⟨δ,C,hd,hd',hC,T,h⟩
    refine ⟨δ,C,hd,hd',hC,max T 4,fun X hX => ?_⟩
    exact (failure_set_eq X (by omega)) ▸ h X (by omega)

#print axioms correction_three_terms
#print axioms original_iff
#print axioms unpaid_bound
#print axioms frozen_iff_net_lower_tail

end
end Chen39PrimeDegreeCorrection
