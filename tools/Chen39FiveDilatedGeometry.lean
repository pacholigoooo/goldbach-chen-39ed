import Chen39FiveNormalized

/-! The physical fixed-five branch with an unscaled right prime. -/
namespace Chen39FiveDilatedGeometry

open Finset Chen39FiveNormalized
open scoped Classical

def rightAt (s v : ℕ) : ℕ := s-5*v

def wheelOk (s v : ℕ) : Prop :=
  let q₇ := (s%7+7-(5*(v%7))%7)%7
  v%6=5 ∧ v%5 ≠ 0 ∧ v%5 ≠ 3 ∧ 1 ≤ v%7 ∧ v%7 ≤ 4 ∧ 2 ≤ q₇ ∧ q₇ ≤ 4

instance (s v : ℕ) : Decidable (wheelOk s v) := by unfold wheelOk; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem wheel_lookup : ∀ s : Fin 7, ∃ k : Fin 35, wheelOk s.1 (5+6*k.1) := by decide

theorem exists_wheel_row (s : ℕ) : ∃ a < 210, wheelOk s a := by
  obtain ⟨k,hk⟩ := wheel_lookup ⟨s%7,Nat.mod_lt _ (by decide)⟩
  refine ⟨5+6*k.1,by have := k.isLt; omega,?_⟩
  change wheelOk (s%7) _ at hk
  simpa only [wheelOk,Nat.mod_mod] using hk

theorem wheel_periodic {s a v : ℕ} (ha : wheelOk s a) (hv : v ≡ a [MOD 210]) : wheelOk s v := by
  have q₆ : v%6=a%6 := hv.of_dvd (by decide : 6 ∣ 210)
  have q₅ : v%5=a%5 := hv.of_dvd (by decide : 5 ∣ 210)
  have q₇ : v%7=a%7 := hv.of_dvd (by decide : 7 ∣ 210)
  simpa only [wheelOk,q₆,q₅,q₇] using ha

theorem branch_residue {s v : ℕ} (hs : s%30=6) (hv : 5*v ≤ s) (hw : wheelOk s v) :
    rightAt s v %30 = 11 ∧ restored v %30 = 23 ∧ rightAt s v + restored v +2=s := by
  have hV := hw.1
  unfold rightAt restored
  omega

set_option maxHeartbeats 1500000 in
theorem wheel_units {s v p : ℕ} (hs : s%30=6) (hv : 5*v ≤ s) (hw : wheelOk s v)
    (hp : p.Prime) (hp7 : p ≤ 7) :
    let q := rightAt s v
    ¬ p∣v ∧ ¬ p∣v+2 ∧ ¬ p∣restored v ∧ ¬ p∣q ∧ ¬ p∣q+2 ∧ ¬ p∣q+6 ∧ ¬ p∣q+8 := by
  let q := rightAt s v
  obtain ⟨hQ,hP,_⟩ := branch_residue hs hv hw
  obtain ⟨hv₆,hv₅,hv₅',hv₇,hv₇',hq₇,hq₇'⟩ := hw
  change q%30=11 at hQ
  have hqMod : q%7=(s%7+7-(5*(v%7))%7)%7 := by
    unfold q rightAt
    omega
  rw [← hqMod] at hq₇ hq₇'
  have hV : 5 ≤ v := by omega
  have hp₂ := hp.two_le
  have hCase : p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 := by omega
  clear hqMod hv hs hp₂ hp7
  change ¬ p∣v ∧ ¬ p∣v+2 ∧ ¬ p∣restored v ∧ ¬ p∣q ∧ ¬ p∣q+2 ∧ ¬ p∣q+6 ∧ ¬ p∣q+8
  clear_value q
  rcases hCase with h₂ | h₃ | h₄ | h₅ | h₆ | h₇ <;> subst p
  · clear hv₅ hv₅' hv₇ hv₇' hq₇ hq₇' hp
    simp only [Nat.dvd_iff_mod_eq_zero]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · clear hv₅ hv₅' hv₇ hv₇' hq₇ hq₇' hp
    simp only [Nat.dvd_iff_mod_eq_zero]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · exact ((by decide : ¬ Nat.Prime 4) hp).elim
  · clear hv₆ hv₇ hv₇' hq₇ hq₇' hp
    simp only [Nat.dvd_iff_mod_eq_zero]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · exact ((by decide : ¬ Nat.Prime 6) hp).elim
  · clear hv₆ hv₅ hv₅' hQ hP hp
    simp only [restored,Nat.dvd_iff_mod_eq_zero]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem normalized_box {X T : ℕ} (hX : 480 ≤ X) (hLo : X+X/2<T) (hHi : T ≤ 2*X) (hT : T%30=4) :
    let N := (3*X/5)/5
    let s := T+2
    5*(5*N) ≤ 2*s ∧ 2*s ≤ 7*(5*N) ∧ s%30=6 := by
  dsimp only
  omega

theorem physical_row {N s a : ℕ} (hN : 1000 ≤ N) (ha : a<210)
    (hLo : 5*(5*N) ≤ 2*s) (hHi : 2*s ≤ 7*(5*N)) :
    ∃ start, start ≡ a [MOD 210] ∧ ∀ v ∈ Icc start (start+210*(N/840)),
      v ∈ Ioc N (2*N) ∧ rightAt s v ∈ Ioc (5*N) (2*(5*N)) := by
  let lo := max (N+1) ((s-10*N+4)/5)
  let hi := min (2*N) ((s-5*N-1)/5)
  let start := lo+((a+210-lo%210)%210)
  have hs : lo ≤ start ∧ start < lo+210 := by dsimp only [start]; omega
  have hLen : N ≤ 2*(hi-lo)+4 := by dsimp only [hi,lo]; omega
  have hEnd : start+210*(N/840) ≤ hi := by omega
  have hMod : start ≡ a [MOD 210] := by unfold Nat.ModEq start; omega
  refine ⟨start,hMod,?_⟩
  intro v hv
  obtain ⟨hvLo,hvHi⟩ := mem_Icc.mp hv
  have hvL := hs.1.trans hvLo
  have hvU := hvHi.trans hEnd
  dsimp only [lo,hi] at hvL hvU
  simp only [rightAt,mem_Ioc]
  omega

theorem right_residue {s a v : ℕ} (ha : a<210) (hv : 5*v ≤ s) (he : v%210=a) :
    rightAt s v %1050=(s+1050-5*a)%1050 ∧ (5*v)%1050=5*a := by
  unfold rightAt
  omega

/-- At most four small right indices and the first normalized left index may
fall below the original truncated physical window. -/
theorem boundary_card_le_five (A : Finset ℕ) (M₀ s : ℕ)
    (hA : ∀ v∈A, rightAt s v ∈ Ioc (5*(M₀/5)) (2*(5*(M₀/5)))) :
    (A.filter (fun v => v=M₀/5+1 ∨ rightAt s v ≤ M₀)).card ≤ 5 := by
  let B := A.filter (fun v => rightAt s v ≤ M₀)
  have hB : B.card ≤ 4 := by
    have h := card_le_card_of_injOn (rightAt s) (s := B) (t := Ioc (5*(M₀/5)) M₀) (by
      intro v hv
      obtain ⟨hV,hQ⟩ := mem_filter.mp hv
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hA v hV)).1,hQ⟩) (by
      intro v hv w hw he
      have hL := (mem_Ioc.mp (hA v (mem_filter.mp hv).1)).1
      have hR := (mem_Ioc.mp (hA w (mem_filter.mp hw).1)).1
      unfold rightAt at he hL hR
      omega)
    have hCard : (Ioc (5*(M₀/5)) M₀).card ≤ 4 := by rw [Nat.card_Ioc]; omega
    exact h.trans hCard
  have hSub : A.filter (fun v => v=M₀/5+1 ∨ rightAt s v ≤ M₀) ⊆ {M₀/5+1} ∪ B := by
    intro v hv
    obtain ⟨hv,hEq|hLt⟩ := mem_filter.mp hv
    · exact mem_union_left B (mem_singleton.mpr hEq)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,hLt⟩)
  have h := (card_le_card hSub).trans (card_union_le {M₀/5+1} B)
  simp only [card_singleton] at h
  omega

/-- The right quotient is `(q-1)/5`, while the actual prime remains `5*u+1`. -/
def targetIndex (T : ℕ) : ℕ := (T+1)/5

def rightValue (u : ℕ) : ℕ := 5*u+1

theorem quotient_box {X T : ℕ} (hX : 480 ≤ X) (hLo : X+X/2<T) (hHi : T ≤ 2*X) (hT : T%30=4) :
    let N := (3*X/5)/5
    let S := targetIndex T
    5*N ≤ 2*S ∧ 2*S ≤ 7*N ∧ S%6=1 ∧ 5*S+1=T+2 := by
  unfold targetIndex
  dsimp only
  omega

theorem right_value_eq {S v : ℕ} (hv : v ≤ S) : rightValue (S-v) = rightAt (5*S+1) v := by
  unfold rightValue rightAt
  omega

theorem restored_sum {T u v : ℕ} (hT : T%30=4) (hv : 0<v) (hSum : u+v=targetIndex T) :
    restored v+rightValue u=T ∧ restored v+2=5*v := by
  unfold targetIndex at hSum
  unfold restored rightValue
  omega

theorem right_value_mem_original {M₀ u : ℕ} (hu : u ∈ Ioc (M₀/5) (2*(M₀/5)))
    (hNot : u ≠ 2*(M₀/5)) : rightValue u ∈ Ioc M₀ (2*M₀) := by
  obtain ⟨hL,hU⟩ := mem_Ioc.mp hu
  apply mem_Ioc.mpr
  unfold rightValue
  omega

theorem quotient_boundary_card_le_two (A : Finset ℕ) (S N : ℕ) (hA : ∀ v∈A,v ≤ S) :
    (A.filter (fun v => v=N+1 ∨ S-v=2*N)).card ≤ 2 := by
  calc
    _ ≤ ({N+1,S-(2*N)} : Finset ℕ).card := by
      apply card_le_card
      intro v hv
      obtain ⟨hv,hq|hq⟩ := mem_filter.mp hv
      · simp only [hq,mem_insert,true_or]
      · have hh := hA v hv
        have he : v=S-2*N := by omega
        simp only [he,mem_insert,mem_singleton,or_true]
    _ ≤ 2 := by
      exact (Finset.card_insert_le _ _).trans (by simp)

#print axioms wheel_units
#print axioms normalized_box
#print axioms physical_row
#print axioms right_residue
#print axioms boundary_card_le_five
#print axioms quotient_box
#print axioms quotient_boundary_card_le_two

end Chen39FiveDilatedGeometry
