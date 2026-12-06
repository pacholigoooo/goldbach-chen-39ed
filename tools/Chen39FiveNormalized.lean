import Chen39CofactorPrimeSieve

/-! The factor-five normalization of the genuine second residue branch. -/
namespace Chen39FiveNormalized

open Finset Chen39CofactorPrimeSieve

def normalizedTarget (T : ℕ) : ℕ := (T + 4) / 5

def restored (a : ℕ) : ℕ := 5 * a - 2

/-- Conditions on the two small odd primes other than 3, including the
    two extra shifts needed if both normalized variables are true Chen. -/
def wheelOk (s v : ℕ) : Prop :=
  let u₅ := (s % 5 + 5 - v % 5) % 5
  let u₇ := (s % 7 + 7 - v % 7) % 7
  let v₇ := v % 7
  v % 6 = 5 ∧ v % 5 ≠ 0 ∧ v % 5 ≠ 3 ∧ u₅ ≠ 0 ∧ u₅ ≠ 3 ∧
    v₇ ≠ 0 ∧ (v₇ + 2) % 7 ≠ 0 ∧ (5 * v₇ + 5) % 7 ≠ 0 ∧
    u₇ ≠ 0 ∧ (u₇ + 2) % 7 ≠ 0 ∧ (5 * u₇ + 5) % 7 ≠ 0 ∧
    (5 * u₇ + 4) % 7 ≠ 0 ∧ (5 * u₇ + 6) % 7 ≠ 0

instance (s v : ℕ) : Decidable (wheelOk s v) := by
  unfold wheelOk
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem wheel_lookup : ∀ s : Fin 35, ∃ k : Fin 35, wheelOk s.1 (5 + 6*k.1) := by
  decide

/-- The bounded wheel can be chosen for every target, independently of
    the large primes and without deleting any target residue. -/
theorem exists_wheel_row (s : ℕ) : ∃ b < 210, wheelOk s b := by
  obtain ⟨k,hk⟩ := wheel_lookup ⟨s % 35,Nat.mod_lt _ (by decide)⟩
  have h : 5 + 6*k.1 < 210 := by have := k.isLt; omega
  change wheelOk (s % 35) _ at hk
  unfold wheelOk at hk ⊢
  simp only [Nat.mod_mod_of_dvd s (by decide : 5 ∣ 35),
    Nat.mod_mod_of_dvd s (by decide : 7 ∣ 35)] at hk
  exact ⟨_,h,hk⟩

theorem wheel_periodic {s v b : ℕ} (hb : wheelOk s b) (hv : v ≡ b [MOD 210]) :
    wheelOk s v := by
  have h₆ : v % 6 = b % 6 := hv.of_dvd (by decide : 6 ∣ 210)
  have h₅ : v % 5 = b % 5 := hv.of_dvd (by decide : 5 ∣ 210)
  have h₇ : v % 7 = b % 7 := hv.of_dvd (by decide : 7 ∣ 210)
  simpa only [wheelOk,h₆,h₅,h₇] using hb

set_option maxHeartbeats 2000000 in
theorem wheel_units {s v ell : ℕ} (hs : s % 6 = 4) (hv : v ≤ s) (h : wheelOk s v)
    (hp : ell.Prime) (hEll : ell ≤ 7) :
    let u := s - v
    ¬ ell ∣ v ∧ ¬ ell ∣ v+2 ∧ ¬ ell ∣ restored v ∧
      ¬ ell ∣ u ∧ ¬ ell ∣ u+2 ∧ ¬ ell ∣ restored u ∧
      ¬ ell ∣ 5*u+4 ∧ ¬ ell ∣ 5*u+6 := by
  let u := s-v
  have hp₂ := hp.two_le
  change ¬ ell ∣ v ∧ ¬ ell ∣ v+2 ∧ ¬ ell ∣ restored v ∧
      ¬ ell ∣ u ∧ ¬ ell ∣ u+2 ∧ ¬ ell ∣ restored u ∧
      ¬ ell ∣ 5*u+4 ∧ ¬ ell ∣ 5*u+6
  obtain ⟨hv₆,hv₅,hv₅',hu₅,hu₅',hv₇,hv₇₂,hv₇p,hu₇,hu₇₂,hu₇p,hu₇₄,hu₇₆⟩ := h
  have hu₆ : u % 6 = 5 := by dsimp only [u]; omega
  have hv₀ : 5 ≤ v := by omega
  have hu₀ : 5 ≤ u := by omega
  have huM₅ : u % 5 = (s % 5 + 5 - v % 5) % 5 := by dsimp only [u]; omega
  have huM₇ : u % 7 = (s % 7 + 7 - v % 7) % 7 := by dsimp only [u]; omega
  rw [← huM₅] at hu₅ hu₅'
  rw [← huM₇] at hu₇ hu₇₂ hu₇p hu₇₄ hu₇₆
  have hCases : ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 := by omega
  clear huM₅ huM₇ hs hv hp₂ hEll
  clear_value u
  rcases hCases with h₂ | h₃ | h₄ | h₅ | h₆ | h₇ <;> subst ell
  · clear hv₅ hv₅' hu₅ hu₅' hv₇ hv₇₂ hv₇p hu₇ hu₇₂ hu₇p hu₇₄ hu₇₆ hp
    simp only [restored, Nat.dvd_iff_mod_eq_zero]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · clear hv₅ hv₅' hu₅ hu₅' hv₇ hv₇₂ hv₇p hu₇ hu₇₂ hu₇p hu₇₄ hu₇₆ hp
    simp only [restored, Nat.dvd_iff_mod_eq_zero]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
  · clear hv₆ hu₆ hv₇ hv₇₂ hv₇p hu₇ hu₇₂ hu₇p hu₇₄ hu₇₆ hp
    simp only [restored, Nat.dvd_iff_mod_eq_zero]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · exact False.elim ((by decide : ¬ Nat.Prime 6) hp)
  · clear hv₆ hu₆ hv₅ hv₅' hu₅ hu₅' hp
    simp only [restored, Nat.dvd_iff_mod_eq_zero]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem normalizedTarget_mod_six {T : ℕ} (hT : T % 30 = 16) :
    normalizedTarget T % 6 = 4 := by unfold normalizedTarget; omega

/-- The canonical two-Chen box at the normalized scale covers the original
    target window, including the exact lower endpoint. -/
theorem normalized_box {X T : ℕ} (hX : 480 ≤ X) (hL : X + X / 2 < T) (hU : T ≤ 2*X)
    (hT : T % 30 = 16) :
    let N := (3*X/5)/5
    let s := normalizedTarget T
    s ∈ range (4*N+1) ∧ 5*(2*N) ≤ 4*s ∧ 4*s ≤ 7*(2*N) ∧ s % 6 = 4 := by
  refine ⟨mem_range.mpr ?_,?_,?_,normalizedTarget_mod_six hT⟩ <;>
    unfold normalizedTarget <;> omega

theorem restored_mem_block {N₀ v : ℕ} (hv : v ∈ Ioc (N₀/5) (2*(N₀/5)))
    (hBoundary : v ≠ N₀/5+1) : restored v ∈ Ioc N₀ (2*N₀) := by
  obtain ⟨hvL,hvH⟩ := mem_Ioc.mp hv
  apply mem_Ioc.mpr
  unfold restored
  omega

theorem restored_add_target {T u v : ℕ} (hT : T % 30 = 16)
    (hu : 0 < u) (hv : 0 < v) (hSum : u+v=normalizedTarget T) :
    restored v + restored u = T ∧ restored v + 2 = 5*v ∧ restored u + 2 = 5*u := by
  unfold normalizedTarget at hSum
  unfold restored
  omega

theorem boundary_card_le_two (A : Finset ℕ) (s N : ℕ) (hA : ∀ v ∈ A, v ≤ s) :
    (A.filter (fun v => v = N+1 ∨ s-v = N+1)).card ≤ 2 := by
  calc
    _ ≤ ({N+1,s-(N+1)} : Finset ℕ).card := by
      apply card_le_card
      intro v hv
      obtain ⟨hV,h⟩ := mem_filter.mp hv
      rcases h with h | h
      · exact mem_insert.mpr (Or.inl h)
      · have he : v = s-(N+1) := by have := hA v hV; omega
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr he))
    _ ≤ 2 := (card_insert_le _ _).trans (by norm_num)

/-- Both physical summands use the original window, with exact natural
    subtraction and both forced factors of five. -/
theorem physical_row {X T v : ℕ} (hX : 480 ≤ X) (hL : X + X / 2 < T) (hU : T ≤ 2*X)
    (hT : T % 30 = 16) (hv : v ∈ cofactorWindow X) :
    let s := normalizedTarget T
    let u := s-v
    let p := restored v
    let q := restored u
    v ≤ s ∧ 1 < u ∧ 1 < v ∧ p+q=T ∧ p+2=5*v ∧ q+2=5*u ∧
      p ∈ Ioc (3*X/5) (2*(3*X/5)) ∧ q ∈ Ioc (3*X/5) (2*(3*X/5)) := by
  obtain ⟨hvL,hvU⟩ := mem_Ioc.mp hv
  dsimp only [normalizedTarget,restored]
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,mem_Ioc.mpr ?_,mem_Ioc.mpr ?_⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩

#print axioms exists_wheel_row
#print axioms wheel_units
#print axioms normalized_box
#print axioms restored_mem_block
#print axioms restored_add_target
#print axioms boundary_card_le_two
#print axioms physical_row

end Chen39FiveNormalized
