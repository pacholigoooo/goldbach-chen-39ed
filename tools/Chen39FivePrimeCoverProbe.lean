import ChenTwoPrimeCover
set_option autoImplicit false
namespace Chen39FivePrimeCoverProbe
open ChenTwoPrimeCover (Avoids)
open scoped Classical
private def half (parity : ℕ) (xs : List ℕ) : List ℕ :=
  (xs.filter fun x => x%2==parity).map (·/2)

private def histogramOK (cap : ℕ) : ℕ → List ℕ → Bool
  | 0, xs => decide (xs.length≤cap)
  | fuel+1, xs =>
    if xs.length≤cap then true else
      histogramOK cap fuel (half 0 xs) && histogramOK cap fuel (half 1 xs)

private theorem count_half (xs : List ℕ) (r : ℕ) :
    (half (r%2) xs).countP (·==r/2)=xs.countP (·==r) := by
  rw [half,List.countP_map,List.countP_filter]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply,Bool.and_eq_true,beq_iff_eq]
  omega

private theorem histogram_sound {cap fuel : ℕ} {xs : List ℕ}
    (h : histogramOK cap fuel xs=true) (r : ℕ) : xs.countP (·==r)≤cap := by
  induction fuel generalizing xs r with
  | zero =>
    exact List.countP_le_length.trans (of_decide_eq_true h)
  | succ f ih =>
    by_cases hs : xs.length≤cap
    · exact List.countP_le_length.trans hs
    have hBoth := Bool.and_eq_true.mp (show
      (histogramOK cap f (half 0 xs) && histogramOK cap f (half 1 xs))=true from by
        simpa only [histogramOK,ite_eq_right hs] using h)
    rw [←count_half xs r]
    have hr : r%2=0 ∨ r%2=1 := by omega
    rcases hr with h₀|h₁
    · rw [h₀]
      exact ih hBoth.1 _
    · rw [h₁]
      exact ih hBoth.2 _

private def residues (p : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap fun q => [q%p,(q+p-2)%p]

private theorem shifted_residue {p q n : ℕ} (hp : 2≤p) :
    (q+p-2)%p=n%p ↔ q%p=(n+2)%p := by
  change q+p-2 ≡ n [MOD p] ↔ q ≡ n+2 [MOD p]
  have he : q+p-2+2=q+p := by omega
  have hh : q+p ≡ q [MOD p] := by simp [Nat.ModEq]
  constructor
  · intro h
    have ht := h.add_right 2
    rw [he] at ht
    exact hh.symm.trans ht
  · intro h
    apply Nat.ModEq.add_right_cancel' 2
    rw [he]
    exact hh.trans h

private theorem residue_count {p : ℕ} (hp : 11≤p) (n : ℕ) (xs : List ℕ) :
    (residues p xs).countP (·==n%p) =
      xs.countP (fun q => decide (¬Avoids n p q)) := by
  have hNe : n%p≠(n+2)%p := by
    intro h
    have hd : p∣(n+2)-n := (Nat.modEq_iff_dvd' (show n≤n+2 by omega)).mp h
    rw [show n+2-n=2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [residues,List.flatMap_cons,List.countP_append,List.countP_cons,List.countP_singleton]
    change _ + (residues p xs).countP (·==n%p)=_
    rw [ih,List.countP_cons]
    simp only [beq_iff_eq,decide_eq_true_eq,shifted_residue (show 2≤p by omega),Avoids]
    by_cases h₀ : q%p=n%p <;> by_cases h₂ : q%p=(n+2)%p
    · exact (hNe (h₀.symm.trans h₂)).elim
    · simp [h₀,h₂,Nat.add_comm]
    · simp [h₀,h₂,Nat.add_comm]
    · simp [h₀,h₂]

end Chen39FivePrimeCoverProbe
