import Conjectures.Cuts.Task83b0918ec06adfbe3b67046d
import Chen39ProgressionMixedArc

/-! The Dec 2 project theorem, applied to the mixed minor-arc Fourier
coefficients of two real prime progressions, retaining their index shifts. -/
namespace Chen39OfficialMixedPrimeShifts

open Finset MeasureTheory InsideProgression Chen39ProgressionMixedArc
open scoped Classical
noncomputable section

def minor (N q : ℕ) : Set ℝ := (majorArcs ((Nat.log 2 (N+2))^12) (N/q))ᶜ

def shiftError (N q a b : ℕ) (h : ℤ) : ℂ :=
  lag (minor N q) (insideSum q a (N/q)) (insideSum q b (N/q)) h

private theorem cont (q a M : ℕ) : Continuous (insideSum q a M) := by
  unfold insideSum GoldbachWindow.poly GoldbachFourthMoment.phase
  fun_prop

private theorem second (N q b : ℕ) (hN : 2≤N) (hb : b<q) (hqN : q≤N) :
    (∫ t in (0:ℝ)..1, ‖insideSum q b (N/q) t‖^2) ≤
      ((N/q+1:ℕ):ℝ)*Real.log (2*N:ℕ)^2 := by
  have hEnd : q*(N/q)+b≤2*N := by have hh := Nat.mul_div_le N q; omega
  rw [show insideSum q b (N/q) = GoldbachWindow.poly (N/q+1)
      (fun k => (insideWeight q b k:ℂ)) from rfl,GoldbachWindow.parseval]
  apply le_trans _ (weight_sq_sum_le q b (N/q) N hN hEnd)
  apply le_of_eq
  exact sum_congr rfl (fun k _ => by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]; rfl)

theorem verified_shift_energy :
    ∃ K : ℝ, 0<K ∧ ∃ N₀ : ℕ, ∀ N≥N₀, ∀ q : ℕ, 3≤q → q≤N →
      (q:ℝ)*Real.log N^48 ≤ Real.sqrt N →
      ∀ a b : ℕ, a<q → a.Coprime q → b<q → ∀ H : Finset ℤ,
      ∑ h∈H,‖shiftError N q a b h‖^2 ≤ 8*K^2*((N/q:ℕ):ℝ)^3/Real.log N^6 := by
  obtain ⟨K,hK,T,hT⟩ := uniform_of_grh LFunction_eq_zero_re
  refine ⟨K,hK,max 2 T,?_⟩
  intro N hN q hq hqN hsize a b ha hcop hb H
  let M := N/q
  let L := Real.log N
  have hN₂ : 2≤N := by omega
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hM : 0<M := Nat.div_pos hqN (by omega)
  have hMr : (1:ℝ)≤M := by exact_mod_cast hM
  have hlog₂ := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast hN₂ : (2:ℝ)≤N)
  have hLog : Real.log (2*N:ℕ) ≤ 2*L := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    dsimp only [L]
    linarith
  have hsup := hT N (by omega) q hq hsize a ha hcop
  calc _ ≤ (K*(M:ℝ)/L^4)^2 * ∫ t in (0:ℝ)..1, ‖insideSum q b M t‖^2 :=
         mean_square (measurable_majorArcs _ _).compl (cont ..) (cont ..) hsup H
       _ ≤ (K*(M:ℝ)/L^4)^2*(((M+1:ℕ):ℝ)*Real.log (2*N:ℕ)^2) :=
         mul_le_mul_of_nonneg_left (second N q b hN₂ hb hqN) (sq_nonneg _)
       _ ≤ (K*(M:ℝ)/L^4)^2*((2*(M:ℝ))*(2*L)^2) := by
         apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
         apply mul_le_mul _ (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hLog 2) (sq_nonneg _) (by positivity)
         rw [Nat.cast_add,Nat.cast_one]
         linarith
       _ = _ := by
         change _ = 8*K^2*(M:ℝ)^3/L^6
         field_simp
         ring

theorem exceptional_shifts :
    ∃ K : ℝ, 0<K ∧ ∃ N₀ : ℕ, ∀ N≥N₀, ∀ q : ℕ, 3≤q → q≤N →
      (q:ℝ)*Real.log N^48 ≤ Real.sqrt N →
      ∀ a b : ℕ, a<q → a.Coprime q → b<q → ∀ (H : Finset ℤ) (η : ℝ), 0<η →
      (((H.filter fun h => η*((N/q:ℕ):ℝ) ≤ ‖shiftError N q a b h‖).card):ℝ) ≤
        8*K^2*((N/q:ℕ):ℝ)/(η^2*Real.log N^6) := by
  obtain ⟨K,hK,T,hE⟩ := verified_shift_energy
  refine ⟨K,hK,max 2 T,?_⟩
  intro N hN q hq hqN hsize a b ha hcop hb H η hη
  let M := N/q
  let L := Real.log N
  let E := H.filter fun h => η*(M:ℝ)≤‖shiftError N q a b h‖
  have hM : 0<(M:ℝ) := Nat.cast_pos.mpr (Nat.div_pos hqN (by omega))
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hs : (E.card:ℝ)*(η*(M:ℝ))^2 ≤ 8*K^2*(M:ℝ)^3/L^6 := calc
    _ = ∑ _h∈E,(η*(M:ℝ))^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ h∈E,‖shiftError N q a b h‖^2 :=
      sum_le_sum (fun _ h => pow_le_pow_left₀ (by positivity) (mem_filter.mp h).2 2)
    _ ≤ _ := hE N (by omega) q hq hqN hsize a b ha hcop hb E
  change (E.card:ℝ) ≤ 8*K^2*(M:ℝ)/(η^2*L^6)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right (a:=(M:ℝ)^2) _ (by positivity)
  have h' := (le_div_iff₀ (pow_pos hL 6)).mp hs
  nlinarith only [h']

#print axioms verified_shift_energy
#print axioms exceptional_shifts

end
end Chen39OfficialMixedPrimeShifts
