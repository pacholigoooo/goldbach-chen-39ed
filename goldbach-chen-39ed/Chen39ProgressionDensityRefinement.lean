import Chen39OfficialMixedPrimeShifts

namespace Chen39ProgressionDensityRefinement

open Finset ArithmeticFunction InsideProgression Chen39ProgressionMixedArc Chen39OfficialMixedPrimeShifts
open scoped Classical
noncomputable section

private theorem ap_second {N q b : ℕ} (hq : 0<q) (hb : b<q) (hqN : q≤N) :
    (∫ t in (0:ℝ)..1, ‖insideSum q b (N/q) t‖^2) ≤ Real.log (2*N:ℕ) *
      ∑ m∈(range (2*N+1)).filter (fun m => m%q=b%q),vonMangoldt m := by
  let I := range (N/q+1)
  let G := fun k => q*k+b
  have hbound (k : ℕ) (hk : k∈I) : G k≤2*N := by
    have h₀ : k≤N/q := by have := mem_range.mp hk; omega
    have hh := (Nat.mul_le_mul_left q h₀).trans (Nat.mul_div_le N q)
    dsimp [G]
    omega
  have hinj : Function.Injective G := fun _ _ e => Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel e)
  have hs : I.image G ⊆ (range (2*N+1)).filter (fun m => m%q=b%q) := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hbound _ hk)),by simp [G,Nat.add_mod]⟩
  rw [show insideSum q b (N/q)=GoldbachWindow.poly (N/q+1)
      (fun k => (insideWeight q b k:ℂ)) from rfl,GoldbachWindow.parseval]
  calc _ ≤ ∑ k∈I,Real.log (2*N:ℕ)*vonMangoldt (G k) := by
         apply sum_le_sum
         intro k hk
         rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
         change (if (G k).Prime then Real.log (G k) else 0)^2 ≤ _
         by_cases hp : (G k).Prime
         · rw [ite_eq_left hp,vonMangoldt_apply_prime hp,pow_two]
           exact mul_le_mul_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
             (Nat.cast_le.mpr (hbound k hk))) (Real.log_natCast_nonneg _)
         · simpa [hp] using mul_nonneg (Real.log_natCast_nonneg (2*N)) (vonMangoldt_nonneg (n:=G k))
       _ = Real.log (2*N:ℕ) * ∑ m ∈ I.image G,vonMangoldt m := by
         rw [←mul_sum,sum_image (fun _ _ _ _ he => hinj he)]
       _ ≤ _ := mul_le_mul_of_nonneg_left
         (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg))
         (Real.log_natCast_nonneg _)

private theorem density_budget {N q : ℕ} (hN : 16≤N) (hq : 0<q) (hqN : q≤N)
    (hsize : (q:ℝ)*Real.log N^48 ≤ Real.sqrt N) {C : ℝ} (hC : 0<C) :
    (2*N:ℕ)/((q.totient:ℕ):ℝ)+C*Real.sqrt (2*N:ℕ)*Real.log (2*(q:ℝ)*(2*N:ℕ))^2 ≤
      (4+64*C)*((N/q:ℕ):ℝ)*((q:ℝ)/q.totient) := by
  let L := Real.log N
  let M := N/q
  have hN₂ : (2:ℝ)≤N := by exact_mod_cast (show 2≤N by omega)
  have hNP : (0:ℝ)<N := by linarith
  have hqP : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hqT : (0:ℝ)<q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hqle : (q.totient:ℝ)≤q := Nat.cast_le.mpr (Nat.totient_le q)
  have hL : 1≤L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (show (2:ℝ)^4≤N by exact_mod_cast hN)
    rw [Real.log_pow] at h
    dsimp [L]
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_gt_d9]
  have hM : 1≤M := Nat.div_pos hqN hq
  have hNM : N ≤ 2*q*M := by
    have hqM : q≤q*M := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hM
    calc N = q*M + N%q := (Nat.div_add_mod N q).symm
         _ ≤ q*M + q*M := Nat.add_le_add_left ((Nat.mod_lt N hq).le.trans hqM) _
         _ = _ := by ring
  have hNM' : (N:ℝ)≤2*q*M := by exact_mod_cast hNM
  have hlog : Real.log (2*(q:ℝ)*(2*N:ℕ)) ≤ 4*L := by
    have hqR : (q:ℝ)≤N := Nat.cast_le.mpr hqN
    have hsq : (4:ℝ)≤(N:ℝ)^2 := by nlinarith [sq_nonneg ((N:ℝ)-2)]
    have hfour := mul_le_mul_of_nonneg_right hsq (sq_nonneg (N:ℝ))
    push_cast
    calc _ ≤ Real.log ((N:ℝ)^4) := Real.log_le_log (by positivity) (by
           calc 2*(q:ℝ)*(2*N) ≤ 2*(N:ℝ)*(2*N) := by gcongr
                _ ≤ (N:ℝ)^4 := by linarith only [hfour])
         _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hlog₀ : 0≤Real.log (2*(q:ℝ)*(2*N:ℕ)) := by
    apply Real.log_nonneg
    have hq₁ : (1:ℝ)≤q := by exact_mod_cast hq
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hq₁ hNP.le]
  have hroot : Real.sqrt (2*N:ℕ) ≤ 2*Real.sqrt N := by
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num : (0:ℝ)≤2 ∧ (2:ℝ)≤2^2))
      (Real.sqrt_nonneg _)
  have hsmall : Real.sqrt N*L^2 ≤ 2*M := by
    apply le_of_mul_le_mul_left (a:=(q:ℝ)) _ hqP
    calc (q:ℝ)*(Real.sqrt N*L^2) = Real.sqrt N*((q:ℝ)*L^2) := by ring
         _ ≤ Real.sqrt N*((q:ℝ)*L^48) := by
           exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) hqP.le)
             (Real.sqrt_nonneg _)
         _ ≤ Real.sqrt N*Real.sqrt N := mul_le_mul_of_nonneg_left hsize (Real.sqrt_nonneg _)
         _ = (N:ℝ) := Real.mul_self_sqrt hNP.le
         _ ≤ _ := by linarith only [hNM']
  have hErr : Real.sqrt (2*N:ℕ)*Real.log (2*(q:ℝ)*(2*N:ℕ))^2 ≤ 64*M := calc
    _ ≤ (2*Real.sqrt N)*(4*L)^2 := mul_le_mul hroot (pow_le_pow_left₀ hlog₀ hlog 2)
      (sq_nonneg _) (by positivity)
    _ = 32*(Real.sqrt N*L^2) := by ring
    _ ≤ _ := by linarith only [hsmall]
  have hmain : ((2*N:ℕ):ℝ)/q.totient ≤ 4*(M:ℝ)*((q:ℝ)/q.totient) := by
    apply (div_le_iff₀ hqT).mpr
    rw [mul_assoc,div_mul_cancel₀ _ hqT.ne']
    push_cast
    linarith only [hNM']
  have hratio : (1:ℝ)≤(q:ℝ)/q.totient := (one_le_div hqT).mpr hqle
  calc _ ≤ 4*(M:ℝ)*((q:ℝ)/q.totient)+C*(64*M) :=
         add_le_add hmain (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hErr hC.le)
       _ ≤ 4*(M:ℝ)*((q:ℝ)/q.totient)+(C*(64*M))*((q:ℝ)/q.totient) := by
         exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hratio)
       _ = _ := by ring

theorem reduced_shift_energy :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ N≥N₀, ∀ q : ℕ, 3≤q → q≤N →
      (q:ℝ)*Real.log N^48 ≤ Real.sqrt N →
      ∀ a b : ℕ, a<q → a.Coprime q → b<q → b.Coprime q → ∀ H : Finset ℤ,
      ∑ h∈H,‖shiftError N q a b h‖^2 ≤ C*((q:ℝ)/q.totient)*((N/q:ℕ):ℝ)^3/Real.log N^7 := by
  obtain ⟨K,hK,T,hT⟩ := uniform_of_grh LFunction_eq_zero_re
  obtain ⟨W,hW,hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨2*K^2*(4+64*W),by positivity,max 16 T,?_⟩
  intro N hN q hq hqN hsize a b ha hca hb hcb H
  let M := N/q
  let L := Real.log N
  have hN' : 16≤N := by omega
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hlog : Real.log (2*N:ℕ) ≤ 2*L := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤N by exact_mod_cast (show 2≤N by omega))
    dsimp only [L]
    linarith
  have hmass := (le_abs_self _).trans (hAP q b (2*N) (by omega) hcb (by omega))
  have hcost := density_budget hN' (by omega) hqN hsize hW
  let P := ∑ m∈(range (2*N+1)).filter (fun m => m%q=b%q),vonMangoldt m
  have hP : P≤(4+64*W)*(M:ℝ)*((q:ℝ)/q.totient) := by
    dsimp only [P]
    linarith only [hmass,hcost]
  have hsecond := ap_second (by omega) hb hqN
  calc _ ≤ (K*(M:ℝ)/L^4)^2*∫ t in (0:ℝ)..1,‖insideSum q b M t‖^2 :=
         mean_square (measurable_majorArcs _ _).compl (by unfold insideSum GoldbachWindow.poly GoldbachFourthMoment.phase; fun_prop)
           (by unfold insideSum GoldbachWindow.poly GoldbachFourthMoment.phase; fun_prop) (hT N (by omega) q hq hsize a ha hca) H
       _ ≤ (K*(M:ℝ)/L^4)^2*(2*L*((4+64*W)*(M:ℝ)*((q:ℝ)/q.totient))) :=
         mul_le_mul_of_nonneg_left (hsecond.trans (mul_le_mul hlog hP
           (sum_nonneg (fun _ _ => vonMangoldt_nonneg)) (by positivity))) (sq_nonneg _)
       _ = _ := by
         change _ = (2*K^2*(4+64*W))*((q:ℝ)/q.totient)*(M:ℝ)^3/L^7
         field_simp

/-- The two reduced classes gain one logarithm uniformly in the ordinary AP range. -/
theorem reduced_exceptional_shifts :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ N≥N₀, ∀ q : ℕ, 3≤q → q≤N →
      (q:ℝ)*Real.log N^48 ≤ Real.sqrt N →
      ∀ a b : ℕ, a<q → a.Coprime q → b<q → b.Coprime q → ∀ (H : Finset ℤ) (η : ℝ), 0<η →
      (((H.filter fun h => η*((N/q:ℕ):ℝ) ≤ ‖shiftError N q a b h‖).card):ℝ) ≤
        C*((q:ℝ)/q.totient)*((N/q:ℕ):ℝ)/(η^2*Real.log N^7) := by
  obtain ⟨C,hC,T,hE⟩ := reduced_shift_energy
  refine ⟨C,hC,max 2 T,?_⟩
  intro N hN q hq hqN hsize a b ha hca hb hcb H η hη
  let M := N/q
  let L := Real.log N
  let E := H.filter fun h => η*(M:ℝ)≤‖shiftError N q a b h‖
  have hM : 0<(M:ℝ) := Nat.cast_pos.mpr (Nat.div_pos hqN (by omega))
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hs : (E.card:ℝ)*(η*(M:ℝ))^2 ≤ C*((q:ℝ)/q.totient)*(M:ℝ)^3/L^7 := calc
    _ = ∑ _h∈E,(η*(M:ℝ))^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ h∈E,‖shiftError N q a b h‖^2 :=
      sum_le_sum (fun _ h => pow_le_pow_left₀ (by positivity) (mem_filter.mp h).2 2)
    _ ≤ _ := hE N (by omega) q hq hqN hsize a b ha hca hb hcb E
  change (E.card:ℝ) ≤ C*((q:ℝ)/q.totient)*(M:ℝ)/(η^2*L^7)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right (a:=(M:ℝ)^2) _ (by positivity)
  have h' := (le_div_iff₀ (pow_pos hL 7)).mp hs
  nlinarith only [h']

#print axioms reduced_shift_energy
#print axioms reduced_exceptional_shifts

end
end Chen39ProgressionDensityRefinement
