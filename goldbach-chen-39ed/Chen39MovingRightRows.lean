import Chen39LocalResidueHits

/-! Shift the left window before taking its progression estimate.
The genuine right Chen pair may vary with the scale. -/
namespace Chen39MovingRightRows

open Finset Filter ChenSquareSample Chen39NextPositive ChenSeventeenProgressions ChenFixedRightEndpoint
open scoped Classical Topology
noncomputable section

def leftScale (X q : ℕ) : ℕ := (2*X-q)/2

theorem whole_shift {X d D a q : ℕ} (hd : d∣D) (h6 : 6∣D)
    (ha6 : a%6=5) (hq6 : q%6=5) (hqX : q≤2*X) (hq : IsChen q) (hqr : IsChen (q+6)) :
    (rightClassChens (leftScale X q) D a).card ≤ (fixedRightHits X d ((a+q)%d) q).card := by
  apply card_le_card_of_injOn (fun p : ℕ => p+q)
  · intro p hp
    change p+q ∈ fixedRightHits X d ((a+q)%d) q
    obtain ⟨hI,hpChen,hpMod⟩ := mem_filter.mp hp
    have hwin := mem_Icc.mp hI
    change leftScale X q + leftScale X q / 2 + 1≤p ∧ p≤2*leftScale X q at hwin
    dsimp only [leftScale] at hwin
    have ha : p ≡ a [MOD D] := by change p%D=a%D; rw [←hpMod,Nat.mod_mod]
    have hp6 : p%6=5 := calc
      _ = a%6 := ha.of_dvd h6
      _ = 5 := ha6
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,(ha.of_dvd hd).add_right q,
      by omega,p,rfl,hpChen,hq,hqr⟩
  · intro p _ j _ h
    exact Nat.add_right_cancel h

/-- The available length is controlled by the distance from q to the far
edge 2X; the constants are independent of q and of the prime support of d. -/
theorem all_right_scales :
    ∃ θ C : ℝ, 0<θ ∧ 0<C ∧ ∃ N₀ : ℕ, ∀ X q d a : ℕ,
      let N := leftScale X q
      N₀≤N → q≤2*X → 0<d → 6∣d → (d:ℝ)≤(N:ℝ)^θ →
      a<d → a%6=5 → (a*(a+2)).Coprime d → q%6=5 → IsChen q → IsChen (q+6) →
      C*(N:ℝ)/((d:ℝ)*scaleLog N^2) ≤ ((fixedRightHits X d ((a+q)%d) q).card:ℝ) := by
  obtain ⟨θ,C,hθ,_,hC,N₀,h⟩ := Chen39LocalResidueHits.right_chens_log_two_uniform_all
  refine ⟨θ,C,hθ,hC,N₀,?_⟩
  intro X q d a N hN hX hd h6 hsize ha ha6 hcop hq6 hq hqr
  exact (h N hN d a hd h6 hsize ha ha6 hcop).trans
    (Nat.cast_le.mpr (whole_shift (dvd_refl d) h6 ha6 hq6 hX hq hqr))

/-- Every genuine right endpoint q up to X that is 5 modulo 6 works
simultaneously, in the class a+q of each modulus with an admissible lift a. -/
theorem up_to_scale :
    ∃ θ C : ℝ, 0<θ ∧ 0<C ∧ ∃ X₀ : ℕ, ∀ X≥X₀, ∀ q d a : ℕ,
      q≤X → 0<d → (d:ℝ)≤(X:ℝ)^θ → a%6=5 → (a*(a+2)).Coprime d →
      q%6=5 → IsChen q → IsChen (q+6) →
      C*(X:ℝ)/((d:ℝ)*scaleLog X^2) ≤ ((fixedRightHits X d ((a+q)%d) q).card:ℝ) := by
  obtain ⟨θ,C,hθ,_,hC,N₀,h⟩ := Chen39LocalResidueHits.right_chens_log_two_uniform_all
  have he : 0<θ/4 := by positivity
  have hGrow := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨X₁,h₁⟩ := eventually_atTop.mp (hGrow.eventually_ge_atTop 6)
  refine ⟨θ/4,C/18,he,by positivity,max X₁ (2*N₀+10),?_⟩
  intro X hX q d a hqX hd hs ha6 hcop hq6 hq hqr
  let N := leftScale X q
  let D := d.lcm 6
  let A := a%D
  have hX₁ : X₁≤X := (le_max_left ..).trans hX
  have hT : 2*N₀+10≤X := (le_max_right ..).trans hX
  have hbounds : N₀≤N ∧ 3≤N ∧ N≤X ∧ X≤3*N ∧ X≤2*N+1 := by
    dsimp only [N,leftScale]; omega
  have hNs : X≤N^2 := by nlinarith only [hbounds.2.1,hbounds.2.2.2.2]
  have hx : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  have hD : 0<D := Nat.lcm_pos hd (by decide)
  have hdD : d∣D := Nat.dvd_lcm_left .. 
  have h6D : 6∣D := Nat.dvd_lcm_right ..
  have hDd : (D:ℝ)≤6*d := by
    have h' := Nat.le_of_dvd (Nat.mul_pos hd (by decide : 0<6)) (Nat.lcm_dvd_mul d 6)
    exact_mod_cast (show D≤6*d by simpa only [D,Nat.mul_comm] using h')
  have hsize : (D:ℝ)≤(N:ℝ)^θ := calc
    _ ≤ (6:ℝ)*d := hDd
    _ ≤ (X:ℝ)^(θ/4)*(X:ℝ)^(θ/4) := mul_le_mul (h₁ X hX₁) hs (Nat.cast_nonneg _) (by positivity)
    _ = (X:ℝ)^(θ/2) := by rw [← Real.rpow_add hx]; congr 1; ring
    _ ≤ ((N:ℝ)^2)^(θ/2) := Real.rpow_le_rpow hx.le (by exact_mod_cast hNs) (by positivity)
    _ = (N:ℝ)^θ := by rw [← Real.rpow_natCast,← Real.rpow_mul hn.le]; congr 1; norm_num; ring
  have hcong : A ≡ a [MOD D] := Nat.mod_modEq .. 
  have hA6 : A%6=5 := calc
    _ = a%6 := hcong.of_dvd h6D
    _ = 5 := ha6
  have haSix : a ≡ 5 [MOD 6] := ha6
  have hc6 : (a*(a+2)).Coprime 6 := by
    unfold Nat.Coprime
    rw [(haSix.mul (haSix.add_right 2)).gcd_eq]
    decide
  have hAc : (A*(A+2)).Coprime D := by
    unfold Nat.Coprime
    rw [(hcong.mul (hcong.add_right 2)).gcd_eq]
    exact (hcop.mul_right hc6).coprime_dvd_right (Nat.lcm_dvd_mul d 6)
  have hc := h N hbounds.1 D A hD h6D hsize (Nat.mod_lt _ hD) hA6 hAc
  have hshift := whole_shift (X:=X) hdD h6D hA6 hq6 (by omega) hq hqr
  have hres : (A+q)%d=(a+q)%d := (hcong.of_dvd hdD).add_right q
  rw [hres] at hshift
  have hl : scaleLog N ≤ scaleLog X := by
    unfold scaleLog
    apply add_le_add le_rfl
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 3*N+1 ≤ 3*X+1 by omega)
  have hfrac : (C/18)*(X:ℝ)/((d:ℝ)*scaleLog X^2) ≤ C*(N:ℝ)/((D:ℝ)*scaleLog N^2) := by
    have hnum : (X:ℝ)≤3*N := by exact_mod_cast hbounds.2.2.2.1
    have hden : (D:ℝ)*scaleLog N^2 ≤ (6*d)*scaleLog X^2 :=
      mul_le_mul hDd (pow_le_pow_left₀ (scale_log_pos N).le hl 2) (sq_nonneg _) (by positivity)
    calc
      _ ≤ (C/18)*(3*N)/((d:ℝ)*scaleLog X^2) := by gcongr
      _ = C*(N:ℝ)/((6*d)*scaleLog X^2) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
        (mul_pos (Nat.cast_pos.mpr hD) (sq_pos_of_pos (scale_log_pos N))) hden
  exact hfrac.trans (hc.trans (Nat.cast_le.mpr hshift))

#print axioms whole_shift
#print axioms all_right_scales
#print axioms up_to_scale

end
end Chen39MovingRightRows
