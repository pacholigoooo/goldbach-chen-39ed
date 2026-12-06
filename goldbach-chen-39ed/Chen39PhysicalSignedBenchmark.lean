import Chen39PhysicalMomentAP

namespace Chen39PhysicalSignedBenchmark

open Finset Filter Chen39PhysicalPrimeAP Chen39PhysicalMomentAP Chen39MobiusLogMoments
open scoped Classical Topology
noncomputable section

def primeCount (W u X : ℕ) := (row W u X 1).card

theorem prime_count_limit {W u : ℕ} [NeZero W] (hu : u.Coprime W) (huW : u<W) :
    Tendsto (fun X : ℕ => (primeCount W u X:ℝ)*Real.log X/X)
      atTop (𝓝 ((1/24)/(W.totient:ℝ))) := by
  let S (X : ℕ) := row W u X 1
  let H (X : ℕ) := ∑ s∈S X,Real.log s
  let L (X : ℕ) := Real.log (X:ℝ)
  let e (X : ℕ) := 1-Real.log 2/L X
  have hW : (W.totient:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos W)).ne'
  have h : Tendsto (fun X : ℕ => (W.totient:ℝ)*H X/X) atTop (𝓝 (1/24)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform_row W (σ:=1) zero_lt_one (half_pos hε),eventually_ge_atTop (1:ℕ)]
      with X hr hX
    have hx : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
    have H₀ := hr 1 u (by decide) (by simp) huW hu
    simp only [Nat.cast_one,div_one] at H₀
    change (1/24-ε/2)*(X:ℝ)≤(W.totient:ℝ)*H X ∧
      (W.totient:ℝ)*H X≤(1/24+ε/2)*(X:ℝ) at H₀
    rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add]
    constructor
    · apply (lt_div_iff₀ hx).mpr
      nlinarith only [H₀.1,mul_pos hx hε]
    · apply (div_lt_iff₀ hx).mpr
      nlinarith only [H₀.2,mul_pos hx hε]
  have hH : Tendsto (fun X : ℕ => H X/X) atTop (𝓝 ((1/24)/(W.totient:ℝ))) := by
    apply (h.div_const (W.totient:ℝ)).congr
    intro X
    field_simp
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hinv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp hg
  have hd : Tendsto e atTop (𝓝 1) := by
    simpa only [e,L,div_eq_mul_inv,mul_zero,sub_zero,Function.comp_apply] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=Real.log 2)).mul hinv)
  have hi : Tendsto (fun X : ℕ => H X/X/e X) atTop (𝓝 ((1/24)/(W.totient:ℝ))) := by
    simpa only [Pi.div_def,div_one] using hH.div hd one_ne_zero
  have bound : ∀ᶠ X : ℕ in atTop,
      H X/X ≤ (primeCount W u X:ℝ)*L X/X ∧ (primeCount W u X:ℝ)*L X/X≤H X/X/e X := by
    filter_upwards [eventually_ge_atTop (120:ℕ)] with X hX
    have hx : (2:ℝ)<X := by exact_mod_cast (show 2<X by omega)
    have hx₀ : (0:ℝ)<X := by linarith
    have hL : 0<L X := Real.log_pos (by linarith only [hx])
    have he : 0<e X := sub_pos.mpr ((div_lt_one hL).mpr (Real.log_lt_log (by norm_num) hx))
    have heL : e X*L X=L X-Real.log 2 := by dsimp only [e]; field_simp
    have hp (s : ℕ) (hs : s∈S X) : e X*L X≤Real.log s ∧ Real.log s≤L X := by
      obtain ⟨hsp,_,hl,hu⟩ := (mem_row (by decide : 0<1)).mp hs
      simp only [one_mul] at hl hu
      have htw : (X:ℝ)≤2*(s:ℝ) := by exact_mod_cast (show X≤2*s by unfold lo at hl; omega)
      have hlog := Real.log_le_log hx₀ htw
      rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hsp.pos).ne'] at hlog
      rw [heL]
      exact ⟨by dsimp only [L]; linarith only [hlog],Real.log_le_log (Nat.cast_pos.mpr hsp.pos)
        (Nat.cast_le.mpr (hu.trans (show Chen39PhysicalPrimeAP.hi X≤X by unfold Chen39PhysicalPrimeAP.hi; omega)))⟩
    have h₁ := sum_le_sum (s:=S X) (fun s hs => (hp s hs).1)
    have h₂ := sum_le_sum (s:=S X) (fun s hs => (hp s hs).2)
    simp only [sum_const,nsmul_eq_mul] at h₁ h₂
    constructor
    · exact div_le_div_of_nonneg_right h₂ hx₀.le
    · apply (le_div_iff₀ he).mpr
      change ((S X).card:ℝ)*L X/X*e X ≤ _
      calc _ = ((S X).card:ℝ)*(e X*L X)/X := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h₁ hx₀.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hH hi (bound.mono fun _ p => p.1)
    (bound.mono fun _ p => p.2)

def band (W u X : ℕ) (a b : ℝ) := ∑ z∈actual W u X a b,moment 2 (z.1*z.2)

def semis (W u X : ℕ) :=
  band W u X 0.105 0.290 + band W u X 0.296 0.400 + band W u X 0.401 0.491

/-- At these rational breakpoints an integer prime cannot land on the
endpoint. Thus the open and half-open band conventions agree exactly. -/
theorem rational_cut_ne_prime (X p m k : ℕ) (hp : p.Prime) (hk : 0<k) (hnot : ¬m∣k) :
    (X:ℝ)^((m:ℝ)/k) ≠ (p:ℝ) := by
  intro he
  have hpower : (X:ℝ)^m=(p:ℝ)^k := by
    rw [←he,←Real.rpow_mul_natCast (Nat.cast_nonneg X),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'),Real.rpow_natCast]
  have hnat : X^m=p^k := by exact_mod_cast hpower
  have h := congrArg (fun n : ℕ => n.factorization p) hnat
  change (X^m).factorization p=(p^k).factorization p at h
  rw [Nat.factorization_pow X m,Nat.factorization_pow_self hp,Finsupp.smul_apply,smul_eq_mul] at h
  exact hnot ⟨X.factorization p,h.symm⟩

theorem benchmark_breakpoints (X p : ℕ) (hp : p.Prime) :
    ∀ a ∈ ({0.105,0.290,0.296,0.400,0.401,0.491} : Finset ℝ), (X:ℝ)^a ≠ (p:ℝ) := by
  intro a ha
  have entry (t : ℝ) (m k : ℕ) (he : t=(m:ℝ)/k) (hk : 0<k) (hnot : ¬m∣k) :
      (X:ℝ)^t ≠ (p:ℝ) := he ▸ rational_cut_ne_prime X p m k hp hk hnot
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact entry _ 21 200 (by norm_num) (by decide) (by decide)
  · exact entry _ 29 100 (by norm_num) (by decide) (by decide)
  · exact entry _ 37 125 (by norm_num) (by decide) (by decide)
  · exact entry _ 2 5 (by norm_num) (by decide) (by decide)
  · exact entry _ 401 1000 (by norm_num) (by decide) (by decide)
  · exact entry _ 491 1000 (by norm_num) (by decide) (by decide)

/-- A calibration on a single specified wheel. The prime weight is one
and the composite weight is the second Möbius logarithmic moment.
This calculation filters the product modulo W, but imposes no shifted
primality or Chen condition on the same point. -/
theorem signed_ratio_limit {W u : ℕ} [NeZero W] (hu : u.Coprime W) (huW : u<W) :
    Tendsto (fun X : ℕ =>
      (semis W u X-(primeCount W u X:ℝ))/(semis W u X+(primeCount W u X:ℝ))) atTop
      (𝓝 (-(121:ℝ)/879)) := by
  have h₁ := physical_second_mod (a:=0.105) (b:=0.290) hu (by norm_num) (by norm_num) (by norm_num)
  have h₂ := physical_second_mod (a:=0.296) (b:=0.400) hu (by norm_num) (by norm_num) (by norm_num)
  have h₃ := physical_second_mod (a:=0.401) (b:=0.491) hu (by norm_num) (by norm_num) (by norm_num)
  let C : ℝ := (1/24)/(W.totient:ℝ)
  have hC : 0<C := by dsimp [C]; exact div_pos (by norm_num) (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos W)))
  have hS : Tendsto (fun X : ℕ => semis W u X*Real.log X/X) atTop (𝓝 (379/500*C)) := by
    convert (h₁.add h₂).add h₃ using 1
    · funext X
      unfold semis band
      ring
    · dsimp [C]
      ring_nf
  have hP := prime_count_limit hu huW
  change Tendsto _ _ (𝓝 C) at hP
  have hR := (hS.sub hP).div (hS.add hP) (show (379/500*C+C)≠0 by positivity)
  have hconst : (379/500*C-C)/(379/500*C+C)= -(121:ℝ)/879 := by field_simp; ring
  rw [hconst] at hR
  apply hR.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
  have hx : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have hg : Real.log (X:ℝ)/(X:ℝ)≠0 := div_ne_zero (Real.log_pos hx).ne' (zero_lt_one.trans hx).ne'
  dsimp only [Pi.div_def,Pi.sub_apply,Pi.add_apply]
  rw [mul_div_assoc,mul_div_assoc,←sub_mul,←add_mul,mul_div_mul_right _ _ hg]

#print axioms prime_count_limit
#print axioms benchmark_breakpoints
#print axioms signed_ratio_limit

end
end Chen39PhysicalSignedBenchmark
