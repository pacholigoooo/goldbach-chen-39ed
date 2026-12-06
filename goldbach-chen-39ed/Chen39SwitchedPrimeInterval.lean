import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

namespace Chen39SwitchedPrimeInterval

open Filter Asymptotics
open scoped Topology
noncomputable section

def pi (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

private theorem monotone_pi : Monotone pi := fun _ _ h =>
  Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))

private theorem pnt : Tendsto (fun x : ℝ => pi x*Real.log x/x) atTop (𝓝 1) := by
  have hn : ∀ᶠ x : ℝ in atTop, x/Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (zero_lt_one.trans hx).ne' (Real.log_pos hx).ne'
  have h := (isEquivalent_iff_tendsto_one hn).mp Nat.isEquivalent_primeCounting
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  change pi x / (x/Real.log x) = pi x*Real.log x/x
  field_simp [(zero_lt_one.trans hx).ne',(Real.log_pos hx).ne']

theorem scaled_prefix {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => pi (a*x)*Real.log x/x) atTop (𝓝 a) := by
  have harg : Tendsto (fun x : ℝ => a*x) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b/a)] with x hx
    simpa only [mul_comm x a] using (div_le_iff₀ ha).mp hx
  let F := fun x : ℝ => pi (a*x)*Real.log (a*x)/(a*x)
  have hF : Tendsto F atTop (𝓝 1) := pnt.comp harg
  have hinv := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (Real.tendsto_log_atTop.comp harg)
  have hs : Tendsto (fun x : ℝ => (a*Real.log a)*(F x*(Real.log (a*x))⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (tendsto_const_nhds (x:=a*Real.log a)).mul (hF.mul hinv)
  have ht : Tendsto (fun x : ℝ => a*F x-(a*Real.log a)*(F x*(Real.log (a*x))⁻¹)) atTop (𝓝 a) := by
    simpa only [mul_one,sub_zero] using ((tendsto_const_nhds (x:=a)).mul hF).sub hs
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),harg.eventually_gt_atTop 1] with x hx hax
  have hx₀ := zero_lt_one.trans hx
  have hl := (Real.log_pos hax).ne'
  dsimp only [F]
  field_simp [ha.ne',hx₀.ne',hl]
  rw [Real.log_mul ha.ne' hx₀.ne']
  ring

theorem interval_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun y : ℝ => (pi (b*y)-pi (a*y))*Real.log y/y) atTop (𝓝 (b-a)) := by
  apply ((scaled_prefix hb).sub (scaled_prefix ha)).congr
  intro x
  ring

def lower (X : ℕ) := 5*(X/6)-2
def upper (X : ℕ) := 5*(7*X/40)-2

def lastPrimes (X m : ℕ) : Finset ℕ :=
  (upper X / m).primesLE \ (lower X / m).primesLE

theorem mem_lastPrimes {X m r : ℕ} (hm : 0<m) :
    r ∈ lastPrimes X m ↔ r.Prime ∧ lower X < r*m ∧ r*m ≤ upper X := by
  unfold lastPrimes
  rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_div_iff_mul_le hm,
    Nat.le_div_iff_mul_le hm]
  constructor
  · rintro ⟨⟨hhi,hp⟩,hn⟩
    exact ⟨hp,lt_of_not_ge (fun hl => hn ⟨hl,hp⟩),hhi⟩
  · rintro ⟨hp,hl,hh⟩
    exact ⟨⟨hh,hp⟩,fun h => hl.not_ge h.1⟩

theorem card_lastPrimes (X m : ℕ) :
    ((lastPrimes X m).card : ℝ) = pi ((upper X:ℝ)/m) - pi ((lower X:ℝ)/m) := by
  have h : lower X ≤ upper X := by unfold lower upper; omega
  have hm := Nat.div_le_div_right (c:=m) h
  have hs : (lower X / m).primesLE ⊆ (upper X / m).primesLE := by
    intro r hr
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hr).1.trans hm,(Nat.mem_primesLE.mp hr).2⟩
  unfold lastPrimes pi
  rw [Finset.card_sdiff_of_subset hs,Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting,
    Nat.cast_sub (Nat.monotone_primeCounting hm),Nat.floor_div_natCast,Nat.floor_div_natCast,
    Nat.floor_natCast,Nat.floor_natCast]

private theorem endpoint_bounds {X : ℕ} (_hX : 480 ≤ X) {δ : ℝ} (hδ : 7 ≤ δ*X) :
    (5/6-δ)*(X:ℝ) ≤ lower X ∧ (lower X:ℝ) ≤ 5/6*(X:ℝ) ∧
    (7/8-δ)*(X:ℝ) ≤ upper X ∧ (upper X:ℝ) ≤ 7/8*(X:ℝ) := by
  have h₁ : (5:ℝ)*X ≤ 6*(lower X:ℝ)+42 := by exact_mod_cast (show 5*X ≤ 6*lower X+42 by unfold lower; omega)
  have h₂ : (6:ℝ)*lower X ≤ 5*(X:ℝ) := by exact_mod_cast (show 6*lower X ≤ 5*X by unfold lower; omega)
  have h₃ : (7:ℝ)*X ≤ 8*(upper X:ℝ)+56 := by exact_mod_cast (show 7*X ≤ 8*upper X+56 by unfold upper; omega)
  have h₄ : (8:ℝ)*upper X ≤ 7*(X:ℝ) := by exact_mod_cast (show 8*upper X ≤ 7*X by unfold upper; omega)
  constructor
  · nlinarith only [hδ,h₁]
  constructor
  · linarith only [h₂]
  constructor
  · nlinarith only [hδ,h₃]
  · linarith only [h₄]

/-- Uniform in the first two prime factors through their product `m`.
The two physical integer endpoints are retained before the limit in `X`. -/
theorem last_prime_in_physical_interval {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ m : ℕ, 0 < m → (X:ℝ)^σ ≤ (X:ℝ)/m →
      |(pi ((upper X:ℝ)/m)-pi ((lower X:ℝ)/m))*Real.log ((X:ℝ)/m)/((X:ℝ)/m)-1/24| ≤ ε := by
  let δ := min (ε/4) (1/100)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ ε/4 := min_le_left _ _
  have hδ₂ : δ ≤ 1/100 := min_le_right _ _
  have hup := interval_limit (a:=5/6-δ) (b:=7/8) (by linarith) (by norm_num)
  have hlo := interval_limit (a:=5/6) (b:=7/8-δ) (by norm_num) (by linarith)
  obtain ⟨B₁,h₁⟩ := eventually_atTop.1 (hup.eventually_lt_const
    (show 7/8-(5/6-δ) < 1/24+ε by linarith))
  obtain ⟨B₂,h₂⟩ := eventually_atTop.1 (hlo.eventually_const_lt
    (show 1/24-ε < (7/8-δ)-5/6 by linarith))
  let cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hg := (tendsto_rpow_atTop hσ).comp cast
  filter_upwards [eventually_ge_atTop (480:ℕ),cast.eventually_ge_atTop (7/δ),
    hg.eventually_ge_atTop (max 2 (max B₁ B₂))] with X hX hx' hx m hm hy
  let y := (X:ℝ)/m
  have hek := endpoint_bounds hX (by simpa only [mul_comm (X:ℝ) δ] using (div_le_iff₀ hδ).mp hx')
  have hk : max 2 (max B₁ B₂) ≤ y := hx.trans hy
  have hlog := Real.log_pos (show 1 < y by linarith only [(le_max_left 2 (max B₁ B₂)).trans hk])
  have hy₀ : 0 < y := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hm)
  have bound₁ := h₁ y ((le_max_left B₁ B₂).trans ((le_max_right 2 (max B₁ B₂)).trans hk))
  have bound₂ := h₂ y ((le_max_right B₁ B₂).trans ((le_max_right 2 (max B₁ B₂)).trans hk))
  have hlo₁ (a : ℝ) (u : ℕ) (h : a*(X:ℝ) ≤ u) : a*y ≤ (u:ℝ)/m := by
    rw [show a*y = (a*X)/m by dsimp [y]; ring]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg m)
  have hhi₁ (u : ℕ) (a : ℝ) (h : (u:ℝ) ≤ a*X) : (u:ℝ)/m ≤ a*y := by
    rw [show a*y = (a*X)/m by dsimp [y]; ring]
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg m)
  have hvUp := sub_le_sub (monotone_pi (hhi₁ _ _ hek.2.2.2)) (monotone_pi (hlo₁ _ _ hek.1))
  have hvLo := sub_le_sub (monotone_pi (hlo₁ _ _ hek.2.2.1)) (monotone_pi (hhi₁ _ _ hek.2.1))
  have upper' := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvUp hlog.le) hy₀.le).trans bound₁.le
  have lower' := bound₂.le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvLo hlog.le) hy₀.le)
  change |(pi ((upper X:ℝ)/m)-pi ((lower X:ℝ)/m))*Real.log y/y-1/24| ≤ ε
  apply abs_le.mpr
  exact ⟨by linarith only [lower'],by linarith only [upper']⟩

#print axioms last_prime_in_physical_interval

end
end Chen39SwitchedPrimeInterval
