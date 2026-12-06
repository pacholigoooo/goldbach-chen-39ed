import Chen39HardDichotomy
import Conjectures.TwinPrimes.CofactorTwoLinearSieve

/-! The accepted fixed-cofactor sieve gives the full affine core an upper
bound at the two-logarithm scale. Applied to the exact original window
capacity, this yields a stronger quantitative lower bound for branch B.
-/

set_option autoImplicit false

namespace Chen39HardDichotomyUpgrade

open Finset Filter
open Chen39HardDichotomy
open Sol39ChenObstruction (P2)
open scoped Classical Topology

noncomputable section

private theorem eventually_log_sq_le_root :
    ∀ᶠ X : ℕ in atTop, Real.log (X:ℝ)^2≤Real.sqrt (X:ℝ) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1/2 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).bound
      (show (0:ℝ)<1 by norm_num)
  filter_upwards [h] with X hX
  change ‖Real.log (X:ℝ)^(2:ℝ)‖≤(1:ℝ)*‖(X:ℝ)^(1/2:ℝ)‖ at hX
  have he : Real.log (X:ℝ)^(2:ℝ)=Real.log (X:ℝ)^2 := Real.rpow_natCast _ 2
  rwa [he,Real.norm_of_nonneg (sq_nonneg _),one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _),←Real.sqrt_eq_rpow] at hX

/-- The cofactor cutoff in the actual finite core is cumulative. This
partition keeps the small head, then sums the uniform dyadic bound. -/
theorem affine_core_prefix_upper :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop,
      ((affineCore X).card:ℝ)≤C*(X:ℝ)/Real.log X^2 := by
  obtain ⟨C,hC,hSieve⟩ := Conjectures.TwinPrimes.CofactorTwoLinearSieve
  refine ⟨8*C+3,by positivity,?_⟩
  filter_upwards [eventually_log_sq_le_root,eventually_ge_atTop (9:ℕ)] with X hPower hX
  let Z := (2*X+2)/5
  let R := Real.sqrt (X:ℝ)
  let L := ⌈R⌉₊
  let A := 4*C/Real.log (X:ℝ)^2
  let P : ℕ→Prop := fun u => u.Prime ∧ (5*u-2).Prime
  have hXp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hLog : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hR : 0<R := Real.sqrt_pos.2 hXp
  have hR₃ : (3:ℝ)≤R := Real.le_sqrt_of_sq_le (by
    norm_num
    exact_mod_cast hX)
  have hRL : R≤(L:ℝ) := Nat.le_ceil _
  have hL₃ : 3≤L := by exact_mod_cast hR₃.trans hRL
  have hLupper : (L:ℝ)<R+1 := Nat.ceil_lt_add_one hR.le
  have hLLog : Real.log (X:ℝ)/2≤Real.log (L:ℝ) := by
    have h := Real.log_le_log hR hRL
    change Real.log (Real.sqrt (X:ℝ))≤_ at h
    rwa [Real.log_sqrt (Nat.cast_nonneg X)] at h
  have hA : 0≤A := by dsimp only [A]; positivity
  have hDyadic (Y : ℕ) (hYL : L≤Y) :
      (((Ioc Y (2*Y)).filter P).card:ℝ)≤A*(Y:ℝ) := by
    have hLogY := hLLog.trans (Real.log_le_log (hR.trans_le hRL) (Nat.cast_le.mpr hYL))
    have hPow := pow_le_pow_left₀ (show 0≤Real.log (X:ℝ)/2 by positivity) hLogY 2
    calc
      _ ≤ C*(Y:ℝ)/Real.log (Y:ℝ)^2 :=
        hSieve Y 5 (hL₃.trans hYL) (by decide) (by decide)
      _ ≤ C*(Y:ℝ)/(Real.log (X:ℝ)/2)^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hPow
      _ = _ := by dsimp only [A]; field_simp [hLog.ne']; norm_num
  have hTail := Chen39Third.cumulative_tail_of_dyadic P (show 1≤L by omega) hA hDyadic Z
  have hSub : affineCore X⊆range (L+1)∪(Ioc L Z).filter P := by
    intro u hu
    obtain ⟨hU,_,hPrime,hShift⟩ := mem_filter.mp hu
    have hUZ : u≤Z := by
      have hU' := mem_range.mp hU
      change u<Z+1 at hU'
      omega
    by_cases hSmall : u≤L
    · exact mem_union_left _ (mem_range.mpr (by omega))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hUZ⟩,hPrime,hShift⟩)
  have hCount : ((affineCore X).card:ℝ)≤(L:ℝ)+1+(((Ioc L Z).filter P).card:ℝ) := by
    have h := (card_le_card hSub).trans (card_union_le ..)
    rw [card_range] at h
    exact_mod_cast h
  have hZX : (Z:ℝ)≤X := by
    exact_mod_cast (show Z≤X by dsimp only [Z]; omega)
  have hRO : R≤(X:ℝ)/Real.log (X:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hLog)).mpr
    calc
      _ ≤ R*R := mul_le_mul_of_nonneg_left hPower hR.le
      _ = _ := by rw [←pow_two,Real.sq_sqrt (Nat.cast_nonneg X)]
  calc
    _ ≤ (L:ℝ)+1+2*A*(Z:ℝ) := hCount.trans (add_le_add le_rfl hTail)
    _ ≤ 3*R+2*A*(X:ℝ) := add_le_add (by linarith only [hLupper,hR₃])
      (mul_le_mul_of_nonneg_left hZX (by positivity))
    _ ≤ 3*((X:ℝ)/Real.log (X:ℝ)^2)+2*A*(X:ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hRO (by norm_num)) le_rfl
    _ = _ := by dsimp only [A]; ring

private theorem right_count_of_product {X : ℕ} {B K C : ℝ} (hX : 2≤X) (hB : 0≤B) (hC : 0<C)
    (hProd : (X:ℝ)/480≤B*K) (hCap : K≤C*(X:ℝ)/Real.log X^2) :
    (1/(480*C))*Real.log (X:ℝ)^2≤B := by
  have hXp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hL : 0<Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have h := hProd.trans (mul_le_mul_of_nonneg_left hCap hB)
  rw [←mul_div_assoc] at h
  have h' := (le_div_iff₀ (sq_pos_of_pos hL)).mp h
  rw [one_div,inv_mul_eq_div]
  apply (div_le_iff₀ (show 0<480*C by positivity)).mpr
  apply le_of_mul_le_mul_right _ hXp
  nlinarith only [h']

/-- The same A alternative is retained. When B pays a positive fraction
of targets, the genuine right triples themselves have a two-logarithm lower
bound, in addition to the exact B target and core bounds. -/
theorem frozen_branch_log_sq (h : Sol39Chen.FrozenRightBound) :
    ∃ a b : ℝ,0<a ∧ 0<b ∧ ∃ X₀ : ℕ,∀ X≥X₀,
      a*Real.log (X:ℝ)^2/(1+Real.log (Real.log (X:ℝ)))≤((aRights X).card:ℝ) ∨
      b*Real.log (X:ℝ)^2≤((bRights X).card:ℝ) ∧
        (X:ℝ)/480≤((bTargets X).card:ℝ) ∧
        (X:ℝ)/480≤((bRights X).card:ℝ)*((affineCore X).card:ℝ) ∧
        Real.sqrt ((X:ℝ)/480)≤((affineCore X).card:ℝ) := by
  obtain ⟨a,ha,T,hOld⟩ := frozen_branch_dichotomy h
  obtain ⟨C,hC,hCap⟩ := affine_core_prefix_upper
  refine ⟨a,1/(480*C),ha,by positivity,eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 T),hCap] with X hX hCap
  have hX₂ := (le_max_left 2 T).trans hX
  rcases hOld X ((le_max_right 2 T).trans hX) with hA|hB
  · exact Or.inl hA
  · exact Or.inr ⟨right_count_of_product hX₂ (Nat.cast_nonneg _) hC hB.2.1 hCap,hB⟩


open private Chen39Third.good_count_of_frozen from Chen39ThirdCapacity

/-- The original target capacity gives a weighted sum of the two right
supplies, retaining scales where both branches contribute. -/
theorem frozen_weighted_branch_capacity (h : Sol39Chen.FrozenRightBound) :
    ∃ C₁ C₂ : ℝ,0<C₁ ∧ 0<C₂ ∧ ∀ᶠ X : ℕ in atTop,
      Real.log (X:ℝ)^2/240 ≤
        C₁*(1+Real.log (Real.log (X:ℝ)))*(((aRights X).card:ℝ)+1)+
          C₂*((bRights X).card:ℝ) := by
  obtain ⟨C₁,hC₁,hChen⟩ := Chen39Third.chen_capacity_estimate
  obtain ⟨C₂,hC₂,hCore⟩ := affine_core_prefix_upper
  have hf : Sol39ChenObstruction.FrozenClaim := h
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  filter_upwards [Chen39Third.good_count_of_frozen hf,hChen,hCore,eventually_ge_atTop (16:ℕ)]
    with X hGood hChen hCore hX
  let L := Real.log (X:ℝ)
  let W := 1+Real.log L
  let P := ((Chen39Third.ChenPrimesLE (2*X)).card:ℝ)
  let A := ((aRights X).card:ℝ)+1
  let B := ((bRights X).card:ℝ)
  let K := ((affineCore X).card:ℝ)
  have hXp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hCount : (X:ℝ)/240≤P*A+B*K := hGood.trans (by
    dsimp only [P,A,B,K]
    exact_mod_cast (good_card_le_branches hX).trans
      (Nat.add_le_add_left (b_target_capacity X) _))
  have hK : K*L^2≤C₂*(X:ℝ) := (le_div_iff₀ (sq_pos_of_pos hL)).mp hCore
  have h₁ : (P*L^2)*A≤(C₁*(X:ℝ)*W)*A :=
    mul_le_mul_of_nonneg_right hChen (by dsimp only [A]; positivity)
  have h₂ : (K*L^2)*B≤(C₂*(X:ℝ))*B :=
    mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)
  change L^2/240≤C₁*W*A+C₂*B
  apply le_of_mul_le_mul_left _ hXp
  nlinarith only [mul_le_mul_of_nonneg_right hCount (sq_nonneg L),h₁,h₂]

/-- The two fixed true prime patterns, with the original extra P₂ conditions. -/
def APattern (u : ℕ) : Prop :=
  u%6=5 ∧ u.Prime ∧ (5*u-8).Prime ∧ (5*u-2).Prime ∧ P2 (5*u-6)

def BPattern (u : ℕ) : Prop :=
  u%6=5 ∧ u.Prime ∧ (5*u-2).Prime ∧ (5*u+4).Prime ∧ P2 (5*u+6)

theorem a_rights_pattern {X u : ℕ} (hu : u∈aRights X) : APattern u :=
  (mem_filter.mp hu).2

theorem b_rights_pattern {X u : ℕ} (hu : u∈bRights X) : BPattern u := by
  obtain ⟨hU,ht,hs⟩ := mem_filter.mp hu
  obtain ⟨_,hm,hp,hq⟩ := mem_filter.mp hU
  exact ⟨hm,hp,hq,ht,hs⟩

/-- At least one fixed pattern occurs infinitely often. The proof allows
the productive branch to change with the dyadic target scale. -/
theorem frozen_one_pattern_infinite (h : Sol39Chen.FrozenRightBound) :
    Set.Infinite {u : ℕ | APattern u} ∨ Set.Infinite {u : ℕ | BPattern u} := by
  by_contra hn
  obtain ⟨hA,hB⟩ := not_or.mp hn
  have hFA : Set.Finite {u : ℕ | APattern u} := Set.not_infinite.mp hA
  have hFB : Set.Finite {u : ℕ | BPattern u} := Set.not_infinite.mp hB
  let MA : ℝ := hFA.toFinset.card
  let MB : ℝ := hFB.toFinset.card
  obtain ⟨a,b,ha,hb,T,hT⟩ := frozen_branch_log_sq h
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hLog.eventually_ge_atTop
    (max 1 (max ((MA+1)/a) ((MB+1)/b))))
  let X := max S T
  have hLarge : max 1 (max ((MA+1)/a) ((MB+1)/b))≤Real.log (X:ℝ) :=
    hS X (le_max_left _ _)
  let L := Real.log (X:ℝ)
  let W := 1+Real.log L
  have hL₁ : 1≤L := (le_max_left _ _).trans hLarge
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have hW : 0<W := by dsimp only [W]; linarith only [Real.log_nonneg hL₁]
  have hWL : W≤L := by dsimp only [W]; linarith only [Real.log_le_sub_one_of_pos hL]
  have hAM : ((aRights X).card:ℝ)≤MA := Nat.cast_le.mpr
    (card_le_card (fun u hu => hFA.mem_toFinset.mpr (a_rights_pattern hu)))
  have hBM : ((bRights X).card:ℝ)≤MB := Nat.cast_le.mpr
    (card_le_card (fun u hu => hFB.mem_toFinset.mpr (b_rights_pattern hu)))
  rcases hT X (le_max_right _ _) with hA'|hB'
  · have hSmall : MA+1≤a*L := by
      have hs := (le_max_left ((MA+1)/a) ((MB+1)/b)).trans ((le_max_right _ _).trans hLarge)
      simpa only [mul_comm] using (div_le_iff₀ ha).mp hs
    have hLow : a*L≤a*L^2/W := by
      apply (le_div_iff₀ hW).mpr
      calc
        _ ≤ (a*L)*L := mul_le_mul_of_nonneg_left hWL (by positivity)
        _ = _ := by ring
    exact (by linarith only [hSmall,hLow.trans (hA'.trans hAM)] : False)
  · have hSmall : MB+1≤b*L := by
      have hs := (le_max_right ((MA+1)/a) ((MB+1)/b)).trans ((le_max_right _ _).trans hLarge)
      simpa only [mul_comm] using (div_le_iff₀ hb).mp hs
    have hLow : b*L≤b*L^2 := mul_le_mul_of_nonneg_left
      (by nlinarith only [mul_le_mul_of_nonneg_left hL₁ hL.le]) hb.le
    exact (by linarith only [hSmall,hLow.trans (hB'.1.trans hBM)] : False)

end

end Chen39HardDichotomyUpgrade

#print axioms Chen39HardDichotomyUpgrade.affine_core_prefix_upper
#print axioms Chen39HardDichotomyUpgrade.frozen_branch_log_sq
#print axioms Chen39HardDichotomyUpgrade.frozen_one_pattern_infinite

#print axioms Chen39HardDichotomyUpgrade.frozen_weighted_branch_capacity
