import Chen39CompanionJ2Support

/-! The mixed second moment for two actual collections of witnesses.
The sets of right candidates may vary with the target. A fixed ambient
right support is used only to change the order of finite summation.
-/

set_option autoImplicit false

namespace Chen39CompanionCrossDeficit

open Finset Filter ArithmeticFunction
open Chen39CompanionJ2Moment Chen39CompanionJ2Carrier
open ChenAllResidueRows (stripFive)
open ChenSquareSample.BrunCut (Clean)
open scoped Classical Topology

noncomputable section

def pointDeficit (w q : ℕ) : ℝ :=
  Real.log q*(j2Short w (q+2)*j2Short w (q+8)-j2 (q+2)*j2 (q+8))

def HardData (w q : ℕ) : Prop :=
  5≤q ∧ 5∣q+8 ∧ Squarefree (q+2) ∧ Squarefree (q+8) ∧
    Clean w (q+2) ∧ Clean w (stripFive (q+8))

/-- The actual deficit per forced-five point is bounded independently of X. -/
theorem hard_point_deficit_bounds {w q : ℕ} (hw : 5≤w) (h : HardData w q) :
    0≤pointDeficit w q ∧ pointDeficit w q≤2*Real.log 5 := by
  obtain ⟨hq,h5,hvS,huS,hv,hu⟩ := h
  have hNon := deficit_nonnegative (S:={q}) hw (by
    intro r hr
    obtain rfl := mem_singleton.mp hr
    exact ⟨hq,hvS,huS,hv,hu⟩)
  have h₀ : 0≤pointDeficit w q := by
    simpa only [JointDeficit,pointDeficit,sum_singleton] using hNon
  refine ⟨h₀,?_⟩
  let u := (q+8)/5
  let b := Real.log (q+8:ℕ)
  let a := Real.log (5:ℝ)
  have ha : 0≤a := Real.log_nonneg (by norm_num)
  have hb : 0<b := Real.log_pos (by exact_mod_cast (show 1<q+8 by omega))
  have hu₀ : 0<u := by dsimp only [u]; omega
  have he : 5*u=q+8 := Nat.mul_div_cancel' h5
  have huClean : Clean w u := by simpa only [stripFive,ite_eq_left h5,u] using hu
  have hs := j2_short_of_forced_five hw hu₀ huClean
  rw [he] at hs
  have hLog : b=a+Real.log (u:ℝ) := by
    dsimp only [a,b]
    rw [←he,Nat.cast_mul,Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hu₀.ne')]
    norm_num
  have hNum : b^2-Real.log (u:ℝ)^2≤2*a*b := by
    rw [hLog]
    nlinarith only [sq_nonneg a]
  have hj : j2Short w (q+8)≤(2*a*b)/b^2 := by
    rw [hs]
    exact div_le_div_of_nonneg_right hNum (by positivity)
  have hL : Real.log (q:ℝ)≤b := Real.log_le_log
    (by exact_mod_cast (show 0<q by omega)) (by exact_mod_cast (show q≤q+8 by omega))
  calc
    _ ≤ Real.log q*j2Short w (q+8) := by
      unfold pointDeficit
      rw [j2_short_of_clean (by omega) (by omega) hv,one_mul]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (j2_nonneg _) (j2_nonneg _)))
        (Real.log_natCast_nonneg q)
    _ ≤ Real.log q*((2*a*b)/b^2) := mul_le_mul_of_nonneg_left hj (Real.log_natCast_nonneg q)
    _ ≤ b*((2*a*b)/b^2) :=
      mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by change _ = 2*a; field_simp [hb.ne']

def overlap (T : Finset ℕ) (S₁ S₂ : ℕ → Finset ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  T.filter (fun n => p.1 ∈ S₁ n ∧ p.2 ∈ S₂ n)

def crossAt (w₁ w₂ : ℕ) (S₁ S₂ : ℕ → Finset ℕ) (keep : ℕ × ℕ → Prop) (n : ℕ) : ℝ :=
  ∑ p ∈ ((S₁ n) ×ˢ (S₂ n)).filter keep, pointDeficit w₁ p.1 * pointDeficit w₂ p.2

/-- Exact reindexing by the two physical right endpoints. No independence
of the actual left witnesses is used, and target-dependent masks are kept. -/
theorem cross_deficit_exact {T R₁ R₂ : Finset ℕ} {S₁ S₂ : ℕ→Finset ℕ}
    (h1 : ∀ n ∈ T, S₁ n ⊆ R₁) (h2 : ∀ n ∈ T, S₂ n ⊆ R₂)
    (w₁ w₂ : ℕ) (keep : ℕ×ℕ→Prop) :
    (∑ n ∈ T,crossAt w₁ w₂ S₁ S₂ keep n) =
      ∑ p ∈ (R₁ ×ˢ R₂).filter keep,
        ((overlap T S₁ S₂ p).card:ℝ)* (pointDeficit w₁ p.1 * pointDeficit w₂ p.2) := by
  let B := (R₁ ×ˢ R₂).filter keep
  let f (p : ℕ×ℕ) := pointDeficit w₁ p.1*pointDeficit w₂ p.2
  have hEq (n : ℕ) (hn : n∈T) :
      (((S₁ n) ×ˢ (S₂ n)).filter keep) = B.filter (fun p => p.1∈S₁ n ∧ p.2∈S₂ n) := by
    ext p
    simp only [B,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hk⟩
      exact ⟨⟨⟨h1 n hn h₁,h2 n hn h₂⟩,hk⟩,h₁,h₂⟩
    · rintro ⟨⟨_,hk⟩,hp⟩
      exact ⟨hp,hk⟩
  calc
    _ = ∑ n ∈ T, ∑ p ∈ B, if p.1∈S₁ n ∧ p.2∈S₂ n then f p else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [crossAt,hEq n hn,sum_filter]
    _ = ∑ p ∈ B, ∑ n ∈ T, if p.1∈S₁ n ∧ p.2∈S₂ n then f p else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro p _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      rfl

theorem cross_all_eq_product (w₁ w₂ n : ℕ) (S₁ S₂ : ℕ→Finset ℕ) :
    crossAt w₁ w₂ S₁ S₂ (fun _ => True) n =
      JointDeficit w₁ (S₁ n) * JointDeficit w₂ (S₂ n) := by
  simp only [crossAt,filter_true,JointDeficit,pointDeficit,sum_product,mul_sum,sum_mul]
  exact sum_comm

theorem cross_partition (w₁ w₂ n : ℕ) (S₁ S₂ : ℕ→Finset ℕ) (keep : ℕ×ℕ→Prop) :
    crossAt w₁ w₂ S₁ S₂ keep n+crossAt w₁ w₂ S₁ S₂ (fun p => ¬keep p) n =
      JointDeficit w₁ (S₁ n) * JointDeficit w₂ (S₂ n) := by
  rw [←cross_all_eq_product]
  unfold crossAt
  rw [sum_filter_add_sum_filter_not,filter_true]

def shortLag (H : ℕ) (p : ℕ×ℕ) : Prop := p.2≤p.1+H ∧ p.1≤p.2+H

theorem short_lag_pair_card {A B : Finset ℕ} (H : ℕ) :
    (((A ×ˢ B).filter (shortLag H)).card)≤A.card*(2*H+1) := by
  let C (q : ℕ) := B.filter (fun r => shortLag H (q,r))
  have hEq : ((A ×ˢ B).filter (shortLag H)).card = ∑ q ∈ A,(C q).card := by
    have hu : (A.sigma C).map (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding = (A ×ˢ B).filter (shortLag H) := by
      ext p
      rcases p with ⟨q,r⟩
      simp only [C,Finset.mem_map,mem_sigma,mem_filter,mem_product]
      constructor
      · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,h⟩
        change (i,j)=(q,r) at h
        cases h
        exact ⟨⟨hi,hj.1⟩,hj.2⟩
      · rintro ⟨⟨hq,hr⟩,hH⟩
        exact ⟨⟨q,r⟩,⟨hq,hr,hH⟩,rfl⟩
    rw [←hu,card_map,card_sigma]
  rw [hEq]
  calc
    _ ≤ ∑ _q ∈ A, (2*H+1) := by
      apply sum_le_sum
      intro q _
      have hSub : C q ⊆ Icc (q-H) (q+H) := by
        intro r hr
        have h := (mem_filter.mp hr).2
        exact mem_Icc.mpr ⟨by dsimp [shortLag] at h; omega,h.1⟩
      refine (card_le_card hSub).trans ?_
      rw [Nat.card_Icc]
      omega
    _ = _ := by simp only [sum_const,nsmul_eq_mul,Nat.cast_id]

/-- Distinct wheel classes have no q₁=q₂ term. -/
theorem diagonal_empty_of_distinct_wheels {d b₁ b₂ : ℕ} (hB : b₁≠b₂)
    {A B : Finset ℕ} (ha : ∀ q∈A,q%d=b₁) (hb : ∀ q∈B,q%d=b₂) :
    ((A ×ˢ B).filter (fun p => p.1=p.2)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨q,r⟩ hp
  obtain ⟨h,m⟩ := mem_filter.mp hp
  obtain ⟨hq,hr⟩ := mem_product.mp h
  change q=r at m
  exact hB ((ha q hq).symm.trans (m ▸ hb r hr))

theorem short_piece_nonneg {w₁ w₂ n H : ℕ} {S₁ S₂ : ℕ→Finset ℕ}
    (hw1 : 5≤w₁) (hw2 : 5≤w₂) (h1 : ∀ q∈S₁ n,HardData w₁ q)
    (h2 : ∀ q∈S₂ n,HardData w₂ q) :
    0≤crossAt w₁ w₂ S₁ S₂ (shortLag H) n := by
  unfold crossAt
  apply sum_nonneg
  intro p hp
  obtain ⟨hq,hr⟩ := mem_product.mp (mem_filter.mp hp).1
  exact mul_nonneg (hard_point_deficit_bounds hw1 (h1 p.1 hq)).1
    (hard_point_deficit_bounds hw2 (h2 p.2 hr)).1

theorem short_piece_upper {w₁ w₂ n H X : ℕ} {S₁ S₂ : ℕ→Finset ℕ}
    (hw1 : 5≤w₁) (hw2 : 5≤w₂) (h1 : ∀ q∈S₁ n,HardData w₁ q)
    (h2 : ∀ q∈S₂ n,HardData w₂ q) (hR : S₁ n ⊆ range (X+1)) :
    crossAt w₁ w₂ S₁ S₂ (shortLag H) n ≤
      ((X:ℝ)+1)*(2*(H:ℝ)+1)*(2*Real.log 5)^2 := by
  let A := ((S₁ n) ×ˢ (S₂ n)).filter (shortLag H)
  let M := 2*Real.log (5:ℝ)
  have hM : 0≤M := by dsimp [M]; positivity
  have hSize : A.card≤(X+1)*(2*H+1) :=
    (short_lag_pair_card H).trans (Nat.mul_le_mul_right _
      ((card_le_card hR).trans_eq (card_range _)))
  calc
    _ ≤ ∑ _p ∈ A,M^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hq,hr⟩ := mem_product.mp (mem_filter.mp hp).1
      obtain ⟨_,ha⟩ := hard_point_deficit_bounds hw1 (h1 p.1 hq)
      obtain ⟨hb,hb'⟩ := hard_point_deficit_bounds hw2 (h2 p.2 hr)
      rw [pow_two]
      exact mul_le_mul ha hb' hb hM
    _ = (A.card:ℝ)*M^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hSize) (sq_nonneg _)

theorem short_piece_large_values {w₁ w₂ H X : ℕ} {T : Finset ℕ} {S₁ S₂ : ℕ→Finset ℕ}
    (hw1 : 5≤w₁) (hw2 : 5≤w₂) (h1 : ∀ n∈T,∀ q∈S₁ n,HardData w₁ q)
    (h2 : ∀ n∈T,∀ q∈S₂ n,HardData w₂ q) (hR : ∀ n∈T,S₁ n ⊆ range (X+1))
    (U : ℝ) :
    (((T.filter (fun n => U≤crossAt w₁ w₂ S₁ S₂ (shortLag H) n)).card):ℝ)*U≤
      (T.card:ℝ)*((X:ℝ)+1)*(2*(H:ℝ)+1)*(2*Real.log 5)^2 := by
  let F := T.filter (fun n => U≤crossAt w₁ w₂ S₁ S₂ (shortLag H) n)
  let cross := crossAt w₁ w₂ S₁ S₂ (shortLag H)
  calc
    _ = ∑ _n ∈ F,U := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ n ∈ F,cross n := sum_le_sum (fun n hn => (mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ T,cross n := sum_le_sum_of_subset_of_nonneg
      (filter_subset ..) (fun n hn _ => short_piece_nonneg hw1 hw2 (h1 n hn) (h2 n hn))
    _ ≤ ∑ _n ∈ T,((X:ℝ)+1)*(2*(H:ℝ)+1)*(2*Real.log 5)^2 :=
      sum_le_sum (fun n hn => short_piece_upper hw1 hw2 (h1 n hn) (h2 n hn) (hR n hn))
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end

end Chen39CompanionCrossDeficit

#print axioms Chen39CompanionCrossDeficit.cross_deficit_exact
#print axioms Chen39CompanionCrossDeficit.short_piece_large_values

