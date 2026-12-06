import Sol39ChenProof
import Chen39ThirdNecessary
import Chen39HardUnion

/-! A quantitative necessary alternative for the literal frozen 39ed window.
The local B-branch and pair injection come from Chen39HardUnion. The left
capacity is the genuine Chen-prime upper bound of Chen39ThirdNecessary.
-/

set_option autoImplicit false

namespace Chen39HardDichotomy

open Finset Filter Sol39ChenObstruction
open Chen39Third (ChenPrimesLE mem_chenPrimesLE)
open Chen39HardUnion (original_hard_residue_classes forced_B_anchor B_left_partner
  normalized_pair_capacity)
open scoped Classical Topology

noncomputable section

open private Sol39Chen.prime_residue_mod_six from Sol39ChenProof
open private Chen39Third.good_count_of_frozen from Chen39ThirdCapacity

/-- Branch A, in the cofactor coordinate q = 5*u - 8. -/
def aRights (X : ℕ) : Finset ℕ :=
  (range ((2*X+8)/5+1)).filter fun u =>
    u%6=5 ∧ u.Prime ∧ (5*u-8).Prime ∧ (5*u-2).Prime ∧ P2 (5*u-6)

/-- The common affine core for both partners in B. -/
def affineCore (X : ℕ) : Finset ℕ :=
  (range ((2*X+2)/5+1)).filter fun u =>
    u%6=5 ∧ u.Prime ∧ (5*u-2).Prime

/-- Branch B requires the true right prime q+6 and the actual right companion P₂. -/
def bRights (X : ℕ) : Finset ℕ :=
  (affineCore X).filter fun u => (5*u+4).Prime ∧ P2 (5*u+6)

def bIncidences (X : ℕ) : Finset (ℕ × ℕ) :=
  (Good X ×ˢ bRights X).filter fun z =>
    let v := (z.1+4)/5-z.2
    v∈affineCore X ∧ z.1+4=5*(z.2+v)

def bTargets (X : ℕ) : Finset ℕ := (bIncidences X).image Prod.fst

private theorem small_right_eq_five {q : ℕ} (hq : RightEndpoint q) (hsmall : q≤5) : q=5 := by
  have hq₂ := hq.1.1.two_le
  have hp := hq.1.1
  have hq₆ := hq.2.1
  interval_cases q
  · norm_num at hq₆
  · norm_num at hq₆
  · norm_num at hp
  · rfl

/-- A left endpoint of three forces the isolated target 16. Larger targets
with either endpoint at most five therefore lie in just the five-shift column. -/
private theorem small_left_eq_five {n p q : ℕ} (hn : n%30=16) (hn₁ : 16<n)
    (hpq : p+q=n) (hp : LeftEndpoint p) (hq : RightEndpoint q) (hsmall : p≤5) : p=5 := by
  have hCases : p=2 ∨ p=3 ∨ p=5 := by
    have hp₂ := hp.1.two_le
    have hp' := hp.1
    interval_cases p
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · norm_num at hp'
    · exact Or.inr (Or.inr rfl)
  rcases hCases with h₂|h₃|h₅
  · have hDiv : 2∣q := Nat.dvd_of_mod_eq_zero (by omega)
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hq.1.1).mp hDiv
    omega
  · obtain ⟨u,hu,he⟩ := forced_B_anchor (by omega : 5<q) (by omega : q%5=3) hq.1.2
    have hDiv : 3∣u := Nat.dvd_of_mod_eq_zero (by omega)
    have he' := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hu).mp hDiv
    omega
  · exact h₅

private theorem p2_five_mul {u : ℕ} (hu : u.Prime) : P2 (5*u) := by
  have h := (Nat.perm_primeFactorsList_mul (by decide : (5:ℕ)≠0) hu.ne_zero).length_eq
  simpa only [List.length_append,Nat.primeFactorsList_prime (by decide : Nat.Prime 5),
    Nat.primeFactorsList_prime hu,List.length_cons,List.length_nil] using h.le

/-- The counted B targets are genuine original representations with both
endpoints greater than five and with q congruent to three modulo five.
The certificate retains prime powers of exponent two in the P₂ conditions. -/
theorem b_target_is_original {X n : ℕ} (hn : n∈bTargets X) :
    n∈Good X ∧ ∃ p q : ℕ, 5<p ∧ 5<q ∧ p+q=n ∧ LeftEndpoint p ∧
      RightEndpoint q ∧ q%5=3 := by
  obtain ⟨⟨m,u⟩,hD,he⟩ := mem_image.mp hn
  change m=n at he
  subst m
  obtain ⟨hPair,hV,hSum⟩ := mem_filter.mp hD
  obtain ⟨hN,hU⟩ := mem_product.mp hPair
  let v := (n+4)/5-u
  let p := 5*v-2
  let q := 5*u-2
  change v∈affineCore X at hV
  change n+4=5*(u+v) at hSum
  obtain ⟨hUbase,ht,hh⟩ := mem_filter.mp hU
  obtain ⟨_,huMod,hu,huq⟩ := mem_filter.mp hUbase
  obtain ⟨_,hvMod,hv,hvp⟩ := mem_filter.mp hV
  have hu₅ : 5≤u := by omega
  have hv₅ : 5≤v := by omega
  have hp₂ : p+2=5*v := by dsimp only [p]; omega
  have hq₂ : q+2=5*u := by dsimp only [q]; omega
  have hq₆ : q+6=5*u+4 := by dsimp only [q]; omega
  have hq₈ : q+6+2=5*u+6 := by dsimp only [q]; omega
  exact ⟨hN,p,q,by dsimp only [p]; omega,by dsimp only [q]; omega,
    by dsimp only [p,q]; omega,⟨hvp,hp₂.symm ▸ p2_five_mul hv⟩,
    ⟨⟨huq,hq₂.symm ▸ p2_five_mul hu⟩,hq₆.symm ▸ ht,hq₈.symm ▸ hh⟩,
    by dsimp only [q]; omega⟩

/-- Both sides of the B pair are bounded in the normalized coordinate.
This uses the exact injection from Chen39HardUnion. -/
theorem b_target_capacity (X : ℕ) :
    (bTargets X).card ≤ (bRights X).card*(affineCore X).card := by
  refine card_image_le.trans (normalized_pair_capacity (bIncidences X) (bRights X) (affineCore X) ?_)
  intro w hw
  obtain ⟨hProd,hV,hSum⟩ := mem_filter.mp hw
  exact ⟨(mem_product.mp hProd).2,hV,hSum⟩

/-- Finite covering inequality for all original successful targets in the
class 16 mod 30. A uses the genuine Chen left capacity, the only small
endpoint column is the translate by five, and B counts genuine targets. -/
theorem good_card_le_branches {X : ℕ} (hX : 16≤X) :
    (Good X).card ≤ (ChenPrimesLE (2*X)).card*((aRights X).card+1)+(bTargets X).card := by
  let C := ChenPrimesLE (2*X)
  let A := (C ×ˢ aRights X).image (fun pu => pu.1+(5*pu.2-8))
  let Small := C.image (fun p => p+5)
  have hSub : Good X⊆(A∪Small)∪bTargets X := by
    intro n hn
    obtain ⟨hc,p,hpRange,hp,hq⟩ := mem_filter.mp hn
    obtain ⟨hWindow,hnMod⟩ := mem_filter.mp hc
    obtain ⟨hnLow,hnHi⟩ := mem_Icc.mp hWindow
    let q := n-p
    change RightEndpoint q at hq
    have hPN := Nat.lt_succ_iff.mp (mem_range.mp hpRange)
    have hsum : p+q=n := by dsimp only [q]; omega
    have hCL : p∈C := mem_chenPrimesLE.mpr ⟨by omega,hp⟩
    have hCR : q∈C := mem_chenPrimesLE.mpr ⟨by omega,hq.1⟩
    by_cases hpSmall : p≤5
    · have hp5 := small_left_eq_five hnMod (by omega) hsum hp hq hpSmall
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨q,hCR,by omega⟩))
    by_cases hqSmall : q≤5
    · have hq5 := small_right_eq_five hq hqSmall
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨p,hCL,by omega⟩))
    have hpLarge : 5<p := by omega
    have hqLarge : 5<q := by omega
    rcases original_hard_residue_classes (Or.inl (by omega)) hsum hp.1 hq.1.1 hq.2.1
      hpLarge hqLarge with hA|hB|hNo
    · have hl := lifted_of_representation hnMod hp.1 hpLarge hqLarge hq hsum
      rcases hl with ⟨a,he,hfirst⟩|⟨a,he,_⟩
      · let u := 6*a+5
        have hu₁ : 5*u-8=q := by dsimp only [u]; omega
        have hu₂ : 5*u-2=q+6 := by dsimp only [u]; omega
        have hu₃ : 5*u-6=q+2 := by dsimp only [u]; omega
        obtain ⟨_,_,hu,_⟩ := hfirst
        have hAu : u∈aRights X := mem_filter.mpr
          ⟨mem_range.mpr (by dsimp only [u]; omega),by dsimp only [u]; omega,
            hu,hu₁.symm ▸ hq.1.1,hu₂.symm ▸ hq.2.1,hu₃.symm ▸ hq.1.2⟩
        exact mem_union_left _ (mem_union_left _ (mem_image.mpr
          ⟨(p,u),mem_product.mpr ⟨hCL,hAu⟩,by change p+(5*u-8)=n; omega⟩))
      · omega
    · obtain ⟨u,hu,huEq⟩ := forced_B_anchor hqLarge hB hq.1.2
      obtain ⟨v,hv,hvp,hvEq,hScale⟩ := B_left_partner (by omega : n%5=1)
        hsum huEq hpLarge hp.1 hp.2
      have hp₆ := Sol39Chen.prime_residue_mod_six hp.1 (by omega) (by omega)
      have hq₆ := Sol39Chen.prime_residue_mod_six hq.1.1 (by omega) (by omega)
      have hvMod : v%6=5 := by omega
      have huMod : u%6=5 := by omega
      have huCore : u∈affineCore X := mem_filter.mpr
        ⟨mem_range.mpr (by omega),huMod,hu,by rw [show 5*u-2=q by omega]; exact hq.1.1⟩
      have hvCore : v∈affineCore X :=
        mem_filter.mpr ⟨mem_range.mpr (by omega),hvMod,hv,hvp⟩
      have huB : u∈bRights X := mem_filter.mpr ⟨huCore,
        by rw [show 5*u+4=q+6 by omega]; exact hq.2.1,
        by rw [show 5*u+6=q+6+2 by omega]; exact hq.2.2⟩
      refine mem_union_right _ (mem_image.mpr ⟨(n,u),?_,rfl⟩)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hn,huB⟩,by
        change ((n+4)/5-u)∈affineCore X ∧ n+4=5*(u+((n+4)/5-u))
        rw [show (n+4)/5-u=v by omega]
        exact ⟨hvCore,hScale⟩⟩
    · omega
  have hA : A.card≤C.card*(aRights X).card :=
    card_image_le.trans_eq (card_product _ _)
  have hSmall : Small.card≤C.card := card_image_le
  rw [Nat.mul_succ]
  calc
    _ ≤ ((A∪Small)∪bTargets X).card := card_le_card hSub
    _ ≤ (A∪Small).card+(bTargets X).card := card_union_le .. 
    _ ≤ (A.card+Small.card)+(bTargets X).card := Nat.add_le_add_right (card_union_le ..) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add hA hSmall) _

/-- The literal frozen bound forces a scale-by-scale branch alternative.
Either the first lifted triple count has the two-logarithm necessary size,
or there are linearly many original B-successes and the common core has
at least square-root size. The alternatives are allowed to vary with X. -/
theorem frozen_branch_dichotomy (h : Sol39Chen.FrozenRightBound) :
    ∃ c : ℝ, 0<c ∧ ∃ X₀ : ℕ, ∀ X≥X₀,
      c*Real.log (X:ℝ)^2/(1+Real.log (Real.log (X:ℝ))) ≤ ((aRights X).card:ℝ) ∨
      (X:ℝ)/480 ≤ ((bTargets X).card:ℝ) ∧
        (X:ℝ)/480 ≤ ((bRights X).card:ℝ)*((affineCore X).card:ℝ) ∧
        Real.sqrt ((X:ℝ)/480) ≤ ((affineCore X).card:ℝ) := by
  have hf : FrozenClaim := h
  obtain ⟨K,hK,hC⟩ := Chen39Third.chen_capacity_estimate
  refine ⟨1/(960*K),by positivity,eventually_atTop.mp ?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [Chen39Third.good_count_of_frozen hf,hC,eventually_ge_atTop (16:ℕ),
    hLog.eventually_ge_atTop (max 1 (960*K))] with X hGood hC hX hLg
  let L := Real.log (X:ℝ)
  let W := 1+Real.log L
  let N := ((aRights X).card:ℝ)
  let r := ((bRights X).card:ℝ)
  let k := ((affineCore X).card:ℝ)
  have hXp : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
  have hL₁ : 1≤L := (le_max_left _ _).trans hLg
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have hW : 0<W := by dsimp only [W]; linarith only [Real.log_nonneg hL₁]
  have hWL : W≤L := by dsimp only [W]; linarith only [Real.log_le_sub_one_of_pos hL]
  by_cases hB : (X:ℝ)/480≤((bTargets X).card:ℝ)
  · have hCap : ((bTargets X).card:ℝ)≤r*k := by
      dsimp only [r,k]
      exact_mod_cast b_target_capacity X
    have hRK : r≤k := Nat.cast_le.mpr (card_le_card (filter_subset ..))
    have hCap' : (X:ℝ)/480≤k^2 := (hB.trans hCap).trans (by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hRK (Nat.cast_nonneg _))
    exact Or.inr ⟨hB,hB.trans hCap,Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,hCap'⟩⟩
  · left
    have hCov : ((Good X).card:ℝ) ≤ (ChenPrimesLE (2*X)).card*(N+1)+(bTargets X).card := by
      dsimp only [N]
      exact_mod_cast good_card_le_branches hX
    have hA : (X:ℝ)/480≤((ChenPrimesLE (2*X)).card:ℝ)*(N+1) := by
      linarith only [lt_of_not_ge hB,hCov,hGood]
    have hN : 0≤N := Nat.cast_nonneg _
    have hQuant : L^2≤480*K*W*(N+1) := by
      apply le_of_mul_le_mul_left _ hXp
      have hLow := mul_le_mul_of_nonneg_right hA (sq_nonneg L)
      have hUp := mul_le_mul_of_nonneg_right hC (by linarith only [hN] : 0≤N+1)
      change _≤K*(X:ℝ)*W*(N+1) at hUp
      nlinarith only [hLow,hUp]
    have hFirst : L≤480*K*(N+1) := by
      apply le_of_mul_le_mul_left _ hL
      have h := hQuant.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hWL (by positivity : 0≤480*K))
        (by linarith only [hN] : 0≤N+1))
      nlinarith only [h]
    have hLarge : 960*K≤L := (le_max_right _ _).trans hLg
    have hN₁ : 1≤N := by
      apply le_of_mul_le_mul_left _ hK
      nlinarith only [hFirst,hLarge]
    have hFinal : L^2≤960*K*W*N := hQuant.trans (by
      have hNN : N+1≤2*N := by linarith only [hN₁]
      calc
        _ ≤ (480*K*W)*(2*N) := mul_le_mul_of_nonneg_left hNN (by positivity)
        _ = _ := by ring)
    change (1/(960*K))*L^2/W≤N
    apply (div_le_iff₀ hW).mpr
    rw [one_div,inv_mul_eq_div]
    apply (div_le_iff₀ (show 0<960*K by positivity)).mpr
    linarith only [hFinal]

end

end Chen39HardDichotomy

#print axioms Chen39HardDichotomy.b_target_is_original
#print axioms Chen39HardDichotomy.b_target_capacity
#print axioms Chen39HardDichotomy.good_card_le_branches
#print axioms Chen39HardDichotomy.frozen_branch_dichotomy
