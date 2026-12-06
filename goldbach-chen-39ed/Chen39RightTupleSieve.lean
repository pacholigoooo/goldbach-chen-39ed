import Chen39RightTupleDensity

/-! A level-of-distribution test on an actual right array. Each test is one
residue class modulo a squarefree integer, independently of the target. -/

namespace Chen39RightTupleSieve

open Finset FareyBrun ErdosStraus.RoughEstimates ErdosStraus.BrunHooley
open ChenSquareSample ChenSquareSample.RoughModel Chen39CofactorBrunWeights Chen39RightTupleDensity
open scoped Classical
noncomputable section

open private ChenSixRoughWindow.six_rank_tail from ChenSixRoughWindow
open private ChenSquareSample.RoughModel.primes_eq from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

def regularPrimes (Z : ℕ) := Z.primesLE.filter fun p => 7 < p

def residueVector (s : Finset ℕ) (q : ℕ) : (p : s) → ZMod p.val := fun _ => q

def classMass (s : Finset ℕ) := ∏ p ∈ s, ((p:ℝ) - (anchor p).card)⁻¹

def ProgressionErrors (A : Finset ℕ) (Z W : ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ s ⊆ regularPrimes Z, (∏ p ∈ s, p) ≤ W → ∀ v : (p:s) → ZMod p.val,
    (∀ p, v p ∉ anchor p.val) →
    |((A.filter (fun q => residueVector s q = v)).card:ℝ) - (A.card:ℝ)*classMass s| ≤ e (∏ p ∈ s,p)

def remainder (W : ℕ) (e : ℕ → ℝ) := ∑ d ∈ Icc 1 W, (2:ℝ)^d.primeFactors.card * e d

theorem intersection_error {A s : Finset ℕ} {Z W T : ℕ} {e : ℕ → ℝ}
    (h : ProgressionErrors A Z W e) (hs : s ⊆ regularPrimes Z) (hW : (∏ p ∈ s,p) ≤ W)
    (he : ∀ d, 0 ≤ e d) :
    |intersectionMass A (fun _ => 1) (fun p q => (q:ZMod p) ∈ extra T p) s -
      (A.card:ℝ) * ∏ p ∈ s, conditionalMass T p| ≤ 2^s.card * e (∏ p ∈ s,p) := by
  let V := Fintype.piFinset fun p:s => extra T p.val
  let u := fun v : ((p:s) → ZMod p.val) => ((A.filter (fun q => residueVector s q = v)).card:ℝ)
  have hcard : V.card = ∏ p ∈ s, (extra T p).card :=
    (Fintype.card_piFinset (fun p:s => extra T p.val)).trans (prod_coe_sort s (fun p : ℕ => (extra T p).card))
  have hFilt : (A.filter (fun q => residueVector s q ∈ V)) =
      A.filter (fun q => ∀ p ∈ s, (q:ZMod p) ∈ extra T p) := by
    ext q
    simp only [V,mem_filter,Fintype.mem_piFinset,residueVector,Subtype.forall]
  have hsum : intersectionMass A (fun _ => 1) (fun p q => (q:ZMod p) ∈ extra T p) s =
      ∑ v ∈ V, u v := by
    simp only [intersectionMass,sum_const,nsmul_eq_mul,mul_one]
    rw [← hFilt,← sum_card_fiberwise_eq_card_filter]
    push_cast
    rfl
  have hmodel : (A.card:ℝ) * (∏ p ∈ s, conditionalMass T p) =
      ∑ _v ∈ V, (A.card:ℝ)*classMass s := by
    simp only [sum_const,nsmul_eq_mul,hcard,Nat.cast_prod,conditionalMass,classMass,
      div_eq_mul_inv,prod_mul_distrib]
    ring
  have hb : (V.card:ℝ) ≤ (2:ℝ)^s.card := by
    rw [hcard,Nat.cast_prod,← prod_const]
    apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    intro p _
    exact_mod_cast (counts T p).2.2
  rw [hsum,hmodel,← sum_sub_distrib]
  calc
    _ ≤ ∑ v ∈ V, |u v - (A.card:ℝ)*classMass s| := abs_sum_le_sum_abs .. 
    _ ≤ ∑ _v ∈ V, e (∏ p ∈ s,p) := by
      apply sum_le_sum
      intro v hv
      exact h s hs hW v (fun p => (mem_sdiff.mp (Fintype.mem_piFinset.mp hv p)).2)
    _ = (V.card:ℝ) * e (∏ p ∈ s,p) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (he _)

private theorem good_wheel (Z : ℕ) : FareyBrun.good 210 Z = regularPrimes Z := by
  rw [FareyBrun.good,ChenSquareSample.RoughModel.primes_eq]
  ext p
  simp only [regularPrimes,mem_filter]
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨hp,?_⟩
    have hp' := Nat.prime_of_mem_primesLE hp
    by_contra! hl
    interval_cases p <;> first | exact hn (by decide) | norm_num at hp'
  · rintro ⟨hp,h7⟩
    refine ⟨hp,?_⟩
    have hp' := Nat.prime_of_mem_primesLE hp
    intro hd
    change p ∣ (2*3*5)*7 at hd
    simp only [hp'.dvd_mul] at hd
    rcases hd with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

def survivors (A : Finset ℕ) (T Z : ℕ) := A.filter fun q =>
  ∀ p ∈ regularPrimes Z, (q:ZMod p) ∉ extra T p

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
theorem filtered_count (A : Finset ℕ) (T Z : ℕ) (hz : 2 ≤ Z) (e : ℕ → ℝ)
    (he : ∀ d, 0 ≤ e d) (hAP : ProgressionErrors A Z (Z^(8*(256+2))) e) :
    (A.card:ℝ) * (∏ p ∈ Z.primesLE, (1-conditionalMass T p)) / 2 -
      (1+2*(FareyBrun.blockCount Z:ℝ))*remainder (Z^(8*(256+2))) e ≤ ((survivors A T Z).card:ℝ) := by
  let m := FareyBrun.blockCount Z
  let P := fun j : Fin m => FareyBrun.blocks 210 Z j.val
  let r := fun j : Fin m => FareyBrun.rank 256 j.val
  let W := Z^(8*(256+2))
  let g := conditionalMass T
  let hit := fun (p q : ℕ) => (q : ZMod p) ∈ extra T p
  let D := remainder W e
  have hCov : univ.biUnion P = regularPrimes Z := (FareyBrun.block_cover 210 Z hz).trans (good_wheel Z)
  have hSep : Pairwise (fun i j => Disjoint (P i) (P j)) := FareyBrun.block_disjoint 210 Z hz
  have hpP (j : Fin m) (p : ℕ) (hp : p ∈ P j) : p.Prime := FareyBrun.blocks_prime 210 Z j p hp
  have hG (j : Fin m) (p : ℕ) (hp : p ∈ P j) : 0 ≤ g p ∧ g p ≤ 4/5 :=
    ⟨(conditional_bounds (T:=T) (hpP j p hp)).1, (conditional_bounds (T:=T) (hpP j p hp)).2.1⟩
  have hM (j : Fin m) : (∑ p ∈ P j, g p) ≤ 24 := calc
    _ ≤ ∑ p ∈ P j, 2 * (2 / (p:ℝ)) := by
      apply sum_le_sum
      intro p hp
      exact (conditional_bounds (T:=T) (hpP j p hp)).2.2.trans_eq (by ring)
    _ ≤ 24 := by rw [← mul_sum]; linarith only [FareyBrun.block_mass 210 Z j.val hz]
  have hRound (k : Fin m → ℕ) (hk : ∀ j, k j ≤ 2*r j+1) :
      |(∑ q ∈ A, (1:ℝ)*box P (fun p => @ite ℝ (hit p q) (Classical.propDecidable _) 1 0) k) -
        (A.card:ℝ)*box P g k| ≤ D := by
    let E := fun d : ℕ => (2:ℝ)^d.primeFactors.card * e d
    have hW (f) (hf : f ∈ choices P k) : selectedProduct f ≤ W := by
      exact_mod_cast FareyBrun.rank_support 256 P hSep (z:=(Z:ℝ))
        (by exact_mod_cast (by omega : 1 ≤ Z)) (fun j p hp => (mem_filter.mp hp).2.2) k hk hf
    have hSup (f) (hf : f ∈ choices P k) : selectedProduct f ∈ Icc 1 W :=
      mem_Icc.mpr ⟨selectedProduct_pos hpP hf,hW f hf⟩
    have hErr (f) (hf : f ∈ choices P k) :
        |intersectionMass A (fun _ => 1) hit (selected f) -
          (A.card:ℝ) * ∏ p ∈ selected f, g p| ≤ E (selectedProduct f) := by
      have hsel : selected f ⊆ regularPrimes Z := by
        intro p hp
        obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
        rw [← hCov]
        exact mem_biUnion.mpr ⟨j,mem_univ _,(mem_choices.mp hf j).1 hj⟩
      have hii := intersection_error (T:=T) hAP hsel (hW f hf) he
      simpa only [E,selectedProduct,Nat.primeFactors_prod (selected_primes hpP hf)] using hii
    have hSum : (∑ d ∈ Icc 1 W,E d) ≤ D := le_rfl
    have hNon (d : ℕ) : 0 ≤ E d := mul_nonneg (by positivity) (he d)
    have hRaw := weighted_box_mean A (fun _ => 1) P hit k g (A.card:ℝ) E D hNon hpP hSep
      (Icc 1 W) hSup hErr hSum
    exact hRaw
  have hLo := weighted_lower A (fun _ => 1) (fun _ _ => zero_le_one) P hit r g (Nat.cast_nonneg A.card)
    (fun j p hp => ⟨(hG j p hp).1,(hG j p hp).2.trans_lt (by norm_num)⟩)
    (ChenSixRoughWindow.six_rank_tail P g hG hM) hRound
  let V := ∏ p ∈ Z.primesLE, (1-g p)
  have hProd : (∏ j, ∏ p ∈ P j, (1-g p)) = V := by
    rw [← prod_biUnion (hSep.set_pairwise _),hCov]
    apply prod_subset (filter_subset ..)
    intro p hp hno
    have h7 : ¬ 7 < p := fun hl => hno (mem_filter.mpr ⟨hp,hl⟩)
    simp [g,conditionalMass,extra,anchor,QuantRowsToJoint39FourMoment.rightRoots,h7]
  have hV : 0 ≤ V := prod_nonneg (fun p hp =>
    sub_nonneg.mpr ((conditional_bounds (T:=T) (Nat.prime_of_mem_primesLE hp)).2.1.trans (by norm_num)))
  have hexp : Real.exp (1/16) ≤ 4 := (Real.exp_le_exp.mpr (by norm_num : (1:ℝ)/16 ≤ 1)).trans
    (by linarith only [Real.exp_one_lt_d9])
  have hhalf : (1:ℝ)/2 ≤ 1-1/16*Real.exp (1/16) := by linarith only [hexp]
  rw [hProd,hCov,Fintype.card_fin] at hLo
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhalf hV) (Nat.cast_nonneg A.card)
  have hMain : (A.card:ℝ)*V/2 ≤ (A.card:ℝ) * (V*(1-1/16*Real.exp (1/16))) := calc
    _ = (A.card:ℝ) * (V * (1/2)) := by ring
    _ ≤ _ := hh
  change (A.card:ℝ)*V/2 - (1+2*(m:ℝ))*D ≤ _
  apply (sub_le_sub_right hMain _).trans
  simpa only [siftedMass,hit,survivors,sum_const,nsmul_eq_mul,mul_one] using hLo

#print axioms intersection_error
#print axioms filtered_count

end
end Chen39RightTupleSieve
