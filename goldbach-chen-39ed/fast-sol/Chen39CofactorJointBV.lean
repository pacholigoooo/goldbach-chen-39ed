import Chen39CofactorBVWeight

namespace Chen39CofactorJointBV

open Finset FareyBrun ErdosStraus.BrunHooley GoldbachRoughFifth
open Chen39CofactorBrunWeights Chen39CofactorBVRows Chen39CofactorBVWeight
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000 in
/-- The fixed reduced wheel and both disjoint prime bands use the same BV
maximum. Each product of a small and a large divisor is paid only once. -/
theorem joint_box_remainders {m W a L U : ℕ} (ha : a < W) (haC : Nat.Coprime a W)
    (hLU : L ≤ U) (P : Fin m → Finset ℕ) (k : Fin m → ℕ) (S T G : Finset ℕ)
    (R : (p : ℕ) → Finset (ZMod p))
    (hR : ∀ p, (R p).card ≤ 5 ∧ ∀ v ∈ R p, v ≠ 0)
    (hP : ∀ j p, p ∈ P j → p.Prime ∧ Nat.Coprime W p)
    (hSep : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hSupp : ∀ f ∈ choices P k, selectedProduct f ∈ S)
    (hST : ∀ d ∈ S, ∀ e ∈ T, d.Coprime e)
    (hS₀ : ∀ d ∈ S, 0 < d)
    (hT : ∀ e ∈ T, Squarefree e ∧ ∀ p ∈ e.primeFactors, Nat.Coprime W p)
    (hG : ∀ d ∈ S, ∀ e ∈ T, d * e ∈ G) :
    let A := wheelRow W a L U
    let hit := fun (p u : ℕ) => (u : ZMod p) ∈ R p
    let g := primeLocalMass R
    let H := ((U : ℝ) - L) / W.totient
    (∑ e ∈ T, |(∑ u ∈ A.filter (fun u => ∀ p ∈ e.primeFactors, hit p u),
        bvPrimeWeight u * FareyBrun.box P
          (fun p => @ite ℝ (hit p u) (Classical.propDecidable (hit p u)) 1 0) k) -
      H * FareyBrun.box P g k * ∏ p ∈ e.primeFactors, g p|) ≤
        ∑ d ∈ G, (5 : ℝ) ^ d.primeFactors.card * classError L U (W * d) := by
  intro A hit g H
  let E := fun d : ℕ => (5 : ℝ) ^ d.primeFactors.card * classError L U (W * d)
  have hEN (d : ℕ) : 0 ≤ E d :=
    mul_nonneg (pow_nonneg (by norm_num) _) (classError_nonneg L U (W * d))
  have hB (e : ℕ) (he : e ∈ T) :
      |(∑ u ∈ A.filter (fun u => ∀ p ∈ e.primeFactors, hit p u),
        bvPrimeWeight u * FareyBrun.box P
          (fun p => @ite ℝ (hit p u) (Classical.propDecidable (hit p u)) 1 0) k) -
        H * FareyBrun.box P g k * ∏ p ∈ e.primeFactors, g p| ≤ ∑ d ∈ S, E (d * e) := by
    let U' := A.filter (fun u => ∀ p ∈ e.primeFactors, hit p u)
    let M := H * ∏ p ∈ e.primeFactors, g p
    rw [show H * FareyBrun.box P g k * (∏ p ∈ e.primeFactors, g p) = M * FareyBrun.box P g k by
      dsimp only [M]; ring]
    change |(∑ u ∈ U', bvPrimeWeight u * FareyBrun.box P
          (fun p => @ite ℝ (hit p u) (Classical.propDecidable (hit p u)) 1 0) k) -
      M * FareyBrun.box P g k| ≤ ∑ d ∈ S, E (d * e)
    have hRemainder : ∀ f ∈ choices P k,
        |intersectionMass U' bvPrimeWeight hit (selected f) -
          M * ∏ p ∈ selected f, g p| ≤ E (selectedProduct f * e) := by
      intro f hf
      let F := selected f
      let d := selectedProduct f
      have hd : d ∈ S := hSupp f hf
      have hSmall (p : ℕ) (hp : p ∈ F) : p.Prime ∧ Nat.Coprime W p := by
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
        exact hP j p ((mem_choices.mp hf j).1 hj)
      have hPD : d.primeFactors = F := Nat.primeFactors_prod (fun p hp => (hSmall p hp).1)
      have hE₀ : e ≠ 0 := (hT e he).1.ne_zero
      have hSep' : Disjoint F e.primeFactors := by
        rw [← hPD]
        exact (hST d hd e he).disjoint_primeFactors
      have hPr (p : ℕ) (hp : p ∈ F ∪ e.primeFactors) : p.Prime ∧ Nat.Coprime W p := by
        rcases mem_union.mp hp with hp | hp
        · exact hSmall p hp
        · exact ⟨Nat.prime_of_mem_primeFactors hp, (hT e he).2 p hp⟩
      have hJoint : intersectionMass U' bvPrimeWeight hit F =
          intersectionMass A bvPrimeWeight hit (F ∪ e.primeFactors) := by
        unfold intersectionMass
        refine sum_congr ?_ (fun _ _ => rfl)
        ext u
        simp only [U', mem_filter, mem_union]
        constructor
        · rintro ⟨⟨hu, hLarge⟩, hLow⟩
          exact ⟨hu, fun p hp => hp.elim (hLow p) (hLarge p)⟩
        · rintro ⟨hu, hAll⟩
          exact ⟨⟨hu, fun p hp => hAll p (Or.inr hp)⟩, fun p hp => hAll p (Or.inl hp)⟩
      have hProd : (F ∪ e.primeFactors).prod id = d * e := by
        rw [prod_union hSep']
        exact congrArg (d * ·) (Nat.prod_primeFactors_of_squarefree (hT e he).1)
      have hModel : M * (∏ p ∈ F, g p) = H * ∏ p ∈ F ∪ e.primeFactors, g p := by
        rw [prod_union hSep']
        dsimp only [M]
        ring
      have hWheel := wheel_row_intersection R (F ∪ e.primeFactors) (W := W) (L := L) (U := U)
        ha haC hLU hPr (fun p _ => (hR p).2)
      rw [hProd] at hWheel
      have hFactors : (d * e).primeFactors = F ∪ e.primeFactors := by
        rw [Nat.primeFactors_mul (hS₀ d hd).ne' hE₀, hPD]
      have hCoeff : (∏ p ∈ F ∪ e.primeFactors, ((R p).card : ℝ)) ≤
          (5 : ℝ) ^ (d * e).primeFactors.card := by
        calc
          _ ≤ ∏ _p ∈ F ∪ e.primeFactors, (5 : ℝ) :=
            prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p _ => by exact_mod_cast (hR p).1)
          _ = _ := by rw [hFactors]; simp
      change |intersectionMass U' bvPrimeWeight hit F - M * ∏ p ∈ F, g p| ≤ E (d * e)
      rw [hJoint, hModel]
      exact hWheel.trans (mul_le_mul_of_nonneg_right hCoeff (classError_nonneg L U (W * (d * e))))
    have hMean :=
      @weighted_box_mean (Fin m) ℕ (inferInstance : Fintype (Fin m))
        (inferInstance : DecidableEq (Fin m)) U' bvPrimeWeight P hit k g M
        (fun d => E (d * e)) (∑ d ∈ S, E (d * e)) (fun d => hEN (d * e))
        (fun j p hp => (hP j p hp).1) hSep S hSupp hRemainder (le_refl _)
    exact hMean

  have hMap : Set.InjOn (fun x : ℕ × ℕ => x.2 * x.1) (↑(T ×ˢ S) : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    obtain ⟨hxT, hxS⟩ := mem_product.mp hx
    obtain ⟨hyT, hyS⟩ := mem_product.mp hy
    obtain ⟨h1, h2⟩ := Chen39NonuniformCofactor.split_modulus_unique
      (hST x.2 hxS y.1 hyT) (hST y.2 hyS x.1 hxT) (hS₀ x.2 hxS) hxy
    exact Prod.ext h2 h1
  calc
    _ ≤ ∑ e ∈ T, ∑ d ∈ S, E (d * e) := sum_le_sum hB
    _ = ∑ x ∈ T ×ˢ S, E (x.2 * x.1) := by rw [sum_product]
    _ = ∑ d ∈ (T ×ˢ S).image (fun x : ℕ × ℕ => x.2 * x.1), E d := (sum_image hMap).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro d hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      obtain ⟨hxT, hxS⟩ := mem_product.mp hx
      exact hG x.2 hxS x.1 hxT) (fun d _ _ => hEN d)

#print axioms joint_box_remainders

end
end Chen39CofactorJointBV
