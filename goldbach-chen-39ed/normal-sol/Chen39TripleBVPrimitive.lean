import Conjectures.Goldbach.RoughFifthMass

/-! Character means for the bilinear convolution in the reverse sieve. -/

namespace Chen39TripleBVPrimitive

open Finset OAI.LargePrimeGaps
open scoped Classical

private theorem sequenceSize_le_sqrt {M : ℕ} (a : Fin M → ℂ)
    (ha : ∀ m, ‖a m‖ ≤ 1) : sequenceSize a ≤ Real.sqrt M := by
  apply (sq_le_sq₀ (sequenceSize_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [sequenceSize_sq, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ M)]
  calc
    _ ≤ ∑ _m : Fin M, (1 : ℝ) := sum_le_sum fun m _ => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (ha m) 2
    _ = _ := by simp

/-- The existing triangular large sieve applies with literal bounded
coefficients, without using the special coefficients of Vaughan's identity. -/
theorem hyperbolaBlock_primitive_mean (Q X D E k : ℕ) (hD : 0 < D)
    (hk : X / D + 1 ≤ 2 ^ k) (a b : ℕ → ℂ)
    (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) :
    primitiveCharacterMean Q (fun _ χ => ‖hyperbolaBlock X D E a b χ‖) ≤
      ((k : ℝ) + 1) * sieveBilinearConstant Q E (X / D + 1) *
        Real.sqrt E * Real.sqrt ((X / D + 1 : ℕ) : ℝ) := by
  simp_rw [hyperbolaBlock_eq_triangle X D E hD]
  let A : Fin E → ℂ := sequenceMask (fun m : Fin E => D ≤ m.val) (fun m => a m.val)
  let B : Fin (X / D + 1) → ℂ := fun n => b n.val
  have hA : sequenceSize A ≤ Real.sqrt E := (sequenceMask_size_le _ _).trans
    (sequenceSize_le_sqrt _ (fun i => ha i.val))
  have hB : sequenceSize B ≤ Real.sqrt ((X / D + 1 : ℕ) : ℝ) :=
    sequenceSize_le_sqrt _ (fun i => hb i.val)
  refine (triangular_primitive_mean_le Q E (X / D + 1) k hk A B _).trans ?_
  apply mul_le_mul ?_ hB (sequenceSize_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) (sieveBilinearConstant_nonneg _ _ _))
      (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left hA
    (mul_nonneg (by positivity) (sieveBilinearConstant_nonneg _ _ _))

private theorem hyperbolaBlock_skip {q X T j : ℕ} (a b : ℕ → ℂ)
    (ha : ∀ m ≤ T, a m = 0) (hb : ∀ n ≤ T, b n = 0)
    (h : ¬ (T + 1 < 2 ^ (j + 1) ∧ T < X / 2 ^ j)) (χ : DirichletCharacter ℂ q) :
    hyperbolaBlock X (2 ^ j) (2 ^ (j + 1)) a b χ = 0 := by
  unfold hyperbolaBlock
  apply sum_eq_zero
  intro m hm
  obtain ⟨hm₁, hm₂⟩ := mem_Ico.mp hm
  by_cases hT : m ≤ T
  · simp [ha m hT]
  · have hLeft : T + 1 < 2 ^ (j + 1) := by omega
    have hRight : X / 2 ^ j ≤ T := le_of_not_gt (fun ht => h ⟨hLeft, ht⟩)
    have hDiv := (Nat.div_le_div_left hm₁ (by positivity : 0 < (2 : ℕ) ^ j)).trans hRight
    have hZero : (∑ n ∈ range (X / m + 1), b n * χ (n : ZMod q)) = 0 := by
      apply sum_eq_zero
      intro n hn
      have hnT : n ≤ T := (Nat.le_of_lt_succ (mem_range.mp hn)).trans hDiv
      rw [hb n hnT, zero_mul]
    rw [hZero, mul_zero]

/-- Dyadic large sieve for a convolution of two sequences supported above T. -/
theorem convolution_primitive_mean (Q X T k : ℕ) (hk : X + 1 ≤ 2 ^ k)
    (f g : ArithmeticFunction ℝ) (hf : ∀ m ≤ T, f m = 0) (hg : ∀ n ≤ T, g n = 0)
    (hF : ∀ m, |f m| ≤ 1) (hG : ∀ n, |g n| ≤ 1) :
    primitiveCharacterMean Q (fun _ χ => ‖arithmeticCharacterSum X (f * g) χ‖) ≤
      (k : ℝ) * ((k : ℝ) + 1) * vaughanBilinearBound Q X T := by
  let J := (range k).filter (fun j => T + 1 < 2 ^ (j + 1) ∧ T < X / 2 ^ j)
  let a : ℕ → ℂ := fun m => (f m : ℂ)
  let b : ℕ → ℂ := fun n => (g n : ℂ)
  have hA m : ‖a m‖ ≤ 1 := by simpa [a, Complex.norm_real, Real.norm_eq_abs] using hF m
  have hB n : ‖b n‖ ≤ 1 := by simpa [b, Complex.norm_real, Real.norm_eq_abs] using hG n
  have hcut {q : ℕ} (χ : DirichletCharacter ℂ q) :
      arithmeticCharacterSum X (f * g) χ =
        ∑ j ∈ J, hyperbolaBlock X (2 ^ j) (2 ^ (j + 1)) a b χ := by
    rw [arithmeticCharacterSum_convolution_dyadic X k hk]
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj hNot
    exact hyperbolaBlock_skip a b (fun m hm => by simp [a, hf m hm])
      (fun n hn => by simp [b, hg n hn]) (fun h => hNot (mem_filter.mpr ⟨hj, h⟩)) χ
  calc
    _ ≤ primitiveCharacterMean Q (fun _ χ =>
        ∑ j ∈ J, ‖hyperbolaBlock X (2 ^ j) (2 ^ (j + 1)) a b χ‖) :=
      primitiveCharacterMean_mono (fun _ χ => by rw [hcut]; exact norm_sum_le _ _)
    _ = ∑ j ∈ J, primitiveCharacterMean Q (fun _ χ =>
        ‖hyperbolaBlock X (2 ^ j) (2 ^ (j + 1)) a b χ‖) := primitiveCharacterMean_sum Q J _
    _ ≤ ∑ _j ∈ J, ((k : ℝ) + 1) * vaughanBilinearBound Q X T := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hl, hr⟩ := (mem_filter.mp hj).2
      have hkj : X / (2 ^ j) + 1 ≤ 2 ^ k :=
        (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans hk
      refine (hyperbolaBlock_primitive_mean Q X _ _ k (by positivity) hkj a b hA hB).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [mul_assoc] using vaughan_active_bilinear_bound Q X T j hl hr) (by positivity)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      have hcard : (J.card : ℝ) ≤ k := by
        exact_mod_cast (card_le_card (filter_subset _ _ : J ⊆ range k)).trans_eq (card_range k)
      exact mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (by positivity) (vaughanBilinearBound_nonneg _ _ _))

noncomputable def primitiveStockAbs (X : ℕ) (f : ArithmeticFunction ℝ) (d : ℕ) : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive,
    ‖arithmeticCharacterSum X f χ‖

private theorem primitiveStockAbs_nonneg (X : ℕ) (f : ArithmeticFunction ℝ) (d : ℕ) :
    0 ≤ primitiveStockAbs X f d := sum_nonneg fun _ _ => norm_nonneg _

/-- The saving from dividing the large-sieve mean by the conductor radius.
All primitive conductors in the interval are included. -/
theorem primitive_convolution_conductor_band (Q X T k D : ℕ) (hD : 1 ≤ D)
    (hQ : 2 * D ≤ Q) (hk : X + 1 ≤ 2 ^ k) (f g : ArithmeticFunction ℝ)
    (hf : ∀ m ≤ T, f m = 0) (hg : ∀ n ≤ T, g n = 0)
    (hF : ∀ m, |f m| ≤ 1) (hG : ∀ n, |g n| ≤ 1) :
    (∑ d ∈ Ioc D (2 * D), primitiveStockAbs X (f * g) d / (d.totient : ℝ)) ≤
      (k : ℝ) * ((k : ℝ) + 1) *
        (4 * (X : ℝ) / (D : ℝ) + 16 * Real.sqrt (conductorHarmonicBound Q) *
          (X : ℝ) / Real.sqrt ((T + 1 : ℕ) : ℝ) +
          4 * (Q : ℝ) * conductorHarmonicBound Q * Real.sqrt X) := by
  have hDr : 0 < (D : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le hD
  have hSub : Ioc D (2 * D) ⊆ Icc 1 (2 * D) := by
    intro d hd
    exact mem_Icc.mpr ⟨hD.trans (mem_Ioc.mp hd).1.le, (mem_Ioc.mp hd).2⟩
  apply (mul_le_mul_iff_right₀ hDr).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ Ioc D (2 * D), (d : ℝ) / (d.totient : ℝ) * primitiveStockAbs X (f * g) d := by
      apply sum_le_sum
      intro d hd
      have hh : (D : ℝ) ≤ d := by exact_mod_cast (mem_Ioc.mp hd).1.le
      calc
        _ ≤ (d : ℝ) * (primitiveStockAbs X (f * g) d / (d.totient : ℝ)) :=
          mul_le_mul_of_nonneg_right hh
            (div_nonneg (primitiveStockAbs_nonneg _ _ _) (Nat.cast_nonneg _))
        _ = _ := by ring
    _ ≤ ∑ d ∈ Icc 1 (2 * D), (d : ℝ) / (d.totient : ℝ) * primitiveStockAbs X (f * g) d :=
      sum_le_sum_of_subset_of_nonneg hSub fun d _ _ =>
        mul_nonneg (by positivity) (primitiveStockAbs_nonneg _ _ _)
    _ = primitiveCharacterMean (2 * D) (fun _ χ => ‖arithmeticCharacterSum X (f * g) χ‖) := by
      rw [sum_Icc_one_eq_sum_fin]
      rfl
    _ ≤ (k : ℝ) * ((k : ℝ) + 1) * vaughanBilinearBound (2 * D) X T :=
      convolution_primitive_mean (2 * D) X T k hk f g hf hg hF hG
    _ ≤ _ := (mul_le_mul_of_nonneg_left (vaughanBilinearBound_doubling Q X T D hD hQ)
      (by positivity : 0 ≤ (k : ℝ) * ((k : ℝ) + 1))).trans_eq (by ring)

/-- Keep the terms coprime to the quotient of the character level by its conductor. -/
noncomputable def coprimeCut (k : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n.Coprime k then f n else 0, by simp⟩

-- The following change-of-level argument follows ChenOppositeShifts, Apache-2.0.
private theorem changeLevel_apply_nat {d q : ℕ} [NeZero q] (hd : d ∣ q)
    (ψ : DirichletCharacter ℂ d) (n : ℕ) :
    DirichletCharacter.changeLevel hd ψ (n : ZMod q) =
      if n.Coprime (q / d) then ψ (n : ZMod d) else 0 := by
  have hq : d * (q / d) = q := Nat.mul_div_cancel' hd
  by_cases hn : n.Coprime q
  · have hk : n.Coprime (q / d) := (Nat.coprime_mul_iff_right.mp (hq ▸ hn)).2
    rw [ite_eq_left hk, ← ZMod.coe_unitOfCoprime n hn, DirichletCharacter.changeLevel_eq_cast_of_dvd,
      ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd]
  · rw [MulChar.map_nonunit _ (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))]
    by_cases hk : n.Coprime (q / d)
    · rw [ite_eq_left hk]
      have hnd : ¬n.Coprime d := fun h => hn (hq ▸ Nat.coprime_mul_iff_right.mpr ⟨h, hk⟩)
      exact (MulChar.map_nonunit _ (fun h => hnd ((ZMod.isUnit_iff_coprime n d).mp h))).symm
    · rw [ite_eq_right hk]

theorem convolution_characterSum_primitive {q : ℕ} [NeZero q] (X : ℕ)
    (f g : ArithmeticFunction ℝ) (χ : DirichletCharacter ℂ q) :
    arithmeticCharacterSum X (f * g) χ =
      arithmeticCharacterSum X (coprimeCut (q / χ.conductor) f * coprimeCut (q / χ.conductor) g)
        χ.primitiveCharacter := by
  have hf (F : ArithmeticFunction ℝ) (n : ℕ) :
      (F n : ℂ) * χ (n : ZMod q) =
        ((coprimeCut (q / χ.conductor) F) n : ℂ) * χ.primitiveCharacter (n : ZMod χ.conductor) := by
    have he := changeLevel_apply_nat χ.conductor_dvd_level χ.primitiveCharacter n
    rw [DirichletCharacter.changeLevel_primitiveCharacter] at he
    rw [he]
    change (F n : ℂ) * (if n.Coprime (q / χ.conductor) then χ.primitiveCharacter
      (n : ZMod χ.conductor) else 0) =
      ((if n.Coprime (q / χ.conductor) then F n else 0 : ℝ) : ℂ) *
        χ.primitiveCharacter (n : ZMod χ.conductor)
    by_cases h : n.Coprime (q / χ.conductor)
    · rw [ite_eq_left h, ite_eq_left h]
    · simp [h]
  simp only [arithmeticCharacterSum_convolution, hf]

noncomputable def highStockAbs (P X : ℕ) (f : ArithmeticFunction ℝ) (q : ℕ) : ℝ :=
  ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => P < χ.conductor),
    ‖arithmeticCharacterSum X f χ‖

/-- The cutoff concerns the conductor itself and includes smooth conductors
larger than P. There is no restriction on its largest prime factor. -/
theorem high_conductor_strip {q : ℕ} [NeZero q] (P X : ℕ) (f g : ArithmeticFunction ℝ) :
    highStockAbs P X (f * g) q ≤ ∑ d ∈ q.divisors.filter (P < ·),
      primitiveStockAbs X (coprimeCut (q / d) f * coprimeCut (q / d) g) d := by
  let i (χ : DirichletCharacter ℂ q) : Sigma (DirichletCharacter ℂ) :=
    ⟨χ.conductor, χ.primitiveCharacter⟩
  let S := (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => P < χ.conductor)
  let D := (q.divisors.filter (P < ·)).sigma
    fun d => (univ : Finset (DirichletCharacter ℂ d)).filter DirichletCharacter.IsPrimitive
  let mass (a : Sigma (DirichletCharacter ℂ)) :=
    ‖arithmeticCharacterSum X (coprimeCut (q / a.1) f * coprimeCut (q / a.1) g) a.2‖
  let lift (a : Sigma (DirichletCharacter ℂ)) : DirichletCharacter ℂ q :=
    if ha : a.1 ∣ q then DirichletCharacter.changeLevel ha a.2 else 1
  have hLift (χ : DirichletCharacter ℂ q) : lift (i χ) = χ := by
    dsimp [lift, i]
    rw [dite_eq_left χ.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
  have hinj : Function.Injective i := fun a b hab => by simpa only [hLift] using congrArg lift hab
  have hSub : S.image i ⊆ D := by
    intro a ha
    obtain ⟨χ, hχ, rfl⟩ := mem_image.mp ha
    exact mem_sigma.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, NeZero.ne q⟩, (mem_filter.mp hχ).2⟩,
      mem_filter.mpr ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩⟩
  calc
    _ = ∑ a ∈ S.image i, mass a := by
      rw [sum_image (fun _ _ _ _ h => hinj h)]
      apply sum_congr rfl
      intro χ _
      exact congrArg norm (convolution_characterSum_primitive X f g χ)
    _ ≤ ∑ a ∈ D, mass a := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => norm_nonneg _)
    _ = _ := by
      rw [show D = _ from rfl, sum_sigma]
      rfl

theorem high_conductor_all_moduli (P Q X : ℕ) (f g : ArithmeticFunction ℝ) :
    (∑ q ∈ Icc 1 Q, highStockAbs P X (f * g) q / (q.totient : ℝ)) ≤
      ∑ k ∈ Icc 1 Q, (1 : ℝ) / (k.totient : ℝ) *
        ∑ d ∈ Ioc P Q, primitiveStockAbs X (coprimeCut k f * coprimeCut k g) d / (d.totient : ℝ) := by
  let A := (Icc 1 Q).sigma fun q : ℕ => q.divisors.filter (P < ·)
  let B := Icc 1 Q ×ˢ Ioc P Q
  let idx (x : (q : ℕ) × ℕ) : ℕ × ℕ := (x.1 / x.2, x.2)
  let s (k d : ℕ) := primitiveStockAbs X (coprimeCut k f * coprimeCut k g) d
  let v (i : ℕ × ℕ) := (1 : ℝ) / (i.1.totient : ℝ) * (s i.1 i.2 / (i.2.totient : ℝ))
  have hm {x : (q : ℕ) × ℕ} (hx : x ∈ A) : 0 < x.1 ∧ x.1 ≤ Q ∧ P < x.2 ∧ x.2 ∣ x.1 := by
    obtain ⟨h₁, h₂⟩ := mem_sigma.mp hx
    exact ⟨(mem_Icc.mp h₁).1, (mem_Icc.mp h₁).2, (mem_filter.mp h₂).2,
      (Nat.mem_divisors.mp (mem_filter.mp h₂).1).1⟩
  have hinj : Set.InjOn idx ↑A := by
    rintro ⟨q, d⟩ hq ⟨q', d'⟩ hq' h
    obtain rfl : d = d' := congrArg Prod.snd h
    have hdiv : q / d = q' / d := congrArg Prod.fst h
    have hd := Nat.div_mul_cancel (hm hq).2.2.2
    have hd' := Nat.div_mul_cancel (hm hq').2.2.2
    have he : q = q' := hd.symm.trans ((congrArg (· * d) hdiv).trans hd')
    subst q'
    rfl
  have himage (x : (q : ℕ) × ℕ) (hx : x ∈ A) : idx x ∈ B := by
    obtain ⟨hq, hqQ, hP, hd⟩ := hm hx
    have hdq := Nat.le_of_dvd hq hd
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hdq (by omega),
      (Nat.div_le_self _ _).trans hqQ⟩, mem_Ioc.mpr ⟨hP, hdq.trans hqQ⟩⟩
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors.filter (P < ·), s (q / d) d) / (q.totient : ℝ) := by
      apply sum_le_sum
      intro q hq
      let : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
      exact div_le_div_of_nonneg_right (high_conductor_strip P X f g) (by positivity)
    _ = ∑ x ∈ A, s (x.1 / x.2) x.2 / (x.1.totient : ℝ) := by
      rw [show A = _ from rfl, sum_sigma]
      simp only [sum_div]
    _ ≤ ∑ i ∈ B, v i := by
      apply sum_le_sum_of_injOn idx hinj (image_subset_iff.mpr himage)
      · intro x hx
        have hdiv := (hm hx).2.2.2
        have hc := Nat.totient_super_multiplicative (x.1 / x.2) x.2
        rw [Nat.div_mul_cancel hdiv] at hc
        have hk := Nat.div_pos (Nat.le_of_dvd (hm hx).1 hdiv) (by have := (hm hx).2.2.1; omega)
        have hd : 0 < x.2 := by have := (hm hx).2.2.1; omega
        have hden : (0 : ℝ) < ((x.1 / x.2).totient : ℝ) * (x.2.totient : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr hk) (Nat.totient_pos.mpr hd)
        refine (div_le_div_of_nonneg_left (primitiveStockAbs_nonneg _ _ _) hden
          (by exact_mod_cast hc)).trans_eq ?_
        dsimp [v, idx, s]
        ring
      · intro i _ _
        exact mul_nonneg (by positivity)
          (div_nonneg (primitiveStockAbs_nonneg _ _ _) (by positivity))
    _ = _ := by simp only [B, sum_product, v, mul_sum, s]

private theorem coprimeCut_zero (k : ℕ) (f : ArithmeticFunction ℝ) {m : ℕ}
    (hm : f m = 0) : coprimeCut k f m = 0 := by simp [coprimeCut, hm]

private theorem coprimeCut_bound (k : ℕ) (f : ArithmeticFunction ℝ) {m : ℕ}
    (hm : |f m| ≤ 1) : |coprimeCut k f m| ≤ 1 := by
  change |if m.Coprime k then f m else 0| ≤ 1
  by_cases h : m.Coprime k
  · rwa [ite_eq_left h]
  · norm_num [h]

/-- Uniform high-conductor bound after all imprimitive lifts and dyadic
conductor bands. Both the cutoff and upper limit are powers of two. -/
theorem high_conductor_dyadic_bound (r n X T k : ℕ) (hk : X + 1 ≤ 2 ^ k)
    (f g : ArithmeticFunction ℝ) (hf : ∀ m ≤ T, f m = 0) (hg : ∀ m ≤ T, g m = 0)
    (hF : ∀ m, |f m| ≤ 1) (hG : ∀ m, |g m| ≤ 1) :
    let P := 2 ^ r
    let Q := 2 ^ (r + n)
    (∑ q ∈ Icc 1 Q, highStockAbs P X (f * g) q / (q.totient : ℝ)) ≤
      (harmonic Q : ℝ) ^ 2 * ((n : ℝ) * ((k : ℝ) * ((k : ℝ) + 1) *
        (4 * (X : ℝ) / (P : ℝ) + 16 * Real.sqrt (conductorHarmonicBound Q) *
          (X : ℝ) / Real.sqrt ((T + 1 : ℕ) : ℝ) +
          4 * (Q : ℝ) * conductorHarmonicBound Q * Real.sqrt X))) := by
  let P := (2 : ℕ) ^ r
  let Q := (2 : ℕ) ^ (r + n)
  let C : ℝ := (k : ℝ) * ((k : ℝ) + 1) *
    (4 * (X : ℝ) / (P : ℝ) + 16 * Real.sqrt (conductorHarmonicBound Q) *
      (X : ℝ) / Real.sqrt ((T + 1 : ℕ) : ℝ) +
      4 * (Q : ℝ) * conductorHarmonicBound Q * Real.sqrt X)
  change (∑ q ∈ Icc 1 Q, highStockAbs P X (f * g) q / (q.totient : ℝ)) ≤
    (harmonic Q : ℝ) ^ 2 * ((n : ℝ) * C)
  have hC : 0 ≤ C := by
    have hH := (conductorHarmonicBound_pos Q).le
    dsimp only [C]
    positivity
  have hBand (j c : ℕ) (hj : j < n) :
      (∑ d ∈ Ioc (2 ^ (r + j)) (2 ^ (r + j + 1)),
        primitiveStockAbs X (coprimeCut c f * coprimeCut c g) d / (d.totient : ℝ)) ≤ C := by
    let D := (2 : ℕ) ^ (r + j)
    have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
    have hDQ : 2 * D ≤ Q := by
      dsimp [D, Q]
      rw [mul_comm 2, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hPD : P ≤ D := pow_le_pow_right₀ (by norm_num) (by omega)
    have hP : 0 < (P : ℝ) := by dsimp [P]; positivity
    rw [show (2 : ℕ) ^ (r + j + 1) = 2 * D by simp [D, pow_succ, mul_comm]]
    refine (primitive_convolution_conductor_band Q X T k D hD hDQ hk
      (coprimeCut c f) (coprimeCut c g) (fun m hm => coprimeCut_zero c f (hf m hm))
      (fun m hm => coprimeCut_zero c g (hg m hm)) (fun m => coprimeCut_bound c f (hF m))
      (fun m => coprimeCut_bound c g (hG m))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hFirst : (4 * (X : ℝ)) / (D : ℝ) ≤ (4 * (X : ℝ)) / (P : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hP (by exact_mod_cast hPD)
    exact add_le_add (add_le_add hFirst le_rfl) le_rfl
  have hTotal (c : ℕ) :
      (∑ d ∈ Ioc P Q, primitiveStockAbs X
        (coprimeCut c f * coprimeCut c g) d / (d.totient : ℝ)) ≤ (n : ℝ) * C := by
    change (∑ d ∈ Ioc (2 ^ r) (2 ^ (r + n)), primitiveStockAbs X
      (coprimeCut c f * coprimeCut c g) d / (d.totient : ℝ)) ≤ (n : ℝ) * C
    rw [sum_Ioc_dyadic]
    exact (sum_le_sum (fun j hj => hBand j c (mem_range.mp hj))).trans_eq
      (by simp [nsmul_eq_mul])
  calc
    _ ≤ ∑ c ∈ Icc 1 Q, (1 : ℝ) / (c.totient : ℝ) *
        ∑ d ∈ Ioc P Q, primitiveStockAbs X
          (coprimeCut c f * coprimeCut c g) d / (d.totient : ℝ) :=
      high_conductor_all_moduli P Q X f g
    _ ≤ ∑ c ∈ Icc 1 Q, (1 : ℝ) / (c.totient : ℝ) * ((n : ℝ) * C) :=
      sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hTotal c) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_totient_reciprocal_le Q) (mul_nonneg (by positivity) hC)

#print axioms hyperbolaBlock_primitive_mean
#print axioms convolution_primitive_mean
#print axioms primitive_convolution_conductor_band
#print axioms convolution_characterSum_primitive
#print axioms high_conductor_strip
#print axioms high_conductor_all_moduli
#print axioms high_conductor_dyadic_bound

end Chen39TripleBVPrimitive
