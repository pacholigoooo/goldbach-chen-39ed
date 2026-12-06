import Chen39CofactorP4Rows

namespace Chen39CofactorMarkedBV

open Finset FareyBrun ErdosStraus.BrunHooley GoldbachRoughFifth
open Chen39CofactorBrunWeights Chen39CofactorBVRows Chen39CofactorBVWeight
open Chen39CofactorJointBV Chen39CofactorP4Rows
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Joint BV remainders for arbitrary squarefree divisors of the affine form.
All prime factors of the divisor rows lie above the small Brun support. -/
theorem affine_divisor_box_remainders {m W a L U y : ℕ}
    (ha : a < W) (haC : a.Coprime W) (hLU : L ≤ U) (hL : 1 ≤ L) (hy : 7 ≤ y)
    (P : Fin m → Finset ℕ) (k : Fin m → ℕ) (S T G : Finset ℕ)
    (low : (p : ℕ) → Finset (ZMod p))
    (hLow : ∀ p, (low p).card ≤ 5 ∧ ∀ v ∈ low p, v ≠ 0)
    (hP : ∀ j p, p ∈ P j → p.Prime ∧ W.Coprime p ∧ p ≤ y)
    (hSep : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hSupp : ∀ f ∈ choices P k, selectedProduct f ∈ S)
    (hS₀ : ∀ d ∈ S, 0 < d)
    (hSP : ∀ d ∈ S, ∀ p ∈ d.primeFactors, p ≤ y)
    (hT : ∀ t ∈ T, Squarefree t ∧ ∀ p ∈ t.primeFactors, y < p ∧ W.Coprime p)
    (hG : ∀ d ∈ S, ∀ t ∈ T, d * t ∈ G) :
    let A := wheelRow W a L U
    let upper := fun u : ℕ => FareyBrun.box P (fun p => if (u : ZMod p) ∈ low p then 1 else 0) k
    let model := ((U : ℝ) - L) / W.totient * FareyBrun.box P (primeLocalMass low) k
    (∑ t ∈ T, |(∑ u ∈ A.filter (fun u => t ∣ 5 * u - 2), bvPrimeWeight u * upper u) -
      model / (t.totient : ℝ)|) ≤
      ∑ d ∈ G, (5 : ℝ) ^ d.primeFactors.card * classError L U (W * d) := by
  intro A upper model
  let R := splitRoots low y
  let g := primeLocalMass R
  let H := ((U : ℝ) - L) / W.totient
  let hit := fun (p u : ℕ) => (u : ZMod p) ∈ R p
  let indicator := fun (p u : ℕ) => @ite ℝ (hit p u) (Classical.propDecidable (hit p u)) 1 0
  have hR (p : ℕ) : (R p).card ≤ 5 ∧ ∀ v ∈ R p, v ≠ 0 := by
    by_cases hp : p ≤ y
    · simpa only [R, splitRoots, ite_eq_left hp] using hLow p
    · rw [show R p = largeRoots p from ite_eq_right hp]
      exact ⟨(large_roots_card p).trans (by decide), fun v hv => large_roots_nonzero hv⟩
  have hST (d : ℕ) (hd : d ∈ S) (t : ℕ) (ht : t ∈ T) : d.Coprime t := by
    by_contra hBad
    obtain ⟨p, hp, hpd, hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hBad
    have hpD := hp.mem_primeFactors hpd (hS₀ d hd).ne'
    have hpT := hp.mem_primeFactors hpt (hT t ht).1.ne_zero
    exact ((hT t ht).2 p hpT).1.not_ge (hSP d hd p hpD)
  have hHigh (t : ℕ) (ht : t ∈ T) (p : ℕ) (hp : p ∈ t.primeFactors) :
      R p = largeRoots p := ite_eq_right ((hT t ht).2 p hp).1.not_ge
  have hHit (t : ℕ) (ht : t ∈ T) (u : ℕ) (hu : u ∈ A) :
      (∀ p ∈ t.primeFactors, hit p u) ↔ t ∣ 5 * u - 2 := by
    have hu₁ : 1 ≤ u := hL.trans ((mem_Ioc.mp (mem_filter.mp hu).1).1.le)
    have hThis (p : ℕ) (hp : p ∈ t.primeFactors) : hit p u ↔ p ∣ 5 * u - 2 := by
      change (u : ZMod p) ∈ R p ↔ _
      rw [hHigh t ht p hp]
      exact large_roots_iff (Nat.prime_of_mem_primeFactors hp) (hy.trans_lt ((hT t ht).2 p hp).1) hu₁
    have hNe : 5 * u - 2 ≠ 0 := by omega
    have hDiv := Nat.prod_primeFactors_dvd_iff (n := t) hNe
    rw [Nat.prod_primeFactors_of_squarefree (hT t ht).1] at hDiv
    rw [hDiv]
    constructor
    · intro h p hp
      exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors ((hThis p hp).mp (h p hp)) hNe
    · intro h p hp
      exact (hThis p hp).mpr (Nat.dvd_of_mem_primeFactors (h hp))
  have hDensity (t : ℕ) (ht : t ∈ T) : (∏ p ∈ t.primeFactors, g p) = (t.totient : ℝ)⁻¹ := by
    calc
      _ = ∏ p ∈ t.primeFactors, progressionDensity p := by
        apply prod_congr rfl
        intro p hp
        change ((R p).card : ℝ) / ((p : ℝ) - 1) = progressionDensity p
        rw [hHigh t ht p hp]
        exact large_roots_mass (Nat.prime_of_mem_primeFactors hp) (hy.trans_lt ((hT t ht).2 p hp).1)
      _ = _ := progressionDensity_mult.prod_primeFactors (hT t ht).1
  have hBox {w₁ w₂ : ℕ → ℝ} (h : ∀ j p, p ∈ P j → w₁ p = w₂ p) :
      FareyBrun.box P w₁ k = FareyBrun.box P w₂ k := by
    rw [FareyBrun.box, FareyBrun.box, prod_truncation_eq_sum_choices, prod_truncation_eq_sum_choices]
    apply sum_congr rfl
    intro f hf
    congr 1
    apply prod_congr rfl
    intro j _
    exact prod_congr rfl (fun p hp => h j p ((mem_choices.mp hf j).1 hp))
  have hRootLow (j : Fin m) (p : ℕ) (hp : p ∈ P j) : R p = low p :=
    ite_eq_left (hP j p hp).2.2
  have hBoxG : FareyBrun.box P g k = FareyBrun.box P (primeLocalMass low) k := by
    apply hBox
    intro j p hp
    change ((R p).card : ℝ) / ((p : ℝ) - 1) = ((low p).card : ℝ) / ((p : ℝ) - 1)
    rw [hRootLow j p hp]
  have hBoxU (u : ℕ) : FareyBrun.box P (fun p => indicator p u) k = upper u := by
    apply hBox
    intro j p hp
    have hIff : hit p u ↔ (u : ZMod p) ∈ low p := by
      change (u : ZMod p) ∈ R p ↔ _
      rw [hRootLow j p hp]
    by_cases hMem : (u : ZMod p) ∈ low p
    · simp only [indicator, ite_eq_left (hIff.mpr hMem), ite_eq_left hMem]
    · have hNot : ¬ hit p u := fun h => hMem (hIff.mp h)
      simp only [indicator, ite_eq_right hNot, ite_eq_right hMem]
  have hMass (t : ℕ) (ht : t ∈ T) :
      (∑ u ∈ A.filter (fun u => ∀ p ∈ t.primeFactors, hit p u),
        bvPrimeWeight u * FareyBrun.box P (fun p => indicator p u) k) =
      ∑ u ∈ A.filter (fun u => t ∣ 5 * u - 2), bvPrimeWeight u * upper u := by
    have hFilter : A.filter (fun u => ∀ p ∈ t.primeFactors, hit p u) =
        A.filter (fun u => t ∣ 5 * u - 2) := by
      ext u
      simp only [mem_filter]
      exact and_congr_right (hHit t ht u)
    rw [hFilter]
    exact sum_congr rfl (fun u _ => congrArg (bvPrimeWeight u * ·) (hBoxU u))
  have hModel (t : ℕ) (ht : t ∈ T) :
      H * FareyBrun.box P g k * (∏ p ∈ t.primeFactors, g p) = model / (t.totient : ℝ) := by
    rw [hBoxG, hDensity t ht, div_eq_mul_inv]
  have hExact :
      (∑ t ∈ T, |(∑ u ∈ A.filter (fun u => ∀ p ∈ t.primeFactors, hit p u),
        bvPrimeWeight u * FareyBrun.box P (fun p => indicator p u) k) -
        H * FareyBrun.box P g k * ∏ p ∈ t.primeFactors, g p|) =
      ∑ t ∈ T, |(∑ u ∈ A.filter (fun u => t ∣ 5 * u - 2), bvPrimeWeight u * upper u) -
        model / (t.totient : ℝ)| := by
    apply sum_congr rfl
    intro t ht
    rw [hMass t ht, hModel t ht]
  have hJoint := @joint_box_remainders m W a L U ha haC hLU P k S T G R hR
    (fun j p hp => ⟨(hP j p hp).1, (hP j p hp).2.1⟩)
    hSep hSupp hST hS₀ (fun t ht => ⟨(hT t ht).1, fun p hp => ((hT t ht).2 p hp).2⟩) hG
  exact hExact.ge.trans hJoint

set_option maxHeartbeats 3000000 in
/-- The mark is the largest prime in the combined modulus. The middle
divisor sets can depend on the mark. Distinct marks, middle divisors and
small Brun divisors use distinct combined moduli in the BV sum. -/
theorem marked_box_remainders {m W a L U y : ℕ} (ha : a < W) (haC : a.Coprime W)
    (hLU : L ≤ U) (hL : 1 ≤ L) (hy : 7 ≤ y)
    (P : Fin m → Finset ℕ) (k : Fin m → ℕ) (S G marks : Finset ℕ) (rows : ℕ → Finset ℕ)
    (low : (p : ℕ) → Finset (ZMod p))
    (hLow : ∀ p, (low p).card ≤ 5 ∧ ∀ v ∈ low p, v ≠ 0)
    (hP : ∀ j p, p ∈ P j → p.Prime ∧ W.Coprime p ∧ p ≤ y)
    (hSep : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hSupp : ∀ f ∈ choices P k, selectedProduct f ∈ S)
    (hS₀ : ∀ d ∈ S, 0 < d)
    (hSP : ∀ d ∈ S, ∀ p ∈ d.primeFactors, p ≤ y)
    (hMark : ∀ r ∈ marks, r.Prime ∧ y < r ∧ W.Coprime r)
    (hRows : ∀ r ∈ marks, ∀ e ∈ rows r, Squarefree e ∧
      ∀ p ∈ e.primeFactors, y < p ∧ p < r ∧ W.Coprime p)
    (hG : ∀ d ∈ S, ∀ r ∈ marks, ∀ e ∈ rows r, d * e * r ∈ G) :
    let A := wheelRow W a L U
    let upper := fun u : ℕ => FareyBrun.box P (fun p => if (u : ZMod p) ∈ low p then 1 else 0) k
    let model := ((U : ℝ) - L) / W.totient * FareyBrun.box P (primeLocalMass low) k
    (∑ r ∈ marks, ∑ e ∈ rows r,
      |(∑ u ∈ A.filter (fun u => r ∣ 5 * u - 2 ∧ e ∣ 5 * u - 2), bvPrimeWeight u * upper u) -
        model * progressionDensity r / (e.totient : ℝ)|) ≤
      ∑ d ∈ G, (5 : ℝ) ^ d.primeFactors.card * classError L U (W * d) := by
  intro A upper model
  let modulus := fun x : (Σ _ : ℕ, ℕ) => x.2 * x.1
  let T := (marks.sigma rows).image modulus
  have hAvoid {r s e : ℕ} (hr : r.Prime) (hs : s ∈ marks) (he : e ∈ rows s)
      (hsr : s ≤ r) : ¬r ∣ e := by
    intro hdvd
    have hpf := hr.mem_primeFactors hdvd (hRows s hs e he).1.ne_zero
    exact ((hRows s hs e he).2 r hpf).2.1.not_ge hsr
  have hCoprime (r : ℕ) (hr : r ∈ marks) (e : ℕ) (he : e ∈ rows r) : e.Coprime r :=
    ((hMark r hr).1.coprime_iff_not_dvd.mpr (hAvoid (hMark r hr).1 hr he le_rfl)).symm
  have hSplit {r s e f : ℕ} (hr : r ∈ marks) (hs : s ∈ marks)
      (hf : f ∈ rows s) (hsr : s ≤ r)
      (hProd : e * r = f * s) : r = s ∧ e = f := by
    have hNot : ¬r ∣ (1 : ℕ) * f := by
      simpa only [Nat.one_mul] using hAvoid (hMark r hr).1 hs hf hsr
    have hEq : (1 : ℕ) * e * r = (1 : ℕ) * f * s := by
      simpa only [Nat.one_mul] using hProd
    obtain ⟨hrₛ, _, hef⟩ := Chen39NonuniformCofactor.marked_split_modulus_unique
      (hMark r hr).1 (hMark s hs).1 hNot
      (Nat.coprime_one_left f) (Nat.coprime_one_left e) Nat.one_pos hEq
    exact ⟨hrₛ, hef⟩
  have hInj : Set.InjOn modulus (↑(marks.sigma rows) : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨r, e⟩ hx ⟨s, f⟩ hyPair hProd
    obtain ⟨hr, he⟩ := mem_sigma.mp hx
    obtain ⟨hs, hf⟩ := mem_sigma.mp hyPair
    have hEq : r = s ∧ e = f := by
      rcases le_total s r with hsr | hrs
      · exact hSplit hr hs hf hsr hProd
      · obtain ⟨hrₛ, hef⟩ := hSplit hs hr he hrs hProd.symm
        exact ⟨hrₛ.symm, hef.symm⟩
    obtain ⟨rfl, rfl⟩ := hEq
    rfl
  have hT (t : ℕ) (ht : t ∈ T) : Squarefree t ∧ ∀ p ∈ t.primeFactors, y < p ∧ W.Coprime p := by
    obtain ⟨⟨r, e⟩, hre, rfl⟩ := mem_image.mp ht
    obtain ⟨hr, he⟩ := mem_sigma.mp hre
    obtain ⟨hrP, hrY, hrW⟩ := hMark r hr
    have heS := (hRows r hr e he).1
    change Squarefree (e * r) ∧ ∀ p ∈ (e * r).primeFactors, y < p ∧ W.Coprime p
    refine ⟨(Nat.squarefree_mul (hCoprime r hr e he)).mpr ⟨heS, hrP.squarefree⟩, ?_⟩
    intro p hp
    rw [Nat.primeFactors_mul heS.ne_zero hrP.ne_zero] at hp
    rcases mem_union.mp hp with hp | hp
    · exact ⟨((hRows r hr e he).2 p hp).1, ((hRows r hr e he).2 p hp).2.2⟩
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hrP).mp
        (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨hrY, hrW⟩
  have hGT (d : ℕ) (hd : d ∈ S) (t : ℕ) (ht : t ∈ T) : d * t ∈ G := by
    obtain ⟨⟨r, e⟩, hre, rfl⟩ := mem_image.mp ht
    obtain ⟨hr, he⟩ := mem_sigma.mp hre
    change d * (e * r) ∈ G
    rw [← Nat.mul_assoc]
    exact hG d hd r hr e he
  have hMain := @affine_divisor_box_remainders m W a L U y ha haC hLU hL hy
    P k S T G low hLow hP hSep hSupp hS₀ hSP hT hGT
  have hConvert (r : ℕ) (hr : r ∈ marks) (e : ℕ) (he : e ∈ rows r) :
      A.filter (fun u => r ∣ 5 * u - 2 ∧ e ∣ 5 * u - 2) =
        A.filter (fun u => e * r ∣ 5 * u - 2) := by
    ext u
    simp only [mem_filter]
    refine and_congr_right (fun _ => ⟨?_, ?_⟩)
    · exact fun h => (hCoprime r hr e he).mul_dvd_of_dvd_of_dvd h.2 h.1
    · exact fun h => ⟨(dvd_mul_left r e).trans h, (dvd_mul_right e r).trans h⟩
  have hModel (r : ℕ) (hr : r ∈ marks) (e : ℕ) (he : e ∈ rows r) :
      model * progressionDensity r / (e.totient : ℝ) = model / ((e * r).totient : ℝ) := by
    change model * (r.totient : ℝ)⁻¹ / (e.totient : ℝ) = _
    rw [Nat.totient_mul (hCoprime r hr e he), Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  calc
    _ = ∑ t ∈ T, |(∑ u ∈ A.filter (fun u => t ∣ 5 * u - 2), bvPrimeWeight u * upper u) -
        model / (t.totient : ℝ)| := by
      rw [sum_sigma' marks rows]
      dsimp only [T]
      rw [sum_image hInj]
      apply sum_congr rfl
      rintro ⟨r, e⟩ hre
      obtain ⟨hr, he⟩ := mem_sigma.mp hre
      dsimp only [modulus]
      rw [hConvert r hr e he, hModel r hr e he]
    _ ≤ _ := hMain

/-- The indicator form used by the Rosser remainder on the marked row. -/
theorem marked_divisor_sum_eq_ite (A : Finset ℕ) (weight : ℕ → ℝ) (r e : ℕ) :
    (∑ u ∈ A.filter (fun u => r ∣ 5 * u - 2 ∧ e ∣ 5 * u - 2), weight u) =
       ∑ u ∈ A.filter (fun u => r ∣ 5 * u - 2), if e ∣ 5 * u - 2 then weight u else 0 := by
  rw [← sum_filter, filter_filter]

#print axioms affine_divisor_box_remainders
#print axioms marked_box_remainders
#print axioms marked_divisor_sum_eq_ite

end
end Chen39CofactorMarkedBV
