import Chen39SwitchedPrimeStock

namespace Chen39SwitchedPrimeCover

open Filter Finset Chen39SwitchedPrimeBands Chen39SwitchedPrimeInterval Chen39SwitchedPrimeStock
open scoped Topology Classical
noncomputable section

structure Box where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Box.Valid (B : Box) := 0 < B.a ∧ B.a ≤ B.b ∧ 0 < B.c ∧ B.c ≤ B.d ∧ B.b+B.d<1

def Box.coefficient (B : Box) := Real.log (B.b/B.a)*Real.log (B.d/B.c)/(1-B.b-B.d)/24

abbrev Triple := Σ _ : ℕ × ℕ, ℕ

def labels (X : ℕ) (B : Box) : Finset Triple :=
  (band X B.a B.b ×ˢ band X B.c B.d).sigma fun u => lastPrimes X (u.1*u.2)

theorem mem_labels {X p r s : ℕ} {B : Box} :
    (⟨(p,r),s⟩ : Triple) ∈ labels X B ↔
      p ∈ band X B.a B.b ∧ r ∈ band X B.c B.d ∧ s ∈ lastPrimes X (p*r) := by
  simp [labels,and_assoc]

theorem card_labels (X : ℕ) (B : Box) :
    ((labels X B).card:ℝ) = stock X B.a B.b B.c B.d := by
  simp only [labels,card_sigma,sum_product,Nat.cast_sum,stock]

private theorem box_upper (B : Box) (hB : B.Valid) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((labels X B).card:ℝ) ≤
      (B.coefficient+ε)*(X:ℝ)/Real.log X := by
  obtain ⟨ha,hab,hc,hcd,hbd⟩ := hB
  let L := Real.log (B.b/B.a)*Real.log (B.d/B.c)
  let s := 1-B.b-B.d
  have hs : 0 < s := by dsimp [s]; linarith
  let δ := min 1 (ε*s/(|L|+2))
  have hpos : 0 < |L|+2 := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (mul_pos hε hs) hpos)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ*(|L|+2) ≤ ε*s := (le_div_iff₀ hpos).mp (min_le_right _ _)
  have hL := mul_le_mul_of_nonneg_left (le_abs_self L) hδ.le
  have hSq := mul_le_mul_of_nonneg_left hδ₁ hδ.le
  have hcoef : (1/24+δ)*(L+δ)/s ≤ L/s/24+ε := by
    apply (div_le_iff₀ hs).mpr
    have he : (L/s/24+ε)*s = L/24+ε*s := by field_simp [hs.ne']
    rw [he]
    nlinarith only [hδ₂,hL,hSq,hδ.le]
  filter_upwards [rectangle_stock_upper ha hab hc hcd hbd hδ,eventually_ge_atTop (2:ℕ)] with X h hx
  have hx₀ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  rw [card_labels]
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg X)) (Real.log_nonneg hx₀))

/-- A fixed finite cover of actual ordered prime triples may be overcounted.
The final additive slack is paid only once for the whole cover. -/
theorem finite_cover_upper {ι : Type*} (I : Finset ι) (B : ι → Box)
    (S : ℕ → Finset Triple) (hB : ∀ i ∈ I, (B i).Valid)
    (hCover : ∀ᶠ X : ℕ in atTop, S X ⊆ I.biUnion (fun i => labels X (B i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((S X).card:ℝ) ≤
      ((∑ i ∈ I,(B i).coefficient)+ε)*(X:ℝ)/Real.log X := by
  let δ := ε/((I.card:ℝ)+1)
  have hd : 0 < (I.card:ℝ)+1 := by positivity
  have hδ : 0 < δ := div_pos hε hd
  have hrows := (eventually_all_finset I).2 (fun i hi => box_upper (B i) (hB i hi) hδ)
  filter_upwards [hCover,hrows,eventually_ge_atTop (2:ℕ)] with X hC hU hx
  have hsum : (I.card:ℝ)*δ ≤ ε := by
    calc (I.card:ℝ)*δ ≤ ((I.card:ℝ)+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := by dsimp [δ]; field_simp
  have hx₀ : (1:ℝ) ≤ X := Nat.one_le_cast.mpr (by omega)
  have hcard := (card_le_card hC).trans (card_biUnion_le (s:=I) (t:=fun i => labels X (B i)))
  calc ((S X).card:ℝ) ≤ ∑ i ∈ I,((labels X (B i)).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ i ∈ I,((B i).coefficient+δ)*(X:ℝ)/Real.log X := sum_le_sum hU
    _ = ((∑ i ∈ I,(B i).coefficient)+(I.card:ℝ)*δ)*(X:ℝ)/Real.log X := by
      rw [← sum_div,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add_right hsum _) (Nat.cast_nonneg X)) (Real.log_nonneg hx₀)

#print axioms finite_cover_upper

end
end Chen39SwitchedPrimeCover
