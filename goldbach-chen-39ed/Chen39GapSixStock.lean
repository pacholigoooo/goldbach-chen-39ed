import Chen39AffinePairTest

namespace Chen39GapSixStock

open Finset Chen39RoughWitnessCount Chen39AffinePairTest
open scoped Classical

/-- With a prime u the A wheel uses q+8=5u and the B wheel uses q+2=5u. -/
def useB (n : ℕ) : Prop := n % 5 = 0 ∨ n % 5 = 2

instance (n : ℕ) : Decidable (useB n) := inferInstanceAs (Decidable (_ ∨ _))

def wheel (n : ℕ) : ℕ :=
  if useB n then (if n % 7 = 1 ∨ n % 7 = 3 then 653 else 353)
  else (if n % 7 = 2 ∨ n % 7 = 4 then 647 else 347)

theorem wheel_compatible (n : ℕ) :
    let q := wheel n
    q < 1050 ∧ q % 6 = 5 ∧ q % 5 ≠ n % 5 ∧ q % 5 ≠ (n+2) % 5 ∧
    q % 7 ≠ n % 7 ∧ q % 7 ≠ (n+2) % 7 ∧
    q % 7 ≠ 0 ∧ (q+2) % 7 ≠ 0 ∧ (q+6) % 7 ≠ 0 ∧ (q+8) % 7 ≠ 0 := by
  dsimp only
  by_cases b : useB n
  · by_cases t : n%7=1 ∨ n%7=3 <;> simp [wheel,b,t] <;> unfold useB at b <;> omega
  · by_cases t : n%7=2 ∨ n%7=4 <;> simp [wheel,b,t] <;> unfold useB at b <;> omega

theorem wheel_cofactor (n : ℕ) :
    (if useB n then wheel n + 2 else wheel n + 8) = 5*71 ∨
    (if useB n then wheel n + 2 else wheel n + 8) = 5*131 := by
  by_cases b : useB n
  · by_cases t : n%7=1 ∨ n%7=3 <;> norm_num [wheel,b,t]
  · by_cases t : n%7=2 ∨ n%7=4 <;> norm_num [wheel,b,t]

theorem center_iff_original {n p q K : ℕ} (hn : p+q=n) (hp : chen p)
    (hq : 6 ≤ q) (hK : 1 ≤ K) (hrough : 2*K^2 < (q*(q+6)).minFac)
    (hv : (q+2).primeFactorsList.length ≤ 2) (hw : (q+8).primeFactorsList.length ≤ 2) :
    cofactorTest K (q*(q+6)) ↔ p ∈ representations n := by
  classical
  rw [unsigned_rough_pair hK (by omega : 2 ≤ q) (by omega : 2 ≤ q+6)
    (by omega : q ≤ 2*(q+6)) (by omega : q+6 ≤ 2*q) hrough]
  have he : n-p=q := by omega
  have hmem : p ∈ representations n ↔ chen p ∧ chen q ∧ chen (q+6) := by
    simp [representations,he,show p < n+1 by omega]
  rw [hmem]
  constructor
  · rintro ⟨hq',ht⟩
    exact ⟨hp,⟨hq',hv⟩,ht,hw⟩
  · rintro ⟨_,h₁,h₂⟩
    exact ⟨h₁.1,h₂.1⟩

/-- The right and left conditions refer to this very q. -/
def ready (K n q : ℕ) : Prop :=
  q ≤ n ∧ 6 ≤ q ∧ chen (n-q) ∧ 2*K^2 < (q*(q+6)).minFac ∧
    (q+2).primeFactorsList.length ≤ 2 ∧ (q+8).primeFactorsList.length ≤ 2

theorem exact_stock (n K : ℕ) (S : Finset ℕ) (hK : 1 ≤ K) (hs : ∀ q ∈ S, ready K n q) :
    S.filter (fun q => cofactorTest K (q*(q+6))) =
      S.filter (fun q => n-q ∈ representations n) := by
  apply filter_congr
  intro q hq
  obtain ⟨hle,h6,hp,hr,hv,hw⟩ := hs q hq
  exact center_iff_original (by omega : n-q+q=n) hp h6 hK hr hv hw

noncomputable def failuresIn (lo hi : ℕ) (hit : ℕ → Prop) : Finset ℕ :=
  (Icc lo hi).filter (fun n => n%6=4 ∧ ¬hit n)

noncomputable abbrev failures (X : ℕ) (hit : ℕ → Prop) : Finset ℕ :=
  failuresIn (X+X/2+1) (2*X) hit

private theorem mem_failures {X n : ℕ} {hit : ℕ → Prop} :
    n ∈ failures X hit ↔ n ∈ Icc (X+X/2+1) (2*X) ∧ n%6=4 ∧ ¬hit n := by
  simp only [failures, failuresIn, mem_filter]

def originalHit (n : ℕ) : Prop :=
  ∃ p ∈ range (n+1), chen p ∧ chen (n-p) ∧ chen (n-p+6)

theorem original_exceptions_le {X K : ℕ} (hK : 1 ≤ K) (S : ℕ → Finset ℕ)
    (hs : ∀ n ∈ Icc (X+X/2+1) (2*X), n%6=4 → ∀ q ∈ S n, ready K n q) :
    (failures X originalHit).card ≤
      (failures X (fun n => ∃ q ∈ S n, cofactorTest K (q*(q+6)))).card := by
  apply card_le_card
  intro n hn
  obtain ⟨hi,hrow,hn⟩ := mem_failures.mp hn
  refine mem_failures.mpr ⟨hi,hrow,?_⟩
  rintro ⟨q,hq,ht⟩
  obtain ⟨hle,h6,hp,hr,hv,hw⟩ := hs n hi hrow q hq
  have hm := (center_iff_original (by omega : n-q+q=n) hp h6 hK hr hv hw).mp ht
  exact hn ⟨n-q,mem_filter.mp hm⟩

def powerSaving (bad : ℕ → Finset ℕ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ((bad X).card : ℝ) ≤ C * (X : ℝ) ^ (1-δ)

theorem frozen_of_stock {K : ℕ → ℕ} {S : ℕ → ℕ → Finset ℕ}
    (hReady : ∃ X₀ : ℕ, ∀ X ≥ X₀, 1 ≤ K X ∧ ∀ n ∈ Icc (X+X/2+1) (2*X),
      n%6=4 → ∀ q ∈ S X n, ready (K X) n q)
    (hs : powerSaving (fun X =>
      failures X (fun n => ∃ q ∈ S X n, cofactorTest (K X) (q*(q+6))))) :
    powerSaving (fun X => failures X originalHit) := by
  obtain ⟨Y,hY⟩ := hReady
  obtain ⟨δ,C,hδ,hδ₁,hC,Z,hZ⟩ := hs
  refine ⟨δ,C,hδ,hδ₁,hC,max Y Z,?_⟩
  intro X hX
  obtain ⟨hK,hR⟩ := hY X (le_of_max_le_left hX)
  exact (Nat.cast_le.mpr (original_exceptions_le hK (S X) hR)).trans
    (hZ X (le_of_max_le_right hX))

private theorem bounds_subset {lo hi lo' hi' : ℕ} (hl : lo' ≤ lo) (hu : hi ≤ hi')
    (hit : ℕ → Prop) : failuresIn lo hi hit ⊆ failuresIn lo' hi' hit := by
  intro n hn
  obtain ⟨hI,hP⟩ := mem_filter.mp hn
  obtain ⟨ha,hb⟩ := mem_Icc.mp hI
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.trans ha,hb.trans hu⟩,hP⟩

private theorem saving_of_cover {A B : ℕ → Finset ℕ} (f : ℕ → ℕ)
    (hlo : ∀ X, X ≤ f X) (hhi : ∀ X ≥ 1, f X ≤ 2*X)
    (hcover : ∀ X, A X ⊆ B (f X)) (h : powerSaving B) : powerSaving A := by
  obtain ⟨δ,C,hδ,hδ₁,hC,Y,hY⟩ := h
  refine ⟨δ,C*(2:ℝ)^(1-δ),hδ,hδ₁,mul_pos hC (by positivity),max Y 1,?_⟩
  intro X hX
  have hf : (f X : ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast hhi X (le_of_max_le_right hX)
  calc
    ((A X).card : ℝ) ≤ ((B (f X)).card : ℝ) := Nat.cast_le.mpr (card_le_card (hcover X))
    _ ≤ C*(f X : ℝ)^(1-δ) := hY _ ((le_of_max_le_left hX).trans (hlo X))
    _ ≤ C*(2*(X:ℝ))^(1-δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hf (by linarith)) hC.le
    _ = C*(2:ℝ)^(1-δ)*(X:ℝ)^(1-δ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg X)]
      ring

/-- Each of the three other published windows by itself covers the frozen right half. -/
theorem right_from_any_sibling (hit : ℕ → Prop)
    (h : powerSaving (fun X => failuresIn X (X+X/2) hit) ∨
         powerSaving (fun X => failuresIn X (X+X/3) hit) ∨
         powerSaving (fun X => failuresIn (X+X/3+1) (2*X) hit)) :
    powerSaving (fun X => failures X hit) := by
  rcases h with h|h|h
  · exact saving_of_cover (fun X => X+X/2+1) (by intro X; omega)
      (by intro X hX; omega) (by intro X; exact bounds_subset (by omega) (by omega) hit) h
  · exact saving_of_cover (fun X => X+X/2+1) (by intro X; omega)
      (by intro X hX; omega) (by intro X; exact bounds_subset (by omega) (by omega) hit) h
  · exact saving_of_cover id (fun _ => le_rfl) (by intro X hX; dsimp; omega)
      (by intro X; exact bounds_subset (by dsimp; omega) (by rfl) hit) h

end Chen39GapSixStock
