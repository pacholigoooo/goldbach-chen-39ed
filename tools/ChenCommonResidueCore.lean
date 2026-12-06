import Mathlib

namespace ChenCommonResidue

open scoped Classical
open Finset

def Chen (p : ℕ) : Prop := Nat.Prime p ∧ (p + 2).primeFactorsList.length ≤ 2

def RowRep (n : ℕ) (a b : Fin 7) : Prop :=
  ∃ p q : ℕ, Chen p ∧ Chen q ∧ p + q = n ∧ p % 7 = a.val ∧ q % 7 = b.val

def Compatible (a b : Fin 7) : Prop :=
  (a.val * (a.val + 2) * b.val * (b.val + 2)).Coprime 7

noncomputable def badRow (Y : ℕ) (a b : Fin 7) : Finset ℕ :=
  (Icc Y (2 * Y)).filter (fun n =>
    n % 6 = 4 ∧ n % 7 = (a.val + b.val) % 7 ∧ ¬ RowRep n a b)

noncomputable def bucket (Y : ℕ) (i : Fin 7 × Fin 7) : Finset ℕ :=
  if Compatible i.1 i.2 then badRow Y i.1 i.2 else ∅

noncomputable def exceptions (Y : ℕ) : Finset ℕ :=
  (univ : Finset (Fin 7 × Fin 7)).biUnion (bucket Y)

def Matched (n : ℕ) : Prop :=
  ∃ p q r s : ℕ, Chen p ∧ Chen q ∧ Chen r ∧ Chen s ∧
    p + q = n ∧ r + s = n + 6 ∧ p % 7 = r % 7

noncomputable def badTargets (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ ¬ Matched n)

def ProgressionBound : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ Y : ℕ, T ≤ Y →
    ∀ a b : Fin 7, Compatible a b → ((badRow Y a b).card : ℝ) ≤ ((Y : ℝ) / 7) ^ (1 - δ)

private theorem choices : ∀ t : Fin 7, ∃ a b c : Fin 7,
    Compatible a b ∧ Compatible a c ∧
      (a.val + b.val) % 7 = t.val ∧ (a.val + c.val) % 7 = (t.val + 6) % 7 := by
  unfold Compatible
  decide

private theorem row_of_not_exception {Y n : ℕ} {a b : Fin 7}
    (hY : n ∈ Icc Y (2 * Y)) (h6 : n % 6 = 4) (hab : Compatible a b)
    (h7 : n % 7 = (a.val + b.val) % 7) (h : n ∉ exceptions Y) : RowRep n a b := by
  by_contra hn
  apply h
  apply mem_biUnion.mpr
  refine ⟨(a, b), mem_univ _, ?_⟩
  simpa [bucket, hab, badRow] using
    (show n ∈ badRow Y a b from mem_filter.mpr ⟨hY, h6, h7, hn⟩)

private theorem bad_subset (X : ℕ) (hX : 12 ≤ X) :
    badTargets X ⊆ exceptions (X + 6) ∪ (exceptions (X + 6)).image (fun m => m - 6) := by
  intro n hn
  obtain ⟨hw, h6, hf⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Icc.mp hw
  have hwin : n ∈ Icc (X + 6) (2 * (X + 6)) := mem_Icc.mpr (by omega)
  have hwin' : n + 6 ∈ Icc (X + 6) (2 * (X + 6)) := mem_Icc.mpr (by omega)
  by_cases hn0 : n ∈ exceptions (X + 6)
  · exact mem_union_left _ hn0
  by_cases hn1 : n + 6 ∈ exceptions (X + 6)
  · exact mem_union_right _ (mem_image.mpr ⟨n + 6, hn1, by omega⟩)
  obtain ⟨a, b, c, hab, hac, hb, hc⟩ := choices ⟨n % 7, Nat.mod_lt _ (by decide)⟩
  have hnb : n % 7 = (a.val + b.val) % 7 := hb.symm
  have hnc : (n + 6) % 7 = (a.val + c.val) % 7 := by
    change (a.val + c.val) % 7 = (n % 7 + 6) % 7 at hc
    omega
  obtain ⟨p, q, hp, hq, hpq, hpa, _⟩ := row_of_not_exception hwin h6 hab hnb hn0
  obtain ⟨r, s, hr, hs, hrs, hra, _⟩ :=
    row_of_not_exception hwin' (by omega) hac hnc hn1
  exact (hf ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, hpa.trans hra.symm⟩).elim

theorem common_residue_of_progression (h : ProgressionBound) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ((badTargets X).card : ℝ) ≤ 98 * (X : ℝ) ^ (1 - δ) := by
  obtain ⟨δ, hδ, hδ1, T, hT⟩ := h
  refine ⟨δ, hδ, hδ1, max 12 T, ?_⟩
  intro X hX
  have h12 : 12 ≤ X := (le_max_left _ _).trans hX
  have hTX : T ≤ X := (le_max_right _ _).trans hX
  let Y := X + 6
  let B := (X : ℝ) ^ (1 - δ)
  have hB : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbase : ((Y : ℝ) / 7) ^ (1 - δ) ≤ B := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    dsimp [Y]
    push_cast
    have hx : (12 : ℝ) ≤ X := by exact_mod_cast h12
    linarith
  have hrows : ∀ i : Fin 7 × Fin 7, (bucket Y i).card ≤ ⌊B⌋₊ := by
    intro i
    apply Nat.le_floor
    by_cases hi : Compatible i.1 i.2
    · simpa [bucket, hi] using (hT Y (by dsimp [Y]; omega) i.1 i.2 hi).trans hbase
    · simpa [bucket, hi] using hB
  have hwhole : (exceptions Y).card ≤ 49 * ⌊B⌋₊ := by
    have hcount := card_biUnion_le_card_mul (univ : Finset (Fin 7 × Fin 7))
      (bucket Y) ⌊B⌋₊ (fun i _ => hrows i)
    simpa [exceptions] using hcount
  have htwo : (badTargets X).card ≤ 2 * (exceptions Y).card := by
    have hsub := card_le_card (bad_subset X h12)
    have hun := card_union_le (exceptions Y) ((exceptions Y).image (fun m => m - 6))
    have him : ((exceptions Y).image (fun m => m - 6)).card ≤ (exceptions Y).card := card_image_le
    change (badTargets X).card ≤ ((exceptions Y) ∪ (exceptions Y).image (fun m => m - 6)).card at hsub
    omega
  have htot : (badTargets X).card ≤ 98 * ⌊B⌋₊ := by omega
  have hre : ((badTargets X).card : ℝ) ≤ 98 * (⌊B⌋₊ : ℝ) := by exact_mod_cast htot
  exact hre.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hB) (by norm_num))

end ChenCommonResidue
