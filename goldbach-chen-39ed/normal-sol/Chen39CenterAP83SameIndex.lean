import Conjectures.Cuts.Task83b0918ec06adfbe3b67046d

/-! The two genuine prime arguments of the fixed-five center in one AP index. -/

set_option autoImplicit false

namespace Chen39CenterAP83SameIndex

open Finset GoldbachFourthMoment

def center (u : ℕ) : ℕ := 5 * u - 2

def offset (r : ℕ) : ℕ := 5 * r - 2

def lowWheelOffset (r : ℕ) : ℕ := 6 * r + 5

def centerWheelOffset (r : ℕ) : ℕ := 30 * r + 23

theorem center_argument {r k : ℕ} (hr : 1 ≤ r) :
    center (5 * k + r) = 25 * k + offset r := by
  unfold center offset
  omega

theorem mod_five_admissible {r : ℕ} (h₁ : 1 ≤ r) (h₄ : r ≤ 4) :
    r < 5 ∧ r.Coprime 5 ∧ offset r < 25 ∧ (offset r).Coprime 25 := by
  interval_cases r <;> decide

theorem wheel_admissible {r : ℕ} (h₁ : 1 ≤ r) (h₄ : r ≤ 4) :
    lowWheelOffset r < 30 ∧ (lowWheelOffset r).Coprime 30 ∧
      centerWheelOffset r < 150 ∧ (centerWheelOffset r).Coprime 150 := by
  interval_cases r <;> decide

theorem same_index_mod_six {r k : ℕ} (h₁ : 1 ≤ r) (h₄ : r ≤ 4) :
    (5 * k + r) % 6 = 5 ↔ k % 6 = r + 1 := by
  omega

theorem wheel_arguments (r j : ℕ) :
    5 * (6 * j + (r + 1)) + r = 30 * j + lowWheelOffset r ∧
      center (30 * j + lowWheelOffset r) = 150 * j + centerWheelOffset r := by
  unfold lowWheelOffset centerWheelOffset center
  omega

theorem prime_divisible_by_five {u : ℕ} (hp : u.Prime) : u % 5 = 0 ↔ u = 5 := by
  constructor
  · intro hu
    exact ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp
      (Nat.dvd_of_mod_eq_zero hu)).symm
  · rintro rfl
    decide

theorem exceptional_center : (5 : ℕ).Prime ∧ center 5 = 23 ∧ (center 5).Prime := by decide

/-- The unfiltered prime pair has its actual remainder and quotient as a
shared index, apart from the literal u=5 point. -/
theorem prime_center_split (u : ℕ) :
    (u.Prime ∧ (center u).Prime) ↔
      u = 5 ∨ ∃ r k : ℕ,
        1 ≤ r ∧ r ≤ 4 ∧ u = 5 * k + r ∧
          (5 * k + r).Prime ∧ (25 * k + offset r).Prime := by
  constructor
  · rintro ⟨hu, ht⟩
    by_cases h5 : u % 5 = 0
    · exact Or.inl ((prime_divisible_by_five hu).mp h5)
    · let r := u % 5
      let k := u / 5
      have h₁ : 1 ≤ r := by dsimp [r]; omega
      have h₄ : r ≤ 4 := by dsimp [r]; omega
      have hU : u = 5 * k + r := by
        dsimp [r, k]
        omega
      have hT : center u = 25 * k + offset r := by
        rw [hU, center_argument h₁]
      exact Or.inr ⟨r, k, h₁, h₄, hU, hU ▸ hu, hT ▸ ht⟩
  · rintro (rfl | ⟨r, k, hr, _, rfl, hu, ht⟩)
    · exact ⟨exceptional_center.1, exceptional_center.2.2⟩
    · exact ⟨hu, (center_argument hr).symm ▸ ht⟩

/-- On the original mod-six support, both progressions use the same j index. -/
theorem prime_center_wheel_split (u : ℕ) :
    (u.Prime ∧ (center u).Prime ∧ u % 6 = 5) ↔
      u = 5 ∨ ∃ r j : ℕ, 1 ≤ r ∧ r ≤ 4 ∧ u = 30 * j + lowWheelOffset r ∧
        (30 * j + lowWheelOffset r).Prime ∧
        (150 * j + centerWheelOffset r).Prime := by
  constructor
  · rintro ⟨hu, ht, h6⟩
    rcases (prime_center_split u).mp ⟨hu, ht⟩ with h5 | ⟨r, k, hr, hr₄, hU, _, _⟩
    · exact Or.inl h5
    · have hk : k % 6 = r + 1 := (same_index_mod_six hr hr₄).mp (hU ▸ h6)
      have hK : k = 6 * (k / 6) + (r + 1) := by omega
      let j := k / 6
      have hJ : u = 30 * j + lowWheelOffset r := by
        exact hU.trans ((congrArg (fun s => 5 * s + r) hK).trans (wheel_arguments r j).1)
      have hC : center u = 150 * j + centerWheelOffset r := by
        rw [hJ, (wheel_arguments r j).2]
      exact Or.inr ⟨r, j, hr, hr₄, hJ, hJ ▸ hu, hC ▸ ht⟩
  · rintro (rfl | ⟨r, j, _, _, rfl, hu, ht⟩)
    · exact ⟨exceptional_center.1, exceptional_center.2.2, by decide⟩
    · exact ⟨hu, (wheel_arguments r j).2.symm ▸ ht, by unfold lowWheelOffset; omega⟩

/-- The two primes themselves force the mod-six row away from the small
center (u,5u-2) = (3,13). -/
theorem prime_center_mod_six {u : ℕ} (hu : u.Prime) (ht : (center u).Prime) :
    u = 3 ∨ u % 6 = 5 := by
  by_cases h3 : u = 3
  · exact Or.inl h3
  have h2 : u ≠ 2 := by
    rintro rfl
    norm_num [center] at ht
  have hNo₂ : u % 2 ≠ 0 := fun h =>
    h2 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hu).mp
      (Nat.dvd_of_mod_eq_zero h)).symm)
  have hNo₃ : u % 3 ≠ 0 := fun h =>
    h3 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hu).mp
      (Nat.dvd_of_mod_eq_zero h)).symm)
  have hMid₃ : center u % 3 ≠ 0 := by
    intro h
    have hMid : center u = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) ht).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
    have hu₂ := hu.two_le
    unfold center at hMid
    omega
  have hm₂ := Nat.mod_mod_of_dvd u (by decide : 2 ∣ 6)
  have hm₃ := Nat.mod_mod_of_dvd u (by decide : 3 ∣ 6)
  have h6 : u % 6 = 1 ∨ u % 6 = 5 := by omega
  rcases h6 with h1 | h5
  · have hU : u = 3 * (u / 3) + 1 := by omega
    have hT : center u = 3 * (5 * (u / 3) + 1) := by unfold center; omega
    exact False.elim (hMid₃ (by rw [hT]; simp))
  · exact Or.inr h5

theorem prime_center_complete_split (u : ℕ) :
    (u.Prime ∧ (center u).Prime) ↔
    u = 3 ∨ u = 5 ∨ ∃ r j : ℕ, 1 ≤ r ∧ r ≤ 4 ∧ u = 30 * j + lowWheelOffset r ∧
        (30 * j + lowWheelOffset r).Prime ∧
        (150 * j + centerWheelOffset r).Prime := by
  constructor
  · rintro ⟨hu, ht⟩
    rcases prime_center_mod_six hu ht with h | h
    · exact Or.inl h
    · exact Or.inr ((prime_center_wheel_split u).mp ⟨hu, ht, h⟩)
  · rintro (rfl | h)
    · norm_num [center]
    · have hP := (prime_center_wheel_split u).mpr h
      exact ⟨hP.1, hP.2.1⟩

/-- Number of nonnegative AP indices whose affine value is at most the endpoint. -/
def prefixLength (q a U : ℕ) : ℕ := (U + q - a) / q

theorem ap_le_iff_index_lt {q a k U : ℕ} (hq : 0 < q) (ha : a < q) :
    q * k + a ≤ U ↔ k < prefixLength q a U := by
  rw [← Nat.succ_le_iff, prefixLength, Nat.le_div_iff_mul_le hq, Nat.succ_mul, Nat.mul_comm k q]
  omega

theorem ap_window_exact {q a k L U : ℕ} (hq : 0 < q) (ha : a < q) :
    q * k + a ∈ Ioc L U ↔ k ∈ Ico (prefixLength q a L) (prefixLength q a U) := by
  have hL := ap_le_iff_index_lt (k := k) (U := L) hq ha
  have hU := ap_le_iff_index_lt (k := k) (U := U) hq ha
  simp only [mem_Ioc, mem_Ico]
  omega

theorem same_index_two_windows {r k A B L U : ℕ} (h₁ : 1 ≤ r) (h₄ : r ≤ 4) :
    (5 * k + r ∈ Ioc A B ∧ center (5 * k + r) ∈ Ioc L U) ↔
      k ∈ Ico (max (prefixLength 5 r A) (prefixLength 25 (offset r) L))
        (min (prefixLength 5 r B) (prefixLength 25 (offset r) U)) := by
  obtain ⟨hr, _, ho, _⟩ := mod_five_admissible h₁ h₄
  rw [center_argument h₁, ap_window_exact (by decide : 0 < 5) hr,
    ap_window_exact (by decide : 0 < 25) ho]
  simp only [mem_Ico, max_le_iff, lt_min_iff]
  tauto

theorem center_window_inverse (L U u : ℕ) :
    center u ∈ Ioc L U ↔ u ∈ Ioc ((L + 2) / 5) ((U + 2) / 5) := by
  simp only [center, mem_Ioc]
  omega

theorem cofactor_window_forward (X u : ℕ) :
    u ∈ Ioc (X / 6) (7 * X / 40) ↔
      center u ∈ Ioc (5 * (X / 6) - 2) (5 * (7 * X / 40) - 2) := by
  simp only [center, mem_Ioc]
  omega

theorem physical_center_inverse (X u : ℕ) :
    center u ∈ Ioc (5 * X / 6) (7 * X / 8) ↔
      u ∈ Ioc ((5 * X / 6 + 2) / 5) ((7 * X / 8 + 2) / 5) :=
  center_window_inverse _ _ _

/-- If the right endpoint is six below the center, translate both bounds
before reading the same center coordinate. -/
theorem shifted_physical_center_inverse (X u : ℕ) :
    center u ∈ Ioc (5 * X / 6 + 6) (7 * X / 8 + 6) ↔
      u ∈ Ioc ((5 * X / 6 + 8) / 5) ((7 * X / 8 + 8) / 5) := by
  rw [center_window_inverse]

theorem exceptional_physical_scales (X : ℕ) :
    (5 ∈ Ioc (X / 6) (7 * X / 40) ↔ X = 29) ∧
    (center 5 ∈ Ioc (5 * X / 6) (7 * X / 8) ↔ X = 27) ∧
    (center 5 ∈ Ioc (5 * X / 6 + 6) (7 * X / 8 + 6) ↔ X = 20) := by
  norm_num [center, mem_Ioc]
  omega

theorem exceptional_three_physical_scales (X : ℕ) :
    3 ∉ Ioc (X / 6) (7 * X / 40) ∧
    (center 3 ∈ Ioc (5 * X / 6) (7 * X / 8) ↔ X = 15) ∧
    (center 3 ∈ Ioc (5 * X / 6 + 6) (7 * X / 8 + 6) ↔ X = 8) := by
  norm_num [center, mem_Ioc]
  omega

noncomputable def primeWeight (u : ℕ) : ℝ :=
  if u.Prime then Real.log (u : ℝ) else 0

theorem same_index_prime_weights {r k : ℕ} (hr : 1 ≤ r) :
    InsideProgression.insideWeight 5 r k = primeWeight (5 * k + r) ∧
    InsideProgression.insideWeight 25 (offset r) k = primeWeight (center (5 * k + r)) := by
  exact ⟨rfl, by rw [center_argument hr]; rfl⟩

theorem same_wheel_prime_weights (r j : ℕ) :
    InsideProgression.insideWeight 30 (lowWheelOffset r) j = primeWeight (30 * j + lowWheelOffset r) ∧
    InsideProgression.insideWeight 150 (centerWheelOffset r) j =
      primeWeight (center (30 * j + lowWheelOffset r)) := by
  exact ⟨rfl, by rw [(wheel_arguments r j).2]; rfl⟩

theorem same_index_prime_indicators {r k : ℕ} (hr : 1 ≤ r) :
    ((if (5 * k + r).Prime then 1 else 0 : ℕ) *
      (if (25 * k + offset r).Prime then 1 else 0 : ℕ)) =
      if (5 * k + r).Prime ∧ (center (5 * k + r)).Prime then 1 else 0 := by
  rw [center_argument hr]
  by_cases h₁ : (5 * k + r).Prime <;> by_cases h₂ : (25 * k + offset r).Prime <;> simp [h₁, h₂]

/-- On a selected 210 class the same mod-five index is on one literal
class modulo 42. This keeps the chosen wheel rather than enlarging it. -/
theorem fixed_wheel_index {a r k : ℕ} (ha : a < 210) (hAr : a % 5 = r) :
    (5 * k + r) % 210 = a ↔ k % 42 = a / 5 := by
  omega

theorem fixed_wheel_arguments {a u : ℕ} (ha : 1 ≤ a) (hU : u % 210 = a) :
    u = 210 * (u / 210) + a ∧
      center u = 1050 * (u / 210) + offset a := by
  unfold center offset
  omega

theorem selected_210_wheels_admissible {a : ℕ} (ha : a = 131 ∨ a = 191) :
    a % 5 = 1 ∧ a < 210 ∧ a.Coprime 210 ∧
      offset a < 1050 ∧ (offset a).Coprime 1050 := by
  rcases ha with rfl | rfl <;> decide

theorem selected_210_weights {a u : ℕ} (ha : a = 131 ∨ a = 191) (hU : u % 210 = a) :
    InsideProgression.insideWeight 210 a (u / 210) = primeWeight u ∧
    InsideProgression.insideWeight 1050 (offset a) (u / 210) = primeWeight (center u) := by
  have hA : 1 ≤ a := by rcases ha with rfl | rfl <;> decide
  obtain ⟨hA₁, hA₂⟩ := fixed_wheel_arguments hA hU
  exact ⟨(congrArg primeWeight hA₁).symm, (congrArg primeWeight hA₂).symm⟩

noncomputable def indexPrefix (q a J : ℕ) (t : ℝ) : ℂ :=
  if J = 0 then 0 else InsideProgression.insideSum q a (J - 1) t

theorem indexPrefix_eq_sum (q a J : ℕ) (t : ℝ) :
    indexPrefix q a J t = ∑ k ∈ range J,
      (InsideProgression.insideWeight q a k : ℂ) * phase ((k : ℝ) * t) := by
  cases J with
  | zero => simp [indexPrefix]
  | succ J =>
      simp [indexPrefix, InsideProgression.insideSum, GoldbachWindow.poly]

/-- The same index interval is available for the two APs, including when its
lower cutoff is zero and the first prefix is empty. -/
theorem index_window_spectrum (q a : ℕ) {L U : ℕ} (hLU : L ≤ U) (t : ℝ) :
    (∑ k ∈ Ico L U, (InsideProgression.insideWeight q a k : ℂ) * phase ((k : ℝ) * t)) =
      indexPrefix q a U t - indexPrefix q a L t := by
  have hsub : range L ⊆ range U := Finset.range_mono hLU
  have hset : range U \ range L = Ico L U := by
    ext k
    simp only [mem_sdiff, mem_range, mem_Ico]
    omega
  rw [← hset, sum_sdiff_eq_sub hsub, indexPrefix_eq_sum, indexPrefix_eq_sum]

/-- The official parent cut uses M = N/q. Each of the two prefixes can be
taken with the same exact M by using its own physical N = qM. -/
theorem common_prefix_index_lengths (M : ℕ) :
    (5 * M) / 5 = M ∧ (25 * M) / 25 = M ∧
      (30 * M) / 30 = M ∧ (150 * M) / 150 = M := by omega

theorem selected_prefix_index_lengths (M : ℕ) :
    (210 * M) / 210 = M ∧ (1050 * M) / 1050 = M := by omega

theorem common_minor_width {Q₁ Q₂ M : ℕ} {t : ℝ}
    (h : t ∈ (InsideProgression.majorArcs (max Q₁ Q₂) M)ᶜ) :
    t ∈ (InsideProgression.majorArcs Q₁ M)ᶜ ∧
      t ∈ (InsideProgression.majorArcs Q₂ M)ᶜ := by
  have hM {P Q : ℕ} (hPQ : P ≤ Q) :
      InsideProgression.majorArcs P M ⊆ InsideProgression.majorArcs Q M := by
    rintro x ⟨d, c, hd, hP, hc, hcop, hnear⟩
    exact ⟨d, c, hd, hP.trans hPQ, hc, hcop,
      hnear.trans (div_le_div_of_nonneg_right (by exact_mod_cast hPQ) (by positivity))⟩
  exact ⟨fun h₁ => h (hM (le_max_left ..) h₁), fun h₂ => h (hM (le_max_right ..) h₂)⟩

def centerPoints (A B L U : ℕ) : Finset ℕ :=
  (Ioc A B).filter (fun u => center u ∈ Ioc L U ∧ u.Prime ∧ (center u).Prime)

def wheelIndices (r A B L U : ℕ) : Finset ℕ :=
  (Ico (max (prefixLength 30 (lowWheelOffset r) A) (prefixLength 150 (centerWheelOffset r) L))
    (min (prefixLength 30 (lowWheelOffset r) B) (prefixLength 150 (centerWheelOffset r) U))).filter
      (fun j => (30 * j + lowWheelOffset r).Prime ∧ (150 * j + centerWheelOffset r).Prime)

theorem mem_wheel_indices_iff {r j A B L U : ℕ} (hr : 1 ≤ r) (hr₄ : r ≤ 4) :
    j ∈ wheelIndices r A B L U ↔
      30 * j + lowWheelOffset r ∈ centerPoints A B L U := by
  obtain ⟨h₁, _, h₂, _⟩ := wheel_admissible hr hr₄
  rw [centerPoints, mem_filter, (wheel_arguments r j).2,
    ap_window_exact (by decide : 0 < 30) h₁, ap_window_exact (by decide : 0 < 150) h₂]
  simp only [wheelIndices, mem_filter, mem_Ico, max_le_iff, lt_min_iff]
  tauto

theorem wheel_decode {r j : ℕ} (hr : 1 ≤ r) (hr₄ : r ≤ 4) :
    (30 * j + lowWheelOffset r) % 5 = r ∧ (30 * j + lowWheelOffset r) / 30 = j := by
  unfold lowWheelOffset
  omega

/-- Exact center weight on the two physical windows, without duplicate
representations when the four reduced rows are put together. -/
theorem true_centers_sum_reindex {R : Type*} [AddCommMonoid R]
    (A B L U : ℕ) (w : ℕ → R) :
    let P := centerPoints A B L U
    (∑ u ∈ P, w u) =
      ((if 3 ∈ P then w 3 else 0) + (if 5 ∈ P then w 5 else 0)) +
        ∑ r ∈ Icc 1 4, ∑ j ∈ wheelIndices r A B L U, w (30 * j + lowWheelOffset r) := by
  classical
  intro P
  let O := P.filter (fun u => ¬(u = 3 ∨ u = 5))
  let Ranges := (Icc 1 4).sigma (fun r => wheelIndices r A B L U)
  let encode : ℕ → Σ _ : ℕ, ℕ := fun u => ⟨u % 5, u / 30⟩
  let decode : (Σ _ : ℕ, ℕ) → ℕ := fun x => 30 * x.2 + lowWheelOffset x.1
  have hEncode (u : ℕ) (hu : u ∈ O) : encode u ∈ Ranges ∧ decode (encode u) = u := by
    obtain ⟨hP, hSmall⟩ := mem_filter.mp hu
    have hp : u.Prime ∧ (center u).Prime := (mem_filter.mp hP).2.2
    rcases (prime_center_complete_split u).mp hp with h3 | h5 | ⟨r, j, hr, hr₄, hU, _, _⟩
    · exact (hSmall (Or.inl h3)).elim
    · exact (hSmall (Or.inr h5)).elim
    · have hRow : j ∈ wheelIndices r A B L U :=
        (mem_wheel_indices_iff hr hr₄).mpr (hU ▸ hP)
      have hCode : encode u = ⟨r, j⟩ := by
        have h := wheel_decode (j := j) hr hr₄
        simp only [encode, hU, h.1, h.2]
      rw [hCode]
      exact ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨hr, hr₄⟩, hRow⟩, hU.symm⟩
  have hMain : (∑ u ∈ O, w u) =
      ∑ r ∈ Icc 1 4, ∑ j ∈ wheelIndices r A B L U, w (30 * j + lowWheelOffset r) := by
    rw [sum_sigma']
    change _ = ∑ x ∈ Ranges, w (decode x)
    apply Finset.sum_nbij' encode decode
    · exact fun u hu => (hEncode u hu).1
    · rintro ⟨r, j⟩ hj
      obtain ⟨hr, hj⟩ := mem_sigma.mp hj
      obtain ⟨hr, hr₄⟩ := mem_Icc.mp hr
      refine mem_filter.mpr ⟨(mem_wheel_indices_iff hr hr₄).mp hj, ?_⟩
      change 1 ≤ r at hr
      change ¬(30 * j + (6 * r + 5) = 3 ∨ 30 * j + (6 * r + 5) = 5)
      omega
    · exact fun u hu => (hEncode u hu).2
    · rintro ⟨r, j⟩ hj
      obtain ⟨hr, _⟩ := mem_sigma.mp hj
      obtain ⟨hr, hr₄⟩ := mem_Icc.mp hr
      have h := wheel_decode (j := j) hr hr₄
      simp only [encode, decode, h.1, h.2]
    · intro u hu
      rw [(hEncode u hu).2]
  have hSmall : P.filter (fun u => u = 3 ∨ u = 5) =
      ({3, 5} : Finset ℕ).filter (· ∈ P) := by
    ext u
    simp only [mem_filter, mem_insert, mem_singleton]
    tauto
  have hSplit := sum_filter_add_sum_filter_not P (fun u => u = 3 ∨ u = 5) w
  rw [← hSplit, hSmall, sum_filter, sum_insert (by decide : (3 : ℕ) ∉ ({5} : Finset ℕ)),
    sum_singleton, hMain]

/-- A lag or a change of the mod-five row shifts the literal second
argument. Only the matching index and row give the actual center. -/
theorem shifted_row_agrees_iff {r s i j : ℕ}
    (hr : 1 ≤ r) (hr₄ : r ≤ 4) (hs : 1 ≤ s) (hs₄ : s ≤ 4) :
    25 * j + offset s = center (5 * i + r) ↔ j = i ∧ s = r := by
  rw [center_argument hr]
  unfold offset
  omega

theorem physical_scales_at_cofactor (X u : ℕ) :
    u ∈ Ioc (X / 6) (7 * X / 40) ↔ X ∈ Ico ((40 * u + 6) / 7) (6 * u) := by
  simp only [mem_Ioc, mem_Ico]
  omega

theorem physical_scale_multiplicity (u : ℕ) :
    (Ico ((40 * u + 6) / 7) (6 * u)).card = 2 * u / 7 := by
  rw [Nat.card_Ico]
  omega

theorem positive_windows_reindex {R : Type*} [AddCommMonoid R]
    (scales points : Finset ℕ) (w : ℕ → ℕ → R) :
    (∑ X ∈ scales, ∑ u ∈ points with u ∈ Ioc (X / 6) (7 * X / 40), w X u) =
      ∑ u ∈ points, ∑ X ∈ scales with X ∈ Ico ((40 * u + 6) / 7) (6 * u), w X u := by
  simp_rw [sum_filter, physical_scales_at_cofactor]
  rw [sum_comm]

/-- The affine center acts by multiplication by five on the odd coordinate. -/
theorem odd_center_coordinate {u : ℕ} (hu : 1 ≤ u) :
    2 * center u - 1 = 5 * (2 * u - 1) := by
  unfold center
  omega

def fiveValuation (u : ℕ) : ℕ := (2 * u - 1).factorization 5

def fiveRoot (u : ℕ) : ℕ := (2 * u - 1) / 5 ^ fiveValuation u

theorem five_val_center {u : ℕ} (hu : 1 ≤ u) :
    fiveValuation (center u) = fiveValuation u + 1 := by
  simp only [fiveValuation]
  rw [odd_center_coordinate hu, Nat.factorization_mul (by decide) (by omega),
    Finsupp.add_apply, (show Nat.Prime 5 by decide).factorization_self]
  omega

theorem five_root_center {u : ℕ} (hu : 1 ≤ u) : fiveRoot (center u) = fiveRoot u := by
  rw [fiveRoot, odd_center_coordinate hu, five_val_center hu, pow_succ',
    Nat.mul_div_mul_left _ _ (by decide : 0 < (5 : ℕ))]
  rfl

noncomputable def twoColor (seed : ℕ → ℝ) (u : ℕ) : ℝ :=
  (-1 : ℝ) ^ fiveValuation u * seed (fiveRoot u)

theorem two_color_center {u : ℕ} (hu : 1 ≤ u) (seed : ℕ → ℝ) :
    twoColor seed (center u) = -twoColor seed u := by
  simp only [twoColor, five_val_center hu, five_root_center hu, pow_succ]
  ring

private theorem two_color_square_eq_one (seed : ℕ → ℝ) (hseed : ∀ r : ℕ, (seed r) ^ 2 = 1)
    (u : ℕ) : (twoColor seed u) ^ 2 = 1 := by
  have h : ((-1 : ℝ) ^ fiveValuation u) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm (fiveValuation u) 2, pow_mul]
    norm_num
  simp [twoColor, mul_pow, h, hseed]

/-- A single nonnegative weight can have identically zero center overlap.
The compatible AP size bounds for a specific seed are a separate estimate. -/
theorem two_color_weight_nonnegative_and_disjoint (seed : ℕ → ℝ)
    (hseed : ∀ r : ℕ, (seed r) ^ 2 = 1) {u : ℕ} (hu : 1 ≤ u) :
    0 ≤ 1 + twoColor seed u ∧
      (1 + twoColor seed u) * (1 + twoColor seed (center u)) = 0 := by
  have h := two_color_square_eq_one seed hseed u
  have hP : (twoColor seed u - 1) * (twoColor seed u + 1) = 0 := by nlinarith only [h]
  constructor
  · rcases mul_eq_zero.mp hP with hA | hA <;> linarith only [hA]
  · rw [two_color_center hu]
    nlinarith only [h]

#print axioms prime_center_split
#print axioms prime_center_wheel_split
#print axioms prime_center_mod_six
#print axioms prime_center_complete_split
#print axioms same_index_two_windows
#print axioms cofactor_window_forward
#print axioms physical_center_inverse
#print axioms exceptional_physical_scales
#print axioms exceptional_three_physical_scales
#print axioms same_index_prime_indicators
#print axioms same_wheel_prime_weights
#print axioms fixed_wheel_index
#print axioms selected_210_weights
#print axioms index_window_spectrum
#print axioms common_minor_width
#print axioms true_centers_sum_reindex
#print axioms shifted_row_agrees_iff
#print axioms physical_scale_multiplicity
#print axioms positive_windows_reindex
#print axioms two_color_center
#print axioms two_color_weight_nonnegative_and_disjoint
#print axioms Conjectures.Cuts.Task83b0918ec06adfbe3b67046d

end Chen39CenterAP83SameIndex
