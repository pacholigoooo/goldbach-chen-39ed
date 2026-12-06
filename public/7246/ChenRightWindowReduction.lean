import Mathlib
import Conjectures.Goldbach.ChenPrescribedProgressions

/-!
# Two Chen representations with a congruent summand

The published prescribed-progression estimate supplies the analytic input.
Outside a set of at most X to a power strictly less than one, the targets n and
n+6 in the right half of a dyadic interval have two Chen representations with
congruent first summands for each modulus between seven and a fixed power of
log X that is coprime to thirty. The witnesses may depend on the modulus.
-/

namespace ChenResidueTransfer

open scoped Classical
open Finset

def Chen (p : ℕ) : Prop := p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2

def RowRep (d n : ℕ) (a b : Fin d) : Prop :=
  ∃ p q : ℕ, Chen p ∧ Chen q ∧ p + q = n ∧ p % d = a.val ∧ q % d = b.val

def Compatible {d : ℕ} (a b : Fin d) : Prop :=
  (a.val * (a.val + 2) * b.val * (b.val + 2)).Coprime d

def LocalRows (d n : ℕ) : Prop :=
  ∃ a b c : Fin d, Compatible a b ∧ Compatible a c ∧
    n % d = (a.val + b.val) % d ∧ (n + 6) % d = (a.val + c.val) % d

noncomputable def badRow (Y d : ℕ) (a b : Fin d) : Finset ℕ :=
  (Icc Y (2 * Y)).filter (fun n =>
    n % 6 = 4 ∧ n % d = (a.val + b.val) % d ∧ ¬ RowRep d n a b)

noncomputable def bucket (Y d : ℕ) (i : Fin d × Fin d) : Finset ℕ :=
  if Compatible i.1 i.2 then badRow Y d i.1 i.2 else ∅

noncomputable def exceptions (Y d : ℕ) : Finset ℕ :=
  (univ : Finset (Fin d × Fin d)).biUnion (bucket Y d)

def Matched (d n : ℕ) : Prop :=
  ∃ p q r s : ℕ, Chen p ∧ Chen q ∧ Chen r ∧ Chen s ∧
    p + q = n ∧ r + s = n + 6 ∧ p % d = r % d

def Shared (n : ℕ) : Prop :=
  ∃ p q : ℕ, Chen p ∧ Chen q ∧ p + q = n ∧ Chen (q + 6)

noncomputable def badTargets (X d : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter
    (fun n => n % 6 = 4 ∧ LocalRows d n ∧ ¬ Matched d n)

theorem shared_implies_matched {n : ℕ} (h : Shared n) (d : ℕ) : Matched d n := by
  obtain ⟨p, q, hp, hq, hsum, h6⟩ := h
  exact ⟨p, q, p, q + 6, hp, hq, hp, h6, hsum, by omega, rfl⟩

theorem matched_iff_shared {d n : ℕ} (hd : n + 6 < d) : Matched d n ↔ Shared n := by
  refine ⟨?_, fun h => shared_implies_matched h d⟩
  rintro ⟨p, q, r, s, hp, hq, _, hs, hpq, hrs, hmod⟩
  have hpr : p = r := by
    simpa [Nat.mod_eq_of_lt (show p < d by omega), Nat.mod_eq_of_lt (show r < d by omega)] using hmod
  have hs' : q + 6 = s := by omega
  exact ⟨p, q, hp, hq, hpq, hs' ▸ hs⟩

private def representative {d : ℕ} [NeZero d] (a : ZMod d) : Fin d := ⟨a.val, a.val_lt⟩

private theorem compatible_of_nonzero {d : ℕ} (hd : d.Prime) [NeZero d] [Fact d.Prime]
    (a b : ZMod d) (ha : a ≠ 0) (ha2 : a + 2 ≠ 0) (hb : b ≠ 0) (hb2 : b + 2 ≠ 0) :
    Compatible (representative a) (representative b) := by
  apply Nat.Coprime.symm
  apply hd.coprime_iff_not_dvd.mpr
  intro hdiv
  have hzero := (ZMod.natCast_eq_zero_iff _ d).2 hdiv
  change ((a.val * (a.val + 2) * b.val * (b.val + 2) : ℕ) : ZMod d) = 0 at hzero
  push_cast at hzero
  simp only [ZMod.natCast_zmod_val] at hzero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha2) hb) hb2) hzero

theorem local_prime (d n : ℕ) (hd : d.Prime) (h7 : 7 ≤ d) : LocalRows d n := by
  let : NeZero d := ⟨hd.ne_zero⟩
  let : Fact d.Prime := ⟨hd⟩
  let u : ZMod d := n
  let L : List (ZMod d) := [0, -2, u, u + 2, u + 6, u + 8]
  have hcard : L.toFinset.card < (univ : Finset (ZMod d)).card := by
    have hlen : L.toFinset.card ≤ 6 := L.toFinset_card_le
    simpa only [card_univ, ZMod.card] using (show L.toFinset.card < d by omega)
  obtain ⟨a, _, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hne : ∀ k ∈ L, a ≠ k := by
    rintro k hk rfl
    exact hnot (List.mem_toFinset.mpr hk)
  have ha := hne 0 (by simp [L])
  have ha2 : a + 2 ≠ 0 := by
    intro h
    apply hne (-2) (by simp [L])
    linear_combination h
  have hb : u - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne u (by simp [L])))
  have hb2 : u - a + 2 ≠ 0 := by
    intro h
    apply hne (u + 2) (by simp [L])
    linear_combination -h
  have hc : u + 6 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (hne (u + 6) (by simp [L])))
  have hc2 : u + 6 - a + 2 ≠ 0 := by
    intro h
    apply hne (u + 8) (by simp [L])
    linear_combination -h
  refine ⟨representative a, representative (u - a), representative (u + 6 - a),
    compatible_of_nonzero hd _ _ ha ha2 hb hb2, compatible_of_nonzero hd _ _ ha ha2 hc hc2, ?_, ?_⟩
  · apply (ZMod.natCast_eq_natCast_iff' _ _ d).mp
    change (n : ZMod d) = ((a.val + (u - a).val : ℕ) : ZMod d)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    dsimp [u]
    ring
  · apply (ZMod.natCast_eq_natCast_iff' _ _ d).mp
    change ((n + 6 : ℕ) : ZMod d) = ((a.val + (u + 6 - a).val : ℕ) : ZMod d)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    dsimp [u]
    ring

private theorem compatible_of_projections {d : ℕ} (hd : 0 < d) {A B : Fin d}
    (h : ∀ p ∈ d.primeFactors, ∃ a b : ℕ, A.val ≡ a [MOD p] ∧ B.val ≡ b [MOD p] ∧
      (a * (a + 2) * b * (b + 2)).Coprime p) : Compatible A B := by
  by_contra hf
  obtain ⟨p, hp, hprod, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hf
  obtain ⟨a, b, ha, hb, hc⟩ := h p (hp.mem_primeFactors hpd hd.ne')
  have hcong := (((ha.mul (ha.add_right 2)).mul hb).mul (hb.add_right 2))
  have hzero := hcong.symm.trans (Nat.modEq_zero_iff_dvd.mpr hprod)
  exact (hp.coprime_iff_not_dvd.mp hc.symm) (Nat.modEq_zero_iff_dvd.mp hzero)

theorem local_coprime_thirty (d n : ℕ) (hd : 0 < d) (h30 : d.Coprime 30) : LocalRows d n := by
  classical
  let : NeZero d := ⟨hd.ne'⟩
  have hloc : ∀ p ∈ d.primeFactors, ∃ a b c : ℕ,
      (a * (a + 2) * b * (b + 2)).Coprime p ∧ (a * (a + 2) * c * (c + 2)).Coprime p ∧
      n ≡ a + b [MOD p] ∧ n + 6 ≡ a + c [MOD p] := by
    intro p hmem
    have hp := Nat.prime_of_mem_primeFactors hmem
    have h7 : 7 ≤ p := by
      by_contra! hsmall
      have hdiv : p ∣ 30 := by
        interval_cases p <;> first | decide | norm_num at hp
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, Nat.dvd_of_mem_primeFactors hmem, hdiv⟩) h30
    obtain ⟨a, b, c, hab, hac, hsum, hsum'⟩ := local_prime p n hp h7
    exact ⟨a, b, c, hab, hac, hsum, hsum'⟩
  choose a b c hab hac hsum hsum' using hloc
  let f (p : ℕ) := if hmem : p ∈ d.primeFactors then a p hmem else 0
  let K := Nat.chineseRemainderOfFinset f id d.primeFactors
    (fun p hmem => (Nat.prime_of_mem_primeFactors hmem).ne_zero)
    (fun p hp q hq hne =>
      (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  let A : Fin d := ⟨K.val % d, Nat.mod_lt _ hd⟩
  have hA (p : ℕ) (hp : p ∈ d.primeFactors) : A.val ≡ a p hp [MOD p] := by
    have hproj : K.val ≡ a p hp [MOD p] := by
      have hk := K.property p hp
      change K.val ≡ f p [MOD p] at hk
      simpa only [f, dite_eq_left hp] using hk
    exact ((Nat.mod_modEq K.val d).of_dvd (Nat.dvd_of_mem_primeFactors hp)).trans hproj
  have completeRow (t : ℕ) : ∃ B : Fin d, t ≡ A.val + B.val [MOD d] := by
    let z : ZMod d := (t : ZMod d) - (A.val : ZMod d)
    refine ⟨representative z, (ZMod.natCast_eq_natCast_iff' _ _ d).mp ?_⟩
    change (t : ZMod d) = ((A.val + z.val : ℕ) : ZMod d)
    push_cast
    simp only [ZMod.natCast_zmod_val]
    dsimp [z]
    ring
  obtain ⟨B, hAB⟩ := completeRow n
  obtain ⟨C, hAC⟩ := completeRow (n + 6)
  refine ⟨A, B, C, ?_, ?_, hAB, hAC⟩
  · apply compatible_of_projections hd
    intro p hp
    have heq := ((hAB.of_dvd (Nat.dvd_of_mem_primeFactors hp)).symm.trans (hsum p hp))
    exact ⟨a p hp, b p hp, hA p hp, (hA p hp).add_left_cancel heq, hab p hp⟩
  · apply compatible_of_projections hd
    intro p hp
    have heq := ((hAC.of_dvd (Nat.dvd_of_mem_primeFactors hp)).symm.trans (hsum' p hp))
    exact ⟨a p hp, c p hp, hA p hp, (hA p hp).add_left_cancel heq, hac p hp⟩

private theorem row_of_not_exception {Y d n : ℕ} {a b : Fin d}
    (hY : n ∈ Icc Y (2 * Y)) (h6 : n % 6 = 4) (hab : Compatible a b)
    (hmod : n % d = (a.val + b.val) % d) (h : n ∉ exceptions Y d) : RowRep d n a b := by
  by_contra hn
  apply h
  apply mem_biUnion.mpr
  refine ⟨(a, b), mem_univ _, ?_⟩
  simpa [bucket, hab, badRow] using
    (show n ∈ badRow Y d a b from mem_filter.mpr ⟨hY, h6, hmod, hn⟩)

private theorem bad_subset (X d : ℕ) (hX : 12 ≤ X) :
    badTargets X d ⊆ exceptions (X + 6) d ∪ (exceptions (X + 6) d).image (fun m => m - 6) := by
  intro n hn
  obtain ⟨hw, h6, hloc, hf⟩ := mem_filter.mp hn
  obtain ⟨hl, hu⟩ := mem_Icc.mp hw
  have hwin : n ∈ Icc (X + 6) (2 * (X + 6)) := mem_Icc.mpr (by omega)
  have hwin' : n + 6 ∈ Icc (X + 6) (2 * (X + 6)) := mem_Icc.mpr (by omega)
  by_cases hn0 : n ∈ exceptions (X + 6) d
  · exact mem_union_left _ hn0
  by_cases hn1 : n + 6 ∈ exceptions (X + 6) d
  · exact mem_union_right _ (mem_image.mpr ⟨n + 6, hn1, by omega⟩)
  obtain ⟨a, b, c, hab, hac, hnb, hnc⟩ := hloc
  obtain ⟨p, q, hp, hq, hpq, hpa, _⟩ := row_of_not_exception hwin h6 hab hnb hn0
  obtain ⟨r, s, hr, hs, hrs, hra, _⟩ := row_of_not_exception hwin' (by omega) hac hnc hn1
  exact (hf ⟨p, q, r, s, hp, hq, hr, hs, hpq, hrs, hpa.trans hra.symm⟩).elim

theorem finite_bound (X d : ℕ) (hX : 12 ≤ X) (B : ℝ) (hB : 0 ≤ B)
    (hrows : ∀ a b : Fin d, Compatible a b → ((badRow (X + 6) d a b).card : ℝ) ≤ B) :
    ((badTargets X d).card : ℝ) ≤ 2 * (d : ℝ) ^ 2 * B := by
  let Y := X + 6
  have hbucket : ∀ i : Fin d × Fin d, (bucket Y d i).card ≤ ⌊B⌋₊ := by
    intro i
    apply Nat.le_floor
    by_cases hi : Compatible i.1 i.2
    · simpa [bucket, hi, Y] using hrows i.1 i.2 hi
    · simpa [bucket, hi] using hB
  have hwhole : (exceptions Y d).card ≤ d ^ 2 * ⌊B⌋₊ := by
    have hcount := card_biUnion_le_card_mul (univ : Finset (Fin d × Fin d))
      (bucket Y d) ⌊B⌋₊ (fun i _ => hbucket i)
    simpa [exceptions, sq] using hcount
  have htwo : (badTargets X d).card ≤ 2 * (exceptions Y d).card := by
    have hsub := card_le_card (bad_subset X d hX)
    have hun := card_union_le (exceptions Y d) ((exceptions Y d).image (fun m => m - 6))
    have him : ((exceptions Y d).image (fun m => m - 6)).card ≤ (exceptions Y d).card := card_image_le
    change (badTargets X d).card ≤ ((exceptions Y d) ∪ (exceptions Y d).image (fun m => m - 6)).card at hsub
    omega
  have htot : (badTargets X d).card ≤ 2 * d ^ 2 * ⌊B⌋₊ := by
    calc
      _ ≤ 2 * (exceptions Y d).card := htwo
      _ ≤ 2 * (d ^ 2 * ⌊B⌋₊) := Nat.mul_le_mul_left 2 hwhole
      _ = _ := by rw [Nat.mul_assoc]
  have hre : ((badTargets X d).card : ℝ) ≤ 2 * (d : ℝ) ^ 2 * (⌊B⌋₊ : ℝ) := by exact_mod_cast htot
  exact hre.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hB) (by positivity))

def ProgressionEstimate (k : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ T : ℕ, ∀ Y : ℕ, T ≤ Y →
    ∀ d : ℕ, 1 ≤ d → d.Coprime 6 → (d : ℝ) ≤ (Real.log (Y : ℝ)) ^ k →
      ∀ a b : Fin d, Compatible a b → ((badRow Y d a b).card : ℝ) ≤ ((Y : ℝ) / d) ^ (1 - δ)

private theorem accepted_progression (k : ℕ) : ProgressionEstimate k := by
  obtain ⟨δ, hδ, hδ1, T, hT⟩ := Conjectures.Goldbach.ChenPrescribedProgressions k
  refine ⟨δ, hδ, hδ1, T, ?_⟩
  intro Y hY d hd hcop hlog a b hab
  exact hT Y hY d a.val b.val hd hcop hlog a.isLt b.isLt hab

open Filter

private theorem log_power_bound (k : ℕ) {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ k ≤ c * (X : ℝ) ^ e := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) he).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).bound hc
  filter_upwards [h] with X hX
  change ‖(Real.log (X : ℝ)) ^ (k : ℝ)‖ ≤ c * ‖(X : ℝ) ^ e‖ at hX
  rwa [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg X) k),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) e)] at hX

noncomputable def mismatch (X d : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ ¬ Matched d n)

theorem uniform_moduli_of_progressions (k : ℕ) (h : ProgressionEstimate k) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ S : ℕ, ∀ X : ℕ, S ≤ X →
      ∀ d : ℕ, d.Coprime 30 → 7 ≤ d → (d : ℝ) ≤ (Real.log (X : ℝ)) ^ k →
        ((mismatch X d).card : ℝ) ≤ (X : ℝ) ^ (1 - η) := by
  obtain ⟨δ, hδ, hδ1, T, hT⟩ := h
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    (log_power_bound (2 * k) (show 0 < δ / 2 by linarith) (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨δ / 2, by linarith, by linarith, max 12 (max T S), ?_⟩
  intro X hX d h30 h7 hd
  have hx : 12 ≤ X := (le_max_left _ _).trans hX
  have hts : max T S ≤ X := (le_max_right _ _).trans hX
  have hTX : T ≤ X := (le_max_left _ _).trans hts
  have hSX : S ≤ X := (le_max_right _ _).trans hts
  have hxR : (12 : ℝ) ≤ X := by exact_mod_cast hx
  have hdR : (7 : ℝ) ≤ d := by exact_mod_cast h7
  have hcop : d.Coprime 6 := h30.coprime_dvd_right (by decide)
  have hxlog : Real.log (X : ℝ) ≤ Real.log ((X + 6 : ℕ) : ℝ) := by
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have hdlog := hd.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg X) hxlog k)
  have hbase : (((X + 6 : ℕ) : ℝ) / d) ^ (1 - δ) ≤ (X : ℝ) ^ (1 - δ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    apply (div_le_iff₀ (show 0 < (d : ℝ) by linarith)).mpr
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ X by positivity) (show 0 ≤ (d : ℝ) - 7 by linarith)]
  have hfinite := finite_bound X d hx ((X : ℝ) ^ (1 - δ)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun a b hab => (hT (X + 6) (by omega) d (by omega) hcop hdlog a b hab).trans hbase)
  have hset : mismatch X d = badTargets X d := by
    ext n
    simp [mismatch, badTargets, local_coprime_thirty d n (by omega) h30]
  rw [← hset] at hfinite
  have hg := hS X hSX
  have hpow : (d : ℝ) ^ 2 ≤ (Real.log (X : ℝ)) ^ (2 * k) := by
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hd 2
  have hmul : 2 * (d : ℝ) ^ 2 ≤ (X : ℝ) ^ (δ / 2) := by linarith
  calc
    _ ≤ 2 * (d : ℝ) ^ 2 * (X : ℝ) ^ (1 - δ) := hfinite
    _ ≤ (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (1 - δ) :=
      mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (X : ℝ) ^ (1 - δ / 2) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring

noncomputable def anyMismatch (X k : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
    ∃ d : ℕ, d.Coprime 30 ∧ 7 ≤ d ∧ (d : ℝ) ≤ (Real.log (X : ℝ)) ^ k ∧ ¬ Matched d n)

theorem simultaneous_moduli_of_progressions (k : ℕ) (h : ProgressionEstimate k) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ((anyMismatch X k).card : ℝ) ≤ (X : ℝ) ^ (1 - γ) := by
  obtain ⟨η, hη, hη1, U, hU⟩ := uniform_moduli_of_progressions k h
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    (log_power_bound k (show 0 < η / 2 by linarith) (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨V, hV⟩ := eventually_atTop.mp
    (log_power_bound 0 (show 0 < η / 2 by linarith) (show (0 : ℝ) < 1 / 2 by norm_num))
  refine ⟨η / 2, by linarith, by linarith, max 1 (max U (max S V)), ?_⟩
  intro X hX
  have h1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hmax : max U (max S V) ≤ X := (le_max_right _ _).trans hX
  have hUX : U ≤ X := (le_max_left _ _).trans hmax
  have hsv : max S V ≤ X := (le_max_right _ _).trans hmax
  let L := Real.log (X : ℝ) ^ k
  let I := (range (⌊L⌋₊ + 1)).filter (fun d : ℕ => d.Coprime 30 ∧ 7 ≤ d)
  let B := (X : ℝ) ^ (1 - η)
  have hL : 0 ≤ L := pow_nonneg (Real.log_natCast_nonneg X) _
  have hB : 0 ≤ B := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hbudget : (I.card : ℝ) ≤ (X : ℝ) ^ (η / 2) := by
    have hc : I.card ≤ ⌊L⌋₊ + 1 := by
      simpa using card_filter_le (s := range (⌊L⌋₊ + 1)) (fun d : ℕ => d.Coprime 30 ∧ 7 ≤ d)
    have hcR : (I.card : ℝ) ≤ (⌊L⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    have hlog : L ≤ 1 / 2 * (X : ℝ) ^ (η / 2) := hS X ((le_max_left _ _).trans hsv)
    have hone : (1 : ℝ) ≤ 1 / 2 * (X : ℝ) ^ (η / 2) := by
      simpa using hV X ((le_max_right _ _).trans hsv)
    linarith [Nat.floor_le hL]
  have hsub : anyMismatch X k ⊆ I.biUnion (mismatch X) := by
    intro n hn
    obtain ⟨hw, h6, d, hd, h7, hlog, hfail⟩ := mem_filter.mp hn
    refine mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_range.mpr ?_, hd, h7⟩,
      mem_filter.mpr ⟨hw, h6, hfail⟩⟩
    exact Nat.lt_succ_of_le (Nat.le_floor hlog)
  have hrow : ∀ d ∈ I, (mismatch X d).card ≤ ⌊B⌋₊ := by
    intro d hd
    obtain ⟨hr, hp, h7⟩ := mem_filter.mp hd
    have hb : d ≤ ⌊L⌋₊ := Nat.le_of_lt_succ (mem_range.mp hr)
    have hbR : (d : ℝ) ≤ (⌊L⌋₊ : ℝ) := by exact_mod_cast hb
    exact Nat.le_floor (hU X hUX d hp h7 (hbR.trans (Nat.floor_le hL)))
  have htot := (card_le_card hsub).trans (card_biUnion_le_card_mul I (mismatch X) ⌊B⌋₊ hrow)
  have hre : ((anyMismatch X k).card : ℝ) ≤ (I.card : ℝ) * (⌊B⌋₊ : ℝ) := by exact_mod_cast htot
  calc
    _ ≤ (X : ℝ) ^ (η / 2) * B :=
      hre.trans (mul_le_mul hbudget (Nat.floor_le hB) (by positivity) (by positivity))
    _ = (X : ℝ) ^ (1 - η / 2) := by
      dsimp [B]
      rw [← Real.rpow_add (by positivity)]
      congr 1
      ring

theorem simultaneous_matching (k : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ T : ℕ, ∀ X : ℕ, T ≤ X →
      ((anyMismatch X k).card : ℝ) ≤ (X : ℝ) ^ (1 - γ) :=
  simultaneous_moduli_of_progressions k (accepted_progression k)

end ChenResidueTransfer

/-!
## An inverse-moment reduction for the shared Chen summand problem

The verified modulus bound removes targets with a missing congruence match.
On the remaining targets, an upper bound for the average reciprocal of one
plus the number of genuine representations would count the exceptional targets.
The reciprocal estimate appears as an explicit hypothesis.
-/

namespace ChenCorrelationReduction

open Finset ChenResidueTransfer
open scoped Classical

abbrev P2 (n : ℕ) : Prop := n.primeFactorsList.length ≤ 2

abbrev LeftEndpoint (p : ℕ) : Prop := p.Prime ∧ P2 (p + 2)

abbrev RightEndpoint (q : ℕ) : Prop :=
  (q.Prime ∧ P2 (q + 2)) ∧ (q + 6).Prime ∧ P2 (q + 6 + 2)

abbrev HasRepresentation (n : ℕ) : Prop :=
  ∃ p ∈ range (n + 1), LeftEndpoint p ∧ RightEndpoint (n - p)

def FrozenClaim : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (((Icc (X + X / 2 + 1) (2 * X)).filter
      (fun n => n % 6 = 4 ∧ ¬ HasRepresentation n)).card : ℝ) ≤ C * (X : ℝ) ^ (1 - δ)

noncomputable def representingPrimes (n : ℕ) : Finset ℕ :=
  (range (n + 1)).filter (fun p => LeftEndpoint p ∧ RightEndpoint (n - p))

noncomputable def R (n : ℕ) : ℕ := (representingPrimes n).card

theorem R_eq_zero_iff (n : ℕ) : R n = 0 ↔ ¬ HasRepresentation n := by
  constructor
  · intro hZero hRep
    obtain ⟨p, hp, hLeft, hRight⟩ := hRep
    have hMem : p ∈ representingPrimes n := mem_filter.mpr ⟨hp, hLeft, hRight⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨p, hMem⟩)) hZero
  · intro hFail
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact hFail ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

noncomputable def matchedTargets (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
    ∀ d : ℕ, d.Coprime 30 → 7 ≤ d → (d : ℝ) ≤ Real.log (X : ℝ) → Matched d n)

private noncomputable def failures (X : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧ ¬ HasRepresentation n)

private noncomputable def matchedFailures (X : ℕ) : Finset ℕ :=
  (matchedTargets X).filter (fun n => ¬ HasRepresentation n)

noncomputable def inverseMoment (X : ℕ) : ℝ :=
  ∑ n ∈ matchedTargets X, 1 / (1 + (R n : ℝ))

/-- An upper bound for the reciprocal sum over the targets with all required congruence matches. -/
def InverseMomentEstimate : Prop :=
  ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    inverseMoment X ≤ C * (X : ℝ) ^ (1 - η)

private theorem failures_subset (X : ℕ) :
    failures X ⊆ anyMismatch X 1 ∪ matchedFailures X := by
  intro n hn
  obtain ⟨hWindow, hSix, hFail⟩ := mem_filter.mp hn
  by_cases hMatched : ∀ d : ℕ, d.Coprime 30 → 7 ≤ d →
      (d : ℝ) ≤ Real.log (X : ℝ) → Matched d n
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hWindow, hSix, hMatched⟩, hFail⟩)
  · push Not at hMatched
    obtain ⟨d, hd, hSeven, hLog, hMismatch⟩ := hMatched
    exact mem_union_left _ (mem_filter.mpr ⟨hWindow, hSix, d, hd, hSeven,
      by simpa only [pow_one] using hLog, hMismatch⟩)

private theorem matched_failures_le_moment (X : ℕ) :
    ((matchedFailures X).card : ℝ) ≤ inverseMoment X := by
  have hTerm (n : ℕ) (hn : n ∈ matchedFailures X) : 1 / (1 + (R n : ℝ)) = 1 := by
    have hZero := (R_eq_zero_iff n).2 (mem_filter.mp hn).2
    simp [hZero]
  unfold inverseMoment
  calc
    _ = ∑ n ∈ matchedFailures X, 1 / (1 + (R n : ℝ)) := by
      rw [sum_congr rfl hTerm]
      simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => by positivity)

/-- The verified simultaneous matching bound leaves only the stated inverse-moment estimate. -/
theorem frozen_claim_of_inverse_moment (hMoment : InverseMomentEstimate) : FrozenClaim := by
  obtain ⟨γ, hγ, hγ₁, T, hT⟩ := simultaneous_matching 1
  obtain ⟨η, C, hη, hC, U, hU⟩ := hMoment
  let δ := min γ η
  refine ⟨δ, C + 1, lt_min hγ hη, (min_le_left γ η).trans_lt hγ₁, by positivity,
    max 1 (max T U), ?_⟩
  intro X hX
  have hTU : max T U ≤ X := (le_max_right _ _).trans hX
  have hOne : (1 : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hX)
  have hBad := hT X ((le_max_left _ _).trans hTU)
  have hInverse := hU X ((le_max_right _ _).trans hTU)
  have hUnion := (card_le_card (failures_subset X)).trans
    (card_union_le (anyMismatch X 1) (matchedFailures X))
  have hCard : ((failures X).card : ℝ) ≤
      ((anyMismatch X 1).card : ℝ) + ((matchedFailures X).card : ℝ) := by exact_mod_cast hUnion
  have hPowerγ : (X : ℝ) ^ (1 - γ) ≤ (X : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_left γ η) 1)
  have hPowerη : (X : ℝ) ^ (1 - η) ≤ (X : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hOne (sub_le_sub_left (min_le_right γ η) 1)
  have hMatched := (matched_failures_le_moment X).trans hInverse
  have hScaled := mul_le_mul_of_nonneg_left hPowerη hC.le
  change ((failures X).card : ℝ) ≤ (C + 1) * (X : ℝ) ^ (1 - δ)
  linarith only [hCard, hBad, hMatched, hPowerγ, hScaled]

/-- The conditional conclusion in the precise frozen statement of Task39ed11f55ca954f1bb1e72b3. -/
theorem frozen_statement_of_inverse_moment (hMoment : InverseMomentEstimate) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Icc (X + X / 2 + 1) (2 * X)).filter (fun n => n % 6 = 4 ∧
        ¬∃ p ∈ range (n + 1), (p.Prime ∧ (p + 2).primeFactorsList.length ≤ 2) ∧
          ((n - p).Prime ∧ (n - p + 2).primeFactorsList.length ≤ 2) ∧
          (n - p + 6).Prime ∧ (n - p + 6 + 2).primeFactorsList.length ≤ 2)).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ) :=
  frozen_claim_of_inverse_moment hMoment


end ChenCorrelationReduction
