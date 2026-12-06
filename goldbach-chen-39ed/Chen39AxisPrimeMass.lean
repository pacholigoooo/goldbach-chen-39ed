import Chen39HalfDivisorKernel
import Chen39HalfDivisorParity

namespace Chen39AxisPrimeMass

open Finset ArithmeticFunction Chen39HalfDivisorParity Chen39RoughWitnessCount
open scoped BigOperators

noncomputable section

def indicator (m : ℕ) : ℝ := if m.Prime then 1 else 0

def properFactors (m : ℕ) : Finset ℕ := m.primeFactors.filter (· < m)

def logMass (m p : ℕ) : ℝ := Real.log (p : ℝ) / Real.log (m : ℝ)

theorem full_mass {m : ℕ} (hm : 1 < m) (hs : Squarefree m) :
    ∑ p ∈ m.primeFactors, logMass m p = 1 := by
  have hprod : ∏ p ∈ m.primeFactors, (p : ℝ) = (m : ℝ) := by
    simpa only [Nat.cast_prod] using
      congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hs)
  have hne (p : ℕ) (hp : p ∈ m.primeFactors) : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hlog := Real.log_prod hne
  rw [hprod] at hlog
  unfold logMass
  rw [← sum_div, ← hlog, div_self (Real.log_pos (by exact_mod_cast hm)).ne']

theorem proper_mass {m : ℕ} (hm : 1 < m) (hs : Squarefree m) :
    ∑ p ∈ properFactors m, logMass m p = 1-indicator m := by
  by_cases hp : m.Prime
  · have hempty : properFactors m = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p h
      obtain ⟨hmem,hlt⟩ := mem_filter.mp h
      rw [hp.primeFactors, mem_singleton] at hmem
      omega
    simp [hempty, indicator, hp]
  · have hsame : properFactors m = m.primeFactors := by
      apply filter_eq_self.mpr
      intro p h
      obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp h
      exact lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) (fun e => hp (e ▸ hprime))
    simp [hsame, indicator, hp, full_mass hm hs]

theorem mass_nonneg {m p : ℕ} (hm : 1 < m) (hp : p ∈ properFactors m) :
    0 ≤ logMass m p := by
  have h := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.le))
    (Real.log_pos (by exact_mod_cast hm)).le

def cross (u w D : ℕ) : ℝ :=
  ∑ r ∈ properFactors u, logMass u r *
    ∑ s ∈ (properFactors w).filter (fun s => r*s ≤ D), logMass w s

theorem cross_bounds {u w : ℕ} (D : ℕ) (hu : 1 < u) (hw : 1 < w)
    (hsu : Squarefree u) (hsw : Squarefree w) :
    0 ≤ cross u w D ∧ cross u w D ≤ (1-indicator u)*(1-indicator w) := by
  constructor
  · exact sum_nonneg fun r hr => mul_nonneg (mass_nonneg hu hr)
      (sum_nonneg fun s hs => mass_nonneg hw (mem_filter.mp hs).1)
  · unfold cross
    calc
      _ ≤ ∑ r ∈ properFactors u, logMass u r *
          ∑ s ∈ properFactors w, logMass w s := by
        apply sum_le_sum
        intro r hr
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
            (fun s hs _ => mass_nonneg hw hs)) (mass_nonneg hu hr)
      _ = _ := by rw [← sum_mul, proper_mass hu hsu, proper_mass hw hsw]

def axis (m D : ℕ) : ℝ :=
  if moebius m = -1 then shortSum m D / Real.log (m : ℝ) else 0

theorem gated_identity {m : ℕ} (hm : 1 < m) (hs : Squarefree m) :
    (if moebius m = -1 then halfSum m / Real.log (m : ℝ) else 0) = indicator m := by
  have h := prime_log_eq_gated_half hm hs
  have hl := (Real.log_pos (show (1 : ℝ) < (m : ℝ) by exact_mod_cast hm)).ne'
  by_cases ho : moebius m = -1
  · simp only [ite_eq_left ho] at h ⊢
    rw [← h]
    by_cases hp : m.Prime <;> simp [indicator, hp, hl]
  · have hnp : ¬m.Prime := fun hp => ho (moebius_apply_prime hp)
    simp [ho, indicator, hnp]

def fee (m K : ℕ) (E : ℝ) : ℝ := E*(2:ℝ)^K / Real.log (m : ℝ)

theorem axis_le {m D K : ℕ} {E : ℝ} (hm : 1 < m) (hs : Squarefree m)
    (hK : m.primeFactorsList.length ≤ K) (he : 0 ≤ E)
    (hd : Real.log (m:ℝ) - 2*Real.log ((D+1:ℕ):ℝ) ≤ E) :
    axis m D ≤ indicator m + fee m K E := by
  have hl := Real.log_pos (show (1 : ℝ) < (m : ℝ) by exact_mod_cast hm)
  have hi := gated_identity hm hs
  have hc : (m.divisors.card : ℝ) ≤ (2 : ℝ)^K := by
    exact_mod_cast prime_factor_cap_divisors hs hK
  have hdiff := (short_sum_error he hd).trans (mul_le_mul_of_nonneg_left hc he)
  rw [← hi]
  by_cases ho : moebius m = -1
  · simp only [axis, ite_eq_left ho, fee]
    have h := (abs_le.mp hdiff).1
    have hu : shortSum m D ≤ halfSum m + E*(2:ℝ)^K := by linarith only [h]
    simpa only [add_div] using div_le_div_of_nonneg_right hu hl.le
  · simp only [axis, ite_eq_right ho, zero_add, fee]
    exact div_nonneg (mul_nonneg he (by positivity)) hl.le

theorem scalar_return {i j a b c e f : ℝ} (ha : a ≤ i+e) (hb : b ≤ j+f)
    (hc : c ≤ (1-i)*(1-j)) : a+b-1+c-e-f ≤ i*j := by
  nlinarith only [ha,hb,hc]

theorem parity_partition (p q : Prop) [Decidable p] [Decidable q]
    {c a b z e f v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (ht : c+a+b+z=1) (he : e ≤ 1) (hf : f ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hp : p → c=0 ∧ a=0 ∧ e=0) (hq : q → c=0 ∧ b=0 ∧ f=0) :
    c+f*a+e*b+v*(e+f-1)*z ≤ (if ¬p ∧ ¬q then 1 else 0) := by
  by_cases h₁ : p
  · obtain ⟨hc,ha',he'⟩ := hp h₁
    have hnegative := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr hf)) hz
    simpa [hc,ha',he',h₁] using hnegative
  by_cases h₂ : q
  · obtain ⟨hc,hb',hf'⟩ := hq h₂
    have hnegative := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr he)) hz
    simpa [hc,hb',hf',h₂] using hnegative
  have hl : v*(e+f-1) ≤ 1 := by
    calc
      _ ≤ v*1 := mul_le_mul_of_nonneg_left (by linarith) hv
      _ ≤ 1 := by simpa only [mul_one] using hv'
  have hx := mul_le_of_le_one_left ha hf
  have hy := mul_le_of_le_one_left hb he
  have ht' := mul_le_of_le_one_left hz hl
  simp only [h₁,h₂,not_false_eq_true,and_self,ite_true]
  linarith only [ht,hx,hy,ht']

theorem partition_expansion {c a b z e f l : ℝ} (ht : c+a+b+z=1) :
    c+f*a+e*b+l*z = l+(1-l)*c+(f-l)*a+(e-l)*b := by
  have h := congrArg (fun x : ℝ => l*x) ht
  nlinarith only [h]

theorem short_score_le {u w D K J : ℕ} {E F : ℝ} (hu : 1 < u) (hw : 1 < w)
    (hsu : Squarefree u) (hsw : Squarefree w)
    (hk : u.primeFactorsList.length ≤ K) (hj : w.primeFactorsList.length ≤ J)
    (he : 0 ≤ E) (hf : 0 ≤ F)
    (hdu : Real.log (u:ℝ)-2*Real.log ((D+1:ℕ):ℝ) ≤ E)
    (hdw : Real.log (w:ℝ)-2*Real.log ((D+1:ℕ):ℝ) ≤ F) :
    axis u D + axis w D - 1 + cross u w D - fee u K E - fee w J F ≤
      indicator u * indicator w :=
  scalar_return (axis_le hu hsu hk he hdu) (axis_le hw hsw hj hf hdw)
    (cross_bounds D hu hw hsu hsw).2

theorem positive_group {n : ℕ} (row : Finset ℕ) (u w b : ℕ → ℕ)
    (score weight : ℕ → ℝ)
    (hrow : ∀ q ∈ row, q ≤ n ∧ chen (n-q) ∧ chen (b q) ∧ 2 ≤ u q ∧
      w q+2=5*u q ∧ ((q=b q ∧ q+6=w q) ∨ (q=w q ∧ q+6=b q)))
    (hs : ∀ q ∈ row, score q ≤ indicator (u q)*indicator (w q))
    (hw : ∀ q ∈ row, 0 ≤ weight q) (hp : 0 < ∑ q ∈ row, weight q*score q) :
    Chen39GapSixStock.originalHit n := by
  classical
  by_contra hnone
  have nz : ∑ q ∈ row, weight q*score q ≤ 0 := by
    apply sum_nonpos
    intro q hq
    obtain ⟨hle,hp0,hb,hu,he,hh⟩ := hrow q hq
    have hnp : ¬((u q).Prime ∧ (w q).Prime) := by
      intro yes
      have hm := (Chen39TwinFactorLoss.outer_witness (by omega : n-q+q=n) hp0 hb hu he hh).mpr yes
      apply hnone
      apply (Chen39SparseRightFamilies.originalHit_iff n).mpr
      rw [Chen39SparseRightFamilies.literalSet_eq]
      exact card_pos.mpr ⟨n-q,hm⟩
    have hsig := hs q hq
    by_cases hpu : (u q).Prime
    · have hpw : ¬(w q).Prime := fun h => hnp ⟨hpu,h⟩
      simp [indicator,hpw] at hsig
      exact mul_nonpos_of_nonneg_of_nonpos (hw q hq) hsig
    · simp [indicator,hpu] at hsig
      exact mul_nonpos_of_nonneg_of_nonpos (hw q hq) hsig
  linarith only [hp,nz]

theorem finite_caps :
    (8317:ℕ)^100 ≤ (10^8)^49 ∧ (10^8:ℕ)^49 < 8318^100 ∧
    11*13*17*19*8317 > 87500000 ∧ (11*13:ℕ)^4 > 87500000 ∧
    (87500000:ℕ)^3 < (34*8317)^4*11^2 ∧ 64*87500000 < 81*8317^2 := by decide +kernel

/-- Count each affordable unordered pair at its two endpoints. -/
def shortFactorScore (s : Finset ℕ) (D : ℕ) (a : ℕ → ℝ) : ℝ :=
  1 - s.card + ∑ r ∈ s, a r * (((s.erase r).filter (fun t => r*t ≤ D)).card : ℝ)

theorem label_pair_nonpositive {s : Finset ℕ} (N : ℕ → Finset ℕ) (a : ℕ → ℝ)
    (hs : s.Nonempty) (ha : ∀ r ∈ s, 0 ≤ a r) (hcap : ∑ r ∈ s, a r ≤ 1)
    (hN : ∀ r ∈ s, N r ⊆ s.erase r) :
    1 - s.card + ∑ r ∈ s, a r * ((N r).card : ℝ) ≤ 0 := by
  have hcard : 1 ≤ s.card := card_pos.mpr hs
  have hc' : (1 : ℝ) ≤ s.card := by exact_mod_cast hcard
  have hreal := sub_nonneg.mpr hc'
  have hbound (r : ℕ) (hr : r ∈ s) : ((N r).card : ℝ) ≤ s.card - 1 := by
    have hc := card_le_card (hN r hr)
    rw [card_erase_of_mem hr] at hc
    have he : ((s.card-1 : ℕ) : ℝ) = (s.card : ℝ)-1 := by
      rw [Nat.cast_sub hcard, Nat.cast_one]
    rw [← he]
    exact_mod_cast hc
  have hsum : ∑ r ∈ s, a r * ((N r).card : ℝ)
      ≤ (∑ r ∈ s, a r) * ((s.card : ℝ)-1) := by
    rw [sum_mul]
    exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hbound r hr) (ha r hr)
  have hlast := mul_le_mul_of_nonneg_right hcap hreal
  linarith

theorem short_factor_nonpos {s : Finset ℕ} (D : ℕ) (a : ℕ → ℝ)
    (hs : s.Nonempty) (ha : ∀ r ∈ s, 0 ≤ a r) (hcap : ∑ r ∈ s, a r ≤ 1) :
    shortFactorScore s D a ≤ 0 :=
  label_pair_nonpositive _ a hs ha hcap (fun _ _ => filter_subset ..)

/-- Number the vertices of each rooted tree after its parent. -/
theorem forest_edge_count (s : Finset ℕ) (parent : ℕ → ℕ) (hs : s.Nonempty) :
    (s.filter (fun v => parent v < v ∧ parent v ∈ s)).card ≤ s.card-1 := by
  have hsub : s.filter (fun v => parent v < v ∧ parent v ∈ s) ⊆ s.erase (s.min' hs) := by
    intro v hv
    obtain ⟨hvs,hlt,hps⟩ := mem_filter.mp hv
    refine mem_erase.mpr ⟨?_,hvs⟩
    intro he
    have hmin := min'_le s (parent v) hps
    exact (not_lt_of_ge (he.le.trans hmin)) hlt
  simpa only [card_erase_of_mem (min'_mem s hs)] using card_le_card hsub

def chi3 (d : ℕ) : ℝ := if d % 3 = 2 then -1 else if d % 3 = 1 then 1 else 0

theorem character_complement {m d : ℕ} (hm : m%3=2) (hd : d ∈ m.divisors) :
    chi3 (m/d) = -chi3 d := by
  have hprod := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hc : ((d%3)*((m/d)%3))%3 = 2 := by rw [← Nat.mul_mod, hprod, hm]
  have ha := Nat.mod_lt d (by decide : 0<3)
  have hb := Nat.mod_lt (m/d) (by decide : 0<3)
  have hdres : d%3=0 ∨ d%3=1 ∨ d%3=2 := by omega
  have heres : (m/d)%3=0 ∨ (m/d)%3=1 ∨ (m/d)%3=2 := by omega
  rcases hdres with h | h | h <;> rcases heres with k | k | k <;>
    norm_num [h,k] at hc <;> norm_num [chi3,h,k]

theorem character_half {m : ℕ} (hm : 1 < m) (hs : Squarefree m) (hmod : m%3=2) :
    (∑ d ∈ m.divisors, chi3 d * (Real.log (m:ℝ) - Real.log (d:ℝ))) =
      ∑ d ∈ belowComplement m, chi3 d * (Real.log (m:ℝ) - 2*Real.log (d:ℝ)) := by
  rw [sum_divisors_in_pairs hm hs]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hdiv,hlt⟩ := mem_filter.mp hd
  have hprod := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdiv)
  have hdpos := Nat.pos_of_mem_divisors hdiv
  have hepos : 0 < m/d := lt_trans hdpos hlt
  have hlog : Real.log (m:ℝ) = Real.log (d:ℝ) + Real.log ((m/d:ℕ):ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast hdpos.ne') (by exact_mod_cast hepos.ne'),
      ← Nat.cast_mul, hprod]
  rw [character_complement hmod hdiv, hlog]
  ring

/-- The logarithmic contribution of one prime has a product over the other primes. -/
theorem character_expansion (P : Finset ℕ) (a : ℕ → ℝ) :
    (∑ s ∈ P.powerset, (∏ q ∈ s, chi3 q) *
        ∑ p ∈ P, if p ∈ s then 0 else a p) =
      ∑ p ∈ P, a p * ∏ q ∈ P.erase p, (1 + chi3 q) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have hsets : P.powerset.filter (fun s => p ∉ s) = (P.erase p).powerset := by
    ext s
    simp [subset_erase]
  calc
    _ = ∑ s ∈ P.powerset, if p ∉ s then a p * (∏ q ∈ s, chi3 q) else 0 := by
      apply sum_congr rfl
      intro s _
      by_cases h : p ∈ s <;> simp [h, mul_comm]
    _ = _ := by rw [← sum_filter, hsets, ← mul_sum, ← prod_one_add]

theorem other_inert_zero {P : Finset ℕ} {p t : ℕ} (ht : t ∈ P.erase p)
    (hi : t%3=2) : (∏ q ∈ P.erase p, (1+chi3 q)) = 0 := by
  exact prod_eq_zero ht (by simp [chi3,hi])

theorem other_split_power (P : Finset ℕ) (p : ℕ)
    (h : ∀ q ∈ P.erase p, q%3=1) :
    (∏ q ∈ P.erase p, (1+chi3 q)) = (2:ℝ)^(P.erase p).card := by
  calc
    _ = ∏ _q ∈ P.erase p, (2:ℝ) := by
      apply prod_congr rfl
      intro q hq
      norm_num [chi3,h q hq]
    _ = _ := by simp

/-- The unused parts of the short-prime debits retain one full minimal debit. -/
theorem retained_debit (s : Finset ℕ) (D : ℕ) (a g : ℕ → ℝ) (v : ℝ)
    (hs : s.Nonempty) (hv : 0 ≤ v) (ha : ∀ p ∈ s, 0 ≤ a p)
    (hg : ∀ p ∈ s, v ≤ g p) (hA : ∑ p ∈ s, a p ≤ 1) :
    v ≤ ∑ p ∈ s, g p * (1 - ∑ t ∈ (s.erase p).filter (fun t => p*t ≤ D), a t) := by
  let A := ∑ p ∈ s, a p
  have hb (p : ℕ) (hp : p ∈ s) :
      1-A+a p ≤ 1-∑ t ∈ (s.erase p).filter (fun t => p*t ≤ D), a t := by
    have he := sum_erase_add s a hp
    have hf : (∑ t ∈ (s.erase p).filter (fun t => p*t ≤ D), a t) ≤ ∑ t ∈ s.erase p, a t :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun t ht _ => ha t (mem_erase.mp ht).2
    dsimp [A]
    linarith only [he,hf]
  have hc : (1:ℝ) ≤ s.card := by exact_mod_cast (card_pos.mpr hs)
  have htotal : 1 ≤ (s.card:ℝ)*(1-A)+A := by
    have h := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hA)
    dsimp only [A]
    linarith only [h]
  have heq : (∑ p ∈ s, v*(1-A+a p)) = v*((s.card:ℝ)*(1-A)+A) := by
    rw [← mul_sum, sum_add_distrib]
    simp [A,mul_sub]
  calc
    v = v*1 := (mul_one v).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left htotal hv
    _ = _ := heq.symm
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hz : 0 ≤ 1-A+a p := add_nonneg (sub_nonneg.mpr hA) (ha p hp)
      exact mul_le_mul (hg p hp) (hb p hp) hz (hv.trans (hg p hp))

/-- A successful state contributes one. A failed or unaffordable continuation contributes zero. -/
def hitChance (next : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ) (hit : ℕ → Bool) : ℕ → ℕ → ℝ
  | 0, x => if hit x then 1 else 0
  | k+1, x => if hit x then 1 else ∑ y ∈ next x, a x y * hitChance next a hit k y

theorem hit_chance_bounds (next : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ) (hit : ℕ → Bool)
    (ha : ∀ x y, y ∈ next x → 0 ≤ a x y) (hs : ∀ x, ∑ y ∈ next x, a x y ≤ 1) :
    ∀ k x, 0 ≤ hitChance next a hit k x ∧ hitChance next a hit k x ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro x
    cases h : hit x <;> simp [hitChance,h]
  | succ k ih =>
    intro x
    cases h : hit x with
    | true => simp [hitChance,h]
    | false =>
      simp only [hitChance,h,Bool.false_eq_true,ite_false]
      constructor
      · exact sum_nonneg fun y hy => mul_nonneg (ha x y hy) (ih y).1
      · refine le_trans (sum_le_sum fun y hy => ?_) (hs x)
        exact mul_le_of_le_one_right (ha x y hy) (ih y).2

theorem hit_chance_zero (next : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ) (hit : ℕ → Bool)
    (closed : ℕ → Prop) (hn : ∀ x, closed x → hit x = false)
    (hc : ∀ x, closed x → ∀ y ∈ next x, closed y) :
    ∀ k x, closed x → hitChance next a hit k x = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp [hitChance,hn x hx]
  | succ k ih =>
    intro x hx
    simp only [hitChance,hn x hx,Bool.false_eq_true,ite_false]
    exact sum_eq_zero fun y hy => by rw [ih y (hc x hx y hy),mul_zero]

theorem disjoint_debits {t base extra w u i : ℝ} (hi : 0 ≤ i)
    (hw : w ≤ extra) (hu : u ≤ base) (hcase : u = 0 ∨ t = 0)
    (hold : t-base-extra+w ≤ i) : t-base-extra+w+u ≤ i := by
  rcases hcase with h | h <;> linarith

theorem self_debit_left {g b a h : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a)
    (hh : h ≤ 1) (hb : b+a ≤ 1) : g*b + g*a*h ≤ g := by
  have he := mul_le_of_le_one_right ha hh
  calc
    _ = g*(b+a*h) := by ring
    _ ≤ g := mul_le_of_le_one_right hg (by linarith)

theorem complete_prime_debits (s : Finset ℕ) (a g : ℕ → ℝ) (ha : ∑ p ∈ s, a p = 1) :
    (∑ p ∈ s, g p * ∑ q ∈ s.erase p, a q) + ∑ p ∈ s, g p*a p = ∑ p ∈ s, g p := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [← mul_add, sum_erase_add s a hp, ha, mul_one]

theorem all_inert_refund (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∑ p ∈ s, a p = 1) :
    (∑ p ∈ s, a p * ∑ q ∈ s.erase p, a q) + ∑ p ∈ s, a p^2 = 1 := by
  rw [← sum_add_distrib, ← ha]
  apply sum_congr rfl
  intro p hp
  calc
    _ = a p * ((∑ q ∈ s.erase p, a q) + a p) := by ring
    _ = a p := by rw [sum_erase_add s a hp,ha,mul_one]

theorem odd_color_short_support (P I S : Finset ℕ) (D j : ℕ) (hi : I ⊆ P)
    (hs : S ⊆ P) (hp : I.card = 2*j+1)
    (hsmall : ∀ T ⊆ P, (T ∩ I).card ≤ j →
      (∏ p ∈ T, p) ≤ D ∧ (∏ p ∈ T, p)^2 < ∏ p ∈ P, p)
    (hh : (∏ p ∈ S, p)^2 < ∏ p ∈ P, p) : (∏ p ∈ S, p) ≤ D := by
  by_cases ht : (S ∩ I).card ≤ j
  · exact (hsmall S hs ht).1
  have he : (P \ S) ∩ I = I \ (S ∩ I) := by
    ext p
    simp only [mem_inter,mem_sdiff]
    constructor
    · rintro ⟨⟨_,hn⟩,hi'⟩
      exact ⟨hi',fun h => hn h.1⟩
    · rintro ⟨hi',hn⟩
      exact ⟨⟨hi hi',fun h => hn ⟨h,hi'⟩⟩,hi'⟩
  have hc : ((P \ S) ∩ I).card ≤ j := by
    rw [he,card_sdiff_of_subset inter_subset_right,hp]
    omega
  have hy := (hsmall _ sdiff_subset hc).2
  have hprod := prod_sdiff (f := fun p : ℕ => p) hs
  let x := ∏ p ∈ S, p
  let y := ∏ p ∈ P \ S, p
  change x^2 < ∏ p ∈ P, p at hh
  change y^2 < ∏ p ∈ P, p at hy
  change y*x = ∏ p ∈ P, p at hprod
  exfalso
  rcases le_total x y with h | h
  · nlinarith only [hy,hprod,Nat.mul_le_mul_left y h]
  · nlinarith only [hh,hprod,Nat.mul_le_mul_right x h]

theorem five_short_support (P S : Finset ℕ) (D : ℕ) (hs : S ⊆ P) (hp : P.card=5)
    (hsmall : ∀ T ⊆ P, T.card ≤ 2 → (∏ p ∈ T, p) ≤ D ∧ (∏ p ∈ T, p)^2 < ∏ p ∈ P, p)
    (hh : (∏ p ∈ S, p)^2 < ∏ p ∈ P, p) : (∏ p ∈ S, p) ≤ D := by
  apply odd_color_short_support P P S D 2 (fun _ h => h) hs (by simpa using hp) ?_ hh
  intro T hT hc
  rw [inter_eq_left.mpr hT] at hc
  exact hsmall T hT hc

theorem certain_hit (next : ℕ → Finset ℕ) (a : ℕ → ℕ → ℝ) (hit : ℕ → Bool)
    (good : ℕ → Prop) (rank : ℕ → ℕ) (hzero : ∀ x, good x → rank x = 0 → hit x = true)
    (hmass : ∀ x, good x → hit x = false → ∑ y ∈ next x, a x y = 1)
    (hnext : ∀ x, good x → hit x = false → ∀ y ∈ next x, good y ∧ rank y < rank x) :
    ∀ k x, good x → rank x ≤ k → hitChance next a hit k x = 1 := by
  intro k
  induction k with
  | zero =>
    intro x hx hr
    simp [hitChance,hzero x hx (by omega)]
  | succ k ih =>
    intro x hx hr
    cases h : hit x with
    | true => simp [hitChance,h]
    | false =>
      simp only [hitChance,h,Bool.false_eq_true,ite_false]
      calc
        _ = ∑ y ∈ next x, a x y := by
          apply sum_congr rfl
          intro y hy
          obtain ⟨hy',hlt⟩ := hnext x hx h y hy
          rw [ih y hy' (by omega),mul_one]
        _ = 1 := hmass x hx h

theorem split_self_reserve {g a A b h v : ℝ} (ha : 0 ≤ a) (hA : A ≤ 1)
    (hb : b+a ≤ A) (hv : 0 ≤ v) (hg : v ≤ g) (hr : v ≤ g*(1-h)) :
    v*(1-A+a) ≤ g*(1-b-a*h) := by
  have h₁ := mul_nonneg (hv.trans hg) (sub_nonneg.mpr hb)
  have h₂ := mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr hA)
  have h₃ := mul_nonneg ha (sub_nonneg.mpr hr)
  nlinarith only [h₁,h₂,h₃]

theorem two_mark_upper (k : ℕ) : k ≤ 1 + k.choose 2 := by
  cases k with
  | zero => decide
  | succ k =>
    rw [Nat.choose_succ_succ k 1]
    simp
    omega

theorem selector_reserve {g h k c : ℝ} (hh : 0 ≤ h) (hg : h ≤ g)
    (hc : 0 ≤ c) (hb : 0 ≤ 1-k+c) : 0 ≤ g - ((k-c)*g + (1-k)*h) := by
  nlinarith only [mul_nonneg hb (sub_nonneg.mpr hg), mul_nonneg hc hh]

theorem unique_inert_two_split {a b r : ℝ} (hn : a+b+r=1) :
    4*r-((1-a)+(1-b)+r)-((1-a)+(1-b))+(a+b)+(b+(1-b)) = 0 := by
  linarith only [hn]

end
end Chen39AxisPrimeMass
