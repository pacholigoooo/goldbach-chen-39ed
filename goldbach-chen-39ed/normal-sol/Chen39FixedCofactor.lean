import ChenForcedFiveConvolution

/-! Exact two-prime-cofactor rows in the 23 mod 30 branch of 39ed. -/

namespace Chen39FixedCofactor

open ChenForcedFiveConvolution (Chen P2 five_mul_p2_iff)

private theorem factors_length_mul {r s : ℕ} (hr : r ≠ 0) (hs : s ≠ 0) :
    (r * s).primeFactorsList.length = r.primeFactorsList.length + s.primeFactorsList.length := by
  simpa only [List.length_append] using (Nat.perm_primeFactorsList_mul hr hs).length_eq

private theorem prime_of_length_one {m : ℕ} (h : m.primeFactorsList.length = 1) : m.Prime := by
  obtain ⟨p, hlist⟩ := List.length_eq_one_iff.mp h
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [hlist])
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h
  have heq : p = m := by simpa [hlist] using Nat.prod_primeFactorsList hm
  exact heq ▸ hp

theorem minFac_of_sorted_primes {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≤ s) :
    (r * s).minFac = r := by
  have hle : (r * s).minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r s)
  have hgt : 1 < r * s := hr.one_lt.trans_le (by
    simpa only [mul_one] using Nat.mul_le_mul_left r hs.one_lt.le)
  have hprime := Nat.minFac_prime hgt.ne'
  rcases hprime.dvd_mul.mp (r * s).minFac_dvd with hd | hd
  · exact (Nat.prime_dvd_prime_iff_eq hprime hr).mp hd
  · have heq := (Nat.prime_dvd_prime_iff_eq hprime hs).mp hd
    omega

/-- The ordered pair includes the square case and records the least prime factor first. -/
theorem two_factors_iff {m : ℕ} (hm : 1 < m) :
    (P2 m ∧ ¬ m.Prime) ↔
      ∃! z : ℕ × ℕ, z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1 * z.2 = m := by
  constructor
  · rintro ⟨hp2, hnot⟩
    let r := m.minFac
    let s := m / r
    have hr : r.Prime := Nat.minFac_prime hm.ne'
    have hrs : r ≤ s := Nat.minFac_le_div (by omega) hnot
    have hs1 : 1 < s := hr.one_lt.trans_le hrs
    have hmul : r * s = m := Nat.mul_div_cancel' m.minFac_dvd
    have hlen := factors_length_mul hr.ne_zero (show s ≠ 0 by omega)
    rw [hmul, Nat.primeFactorsList_prime hr] at hlen
    have hpos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil s).mpr hs1)
    have hs : s.Prime := prime_of_length_one (by
      change m.primeFactorsList.length ≤ 2 at hp2
      change m.primeFactorsList.length = 1 + s.primeFactorsList.length at hlen
      omega)
    refine ⟨(r, s), ⟨hr, hs, hrs, hmul⟩, ?_⟩
    intro z hz
    obtain ⟨h1, h2, h12, hzP⟩ := hz
    have heq := minFac_of_sorted_primes h1 h2 h12
    rw [hzP] at heq
    apply Prod.ext
    · exact heq.symm
    · change z.2 = s
      apply Nat.eq_of_mul_eq_mul_left hr.pos
      change r = z.1 at heq
      calc
        r * z.2 = z.1 * z.2 := congrArg (· * z.2) heq
        _ = m := hzP
        _ = r * s := hmul.symm
  · rintro ⟨⟨r, s⟩, ⟨hr, hs, _, rfl⟩, _⟩
    have hlen := factors_length_mul hr.ne_zero hs.ne_zero
    rw [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hs] at hlen
    change (r * s).primeFactorsList.length = 2 at hlen
    refine ⟨hlen.le, ?_⟩
    intro hp
    simp [Nat.primeFactorsList_prime hp] at hlen

def Witness23 (n q : ℕ) : Prop :=
  q ≤ n ∧ q % 30 = 23 ∧ Chen (n - q) ∧ Chen q ∧ Chen (q + 6)

def Mark23 (n q : ℕ) : Prop :=
  q ≤ n ∧ q % 30 = 23 ∧ q.Prime ∧ (q + 6).Prime ∧ ((q + 2) / 5).Prime ∧
    (n - q).Prime ∧ ((n - q + 2) / 5).Prime

private theorem prime_quotient_five_iff {m : ℕ} (hm : 5 < m) (hdiv : m % 5 = 0) :
    (m / 5).Prime ↔ P2 m := by
  rw [← five_mul_p2_iff (show 1 < m / 5 by omega),
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)]

/-- The factor five occupies one of the two slots of the marked shifts on this row. -/
theorem witness23_iff {n q : ℕ} (hn : n % 30 = 16) :
    Witness23 n q ↔ Mark23 n q ∧ P2 (q + 8) := by
  unfold Witness23 Mark23
  constructor
  · rintro ⟨hle, hmod, ⟨hp, hp2⟩, ⟨hq, hq2⟩, ⟨hq6, hq8⟩⟩
    have hL := prime_quotient_five_iff (m := n - q + 2) (by omega) (by omega)
    have hR := prime_quotient_five_iff (m := q + 2) (by omega) (by omega)
    exact ⟨⟨hle, hmod, hq, hq6, hR.mpr hq2, hp, hL.mpr hp2⟩, hq8⟩
  · rintro ⟨⟨hle, hmod, hq, hq6, hq2, hp, hp2⟩, hq8⟩
    have hL := prime_quotient_five_iff (m := n - q + 2) (by omega) (by omega)
    have hR := prime_quotient_five_iff (m := q + 2) (by omega) (by omega)
    exact ⟨hle, hmod, ⟨hp, hL.mp hp2⟩, ⟨hq, hR.mp hq2⟩, ⟨hq6, hq8⟩⟩

def FactorRow23 (n a b : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ a ≤ b ∧ 8 ≤ a * b ∧ a * b ≤ n + 8 ∧ (a * b) % 30 = 1 ∧
    (a * b - 8).Prime ∧ (a * b - 2).Prime ∧ ((a * b - 6) / 5).Prime ∧
    (n + 8 - a * b).Prime ∧ ((n + 10 - a * b) / 5).Prime

theorem factorRow23_iff {n a b : ℕ} :
    FactorRow23 n a b ↔
      a.Prime ∧ b.Prime ∧ a ≤ b ∧ 8 ≤ a * b ∧ Mark23 n (a * b - 8) := by
  unfold FactorRow23 Mark23
  constructor
  · rintro ⟨ha, hb, hab, hmin, hmax, hmod, hq, hq6, hq2, hp, hp2⟩
    refine ⟨ha, hb, hab, hmin, by omega, by omega, hq, ?_, ?_, ?_, ?_⟩
    · rwa [show a * b - 8 + 6 = a * b - 2 by omega]
    · rwa [show a * b - 8 + 2 = a * b - 6 by omega]
    · rwa [show n - (a * b - 8) = n + 8 - a * b by omega]
    · rwa [show n - (a * b - 8) + 2 = n + 10 - a * b by omega]
  · rintro ⟨ha, hb, hab, hmin, hmax, hmod, hq, hq6, hq2, hp, hp2⟩
    refine ⟨ha, hb, hab, hmin, by omega, by omega, hq, ?_, ?_, ?_, ?_⟩
    · rwa [show a * b - 2 = a * b - 8 + 6 by omega]
    · rwa [show a * b - 6 = a * b - 8 + 2 by omega]
    · rwa [show n + 8 - a * b = n - (a * b - 8) by omega]
    · rwa [show n + 10 - a * b = n - (a * b - 8) + 2 by omega]

theorem composite_witness23_iff {n q : ℕ} (hn : n % 30 = 16) :
    (Witness23 n q ∧ ¬ (q + 8).Prime) ↔
      ∃! z : ℕ × ℕ, z.1 * z.2 = q + 8 ∧ FactorRow23 n z.1 z.2 := by
  rw [witness23_iff hn]
  constructor
  · rintro ⟨⟨hmark, hp2⟩, hnot⟩
    obtain ⟨⟨a, b⟩, ⟨ha, hb, hab, hmul⟩, huniq⟩ :=
      (two_factors_iff (show 1 < q + 8 by omega)).mp ⟨hp2, hnot⟩
    refine ⟨(a, b), ⟨hmul, factorRow23_iff.mpr ⟨ha, hb, hab, by omega, ?_⟩⟩, ?_⟩
    · simpa only [hmul, Nat.add_sub_cancel] using hmark
    · rintro ⟨u, v⟩ ⟨hprod, hrow⟩
      obtain ⟨hu, hv, huv, _, _⟩ := factorRow23_iff.mp hrow
      exact huniq (u, v) ⟨hu, hv, huv, hprod⟩
  · rintro ⟨⟨a, b⟩, ⟨hmul, hrow⟩, _⟩
    obtain ⟨ha, hb, hab, _, hmark⟩ := factorRow23_iff.mp hrow
    have hs : (P2 (q + 8) ∧ ¬ (q + 8).Prime) := by
      rw [← hmul]
      have hh : P2 (a * b) := by
        have hlen := factors_length_mul ha.ne_zero hb.ne_zero
        simp only [Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb,
          List.length_cons, List.length_nil] at hlen
        exact hlen.le
      refine ⟨hh, ?_⟩
      intro hp
      have heq : a = a * b := (Nat.prime_dvd_prime_iff_eq ha hp).mp (dvd_mul_right a b)
      have hgt : a < a * b := by
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hb.one_lt ha.pos
      exact hgt.ne heq
    exact ⟨⟨by simpa only [hmul, Nat.add_sub_cancel] using hmark, hs.1⟩, hs.2⟩

theorem factorRow23_coprime {n a b : ℕ} (h : FactorRow23 n a b) :
    a.Coprime 30 ∧ b.Coprime 30 := by
  obtain ⟨_, _, _, _, _, hmod, _⟩ := h
  have hc : (a * b).Coprime 30 := by
    rw [Nat.Coprime, Nat.gcd_comm (a * b) 30, Nat.gcd_rec, hmod]
    decide
  exact Nat.coprime_mul_iff_left.mp hc

theorem factorRow23_large {n a b : ℕ} (h : FactorRow23 n a b) : 7 ≤ a ∧ 7 ≤ b := by
  have hprime_large {p : ℕ} (hp : p.Prime) (hc : p.Coprime 30) : 7 ≤ p := by
    by_contra! hsmall
    interval_cases p <;> norm_num at *
  exact ⟨hprime_large h.1 (factorRow23_coprime h).1, hprime_large h.2.1 (factorRow23_coprime h).2⟩

/-- Exact range for the second prime, including the square diagonal when it is in range. -/
theorem cofactor_interval_iff {a b L U : ℕ} (ha : 0 < a) :
    (L + 8 ≤ a * b ∧ a * b ≤ U + 8 ∧ a ≤ b) ↔
      max a ((L + 7) / a + 1) ≤ b ∧ b ≤ (U + 8) / a := by
  have hlo : (L + 7) / a < b ↔ L + 7 < a * b := by
    rw [Nat.div_lt_iff_lt_mul ha, mul_comm b a]
  rw [max_le_iff, Nat.le_div_iff_mul_le ha, mul_comm b a]
  omega

theorem first_factor_le_sqrt {a b U : ℕ} (hab : a ≤ b) (hmax : a * b ≤ U + 8) :
    a ≤ Nat.sqrt (U + 8) :=
  Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hab).trans hmax)

theorem short_factor_forces_long {a b L D : ℕ} (ha : a ≤ D) (hlo : L + 8 ≤ a * b)
    (hD : D * D < L + 8) : D < b := by
  by_contra! hb
  exact hD.not_ge (hlo.trans (Nat.mul_le_mul ha hb))

theorem large_factor_truncates_cofactor {a b U D : ℕ} (ha : D < a)
    (hmax : a * b ≤ U + 8) : b ≤ (U + 8) / (D + 1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < D + 1)).mpr
  rw [mul_comm b (D + 1)]
  exact (Nat.mul_le_mul_right b (show D + 1 ≤ a by omega)).trans hmax

/-- At the factor prime, the only left-side exceptions are equality to that prime. -/
theorem factorRow23_left_obstructions {n a b : ℕ} (hn : n % 30 = 16)
    (h : FactorRow23 n a b) :
    (a ∣ n + 8 ↔ n + 8 - a * b = a) ∧
      (a ∣ n + 10 ↔ (n + 10 - a * b) / 5 = a) := by
  have ha7 := (factorRow23_large h).1
  obtain ⟨ha, _, _, _, hmax, hmod, _, _, _, hp, hp2⟩ := h
  have hab : a ∣ a * b := dvd_mul_right a b
  have hdiv5 : (n + 10 - a * b) % 5 = 0 := by omega
  have hmul5 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv5)
  have ha5 : ¬ a ∣ 5 := by
    intro hd
    have hh := Nat.le_of_dvd (by decide : 0 < 5) hd
    omega
  constructor
  · constructor
    · intro hd
      exact ((Nat.prime_dvd_prime_iff_eq ha hp).mp (Nat.dvd_sub hd hab)).symm
    · intro heq
      have hd := Nat.dvd_add hab (show a ∣ n + 8 - a * b by rw [heq])
      rwa [Nat.add_sub_of_le hmax] at hd
  · constructor
    · intro hd
      have hd' : a ∣ 5 * ((n + 10 - a * b) / 5) := by
        rw [hmul5]
        exact Nat.dvd_sub hd hab
      exact ((Nat.prime_dvd_prime_iff_eq ha hp2).mp ((ha.dvd_mul.mp hd').resolve_left ha5)).symm
    · intro heq
      have hd : a ∣ 5 * ((n + 10 - a * b) / 5) := by
        rw [heq]
        exact dvd_mul_left a 5
      rw [hmul5] at hd
      have hadd := Nat.dvd_add hab hd
      rwa [Nat.add_sub_of_le (show a * b ≤ n + 10 by omega)] at hadd

theorem factorRow23_large_left_avoids {n a b : ℕ} (hn : n % 30 = 16)
    (h : FactorRow23 n a b) (hLeft : 5 * a < n + 10 - a * b) :
    ¬ a ∣ n + 8 ∧ ¬ a ∣ n + 10 := by
  have ha7 := (factorRow23_large h).1
  have ⟨h8, h10⟩ := factorRow23_left_obstructions hn h
  rw [h8, h10]
  have hmax : a * b ≤ n + 8 := h.2.2.2.2.1
  have hmod : (a * b) % 30 = 1 := h.2.2.2.2.2.1
  have hdiv : (n + 10 - a * b) % 5 = 0 := by omega
  omega

open Finset in
theorem fixed_family_progression_period (A : Finset ℕ)
    (hA : ∀ a ∈ A, a.Prime ∧ a.Coprime 30) :
    let P := 30 * ∏ a ∈ A, a
    ∃ c < P, ∀ j : ℕ, let n := c + P * j
      n % 30 = 16 ∧ ∀ a ∈ A, ∀ b : ℕ, FactorRow23 n a b → n + 8 - a * b = a := by
  let K : ℕ := ∏ a ∈ A, a
  have hK : 0 < K := Finset.prod_pos fun a ha => (hA a ha).1.pos
  have hK30 : K.Coprime 30 := Nat.coprime_prod_left_iff.mpr fun a ha => (hA a ha).2
  let w := Nat.chineseRemainder hK30.symm 24 0
  have hw30 : (w : ℕ) % 30 = 24 := w.property.1
  have hwK : K ∣ (w : ℕ) := Nat.modEq_zero_iff_dvd.mp w.property.2
  have hlt : (w : ℕ) < 30 * K :=
    Nat.chineseRemainder_lt_mul hK30.symm 24 0 (by decide) hK.ne'
  refine ⟨(w : ℕ) - 8, by omega, ?_⟩
  intro j
  have hsum : (w : ℕ) - 8 + 30 * K * j = (w : ℕ) - 8 + 30 * (K * j) := by
    rw [mul_assoc]
  have hn : ((w : ℕ) - 8 + 30 * K * j) % 30 = 16 := by rw [hsum]; omega
  refine ⟨hn, fun a ha b h => (factorRow23_left_obstructions hn h).1.mp ?_⟩
  have hstep : K ∣ 30 * K * j := (dvd_mul_left K 30).trans (dvd_mul_right (30 * K) j)
  have hdiv : K ∣ (w : ℕ) - 8 + 30 * K * j + 8 := by
    rw [show (w : ℕ) - 8 + 30 * K * j + 8 = (w : ℕ) + 30 * K * j by omega]
    exact Nat.dvd_add hwK hstep
  exact (dvd_prod_of_mem id ha).trans hdiv

open Finset in
/-- A finite family of fixed factors is blocked on a whole target progression,
apart from the explicit witness with left summand equal to the factor. -/
theorem fixed_family_progression_left_eq (A : Finset ℕ)
    (hA : ∀ a ∈ A, a.Prime ∧ a.Coprime 30) :
    ∃ c P : ℕ, 0 < P ∧ P % 30 = 0 ∧
      ∀ j a b : ℕ, a ∈ A →
        let n := c + P * j
        n % 30 = 16 ∧ (FactorRow23 n a b → n + 8 - a * b = a) := by
  obtain ⟨c, hlt, hprog⟩ := fixed_family_progression_period A hA
  refine ⟨c, 30 * ∏ a ∈ A, a, lt_of_le_of_lt (Nat.zero_le _) hlt, by simp, ?_⟩
  intro j a b ha
  exact ⟨(hprog j).1, (hprog j).2 a ha b⟩

/-- The six forms give the larger factor, the two right primes, the right quotient,
the left prime and the left quotient. Here `n = 30 * T + 16` and
`a * b₀ = 30 * k₀ + 1`. -/
def cofactorForms23 {R : Type*} [Ring R] (a b₀ k₀ T : R) : Fin 6 → R × R :=
  ![(30, b₀), (30 * a, 30 * k₀ - 7), (30 * a, 30 * k₀ - 1), (6 * a, 6 * k₀ - 1),
    (-30 * a, 30 * (T - k₀) + 23), (-6 * a, 6 * (T - k₀) + 5)]

def cofactorEval23 {R : Type*} [Ring R] (a b₀ k₀ T j : R) (i : Fin 6) : R :=
  (cofactorForms23 a b₀ k₀ T i).1 * j + (cofactorForms23 a b₀ k₀ T i).2

/-- The larger factor lies in a single residue class determined by the smaller factor. -/
theorem exists_inverse_progression {a : ℕ} (ha : a.Coprime 30) :
    ∃ b₀ k₀ : ℕ, b₀ < 30 ∧ a * b₀ = 30 * k₀ + 1 ∧
      ∀ b : ℕ, (a * b) % 30 = 1 ↔ ∃ j : ℕ, b = b₀ + 30 * j := by
  let u := ZMod.unitOfCoprime a ha
  let b₀ : ℕ := ((u⁻¹ : (ZMod 30)ˣ) : ZMod 30).val
  have hlt : b₀ < 30 := ZMod.val_lt _
  have hbCast : (b₀ : ZMod 30) = ((u⁻¹ : (ZMod 30)ˣ) : ZMod 30) := ZMod.natCast_zmod_val _
  have huCast : (u : ZMod 30) = a := ZMod.coe_unitOfCoprime a ha
  have hprod : (a : ZMod 30) * b₀ = 1 := by rw [hbCast, ← huCast, Units.mul_inv]
  have hmod : (a * b₀) % 30 = 1 :=
    (ZMod.natCast_eq_natCast_iff' (a * b₀) 1 30).mp (by simpa only [Nat.cast_mul, Nat.cast_one] using hprod)
  let k₀ := a * b₀ / 30
  have hbase : a * b₀ = 30 * k₀ + 1 := by dsimp [k₀]; omega
  refine ⟨b₀, k₀, hlt, hbase, fun b => ?_⟩
  constructor
  · intro hb
    have hpb : (a : ZMod 30) * b = 1 := by
      simpa only [Nat.cast_mul, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff' (a * b) 1 30).mpr hb
    have hsame := hpb.trans hprod.symm
    rw [← huCast] at hsame
    have hbc := (u.mul_right_inj).mp hsame
    have hbrem := (ZMod.natCast_eq_natCast_iff' b b₀ 30).mp hbc
    rw [Nat.mod_eq_of_lt hlt] at hbrem
    exact ⟨b / 30, by omega⟩
  · rintro ⟨j, rfl⟩
    have hbrem : (b₀ + 30 * j) % 30 = b₀ % 30 := by omega
    rw [Nat.mul_mod, hbrem, ← Nat.mul_mod, hmod]

def cofactorNatValues23 (n a b : ℕ) : Fin 6 → ℕ :=
  ![b, a * b - 8, a * b - 2, (a * b - 6) / 5, n + 8 - a * b, (n + 10 - a * b) / 5]

/-- Within the actual interval, the affine forms equal each of the six natural-number inputs. -/
theorem cofactor_eval_eq_values {a b₀ k₀ T j : ℕ} (hbase : a * b₀ = 30 * k₀ + 1)
    (hlo : 1 ≤ k₀ + a * j) (hhi : k₀ + a * j ≤ T) (i : Fin 6) :
    cofactorEval23 (a : ℤ) b₀ k₀ T j i =
      (cofactorNatValues23 (30 * T + 16) a (b₀ + 30 * j) i : ℤ) := by
  let k := k₀ + a * j
  have hmul : a * (b₀ + 30 * j) = 30 * k + 1 := by
    rw [Nat.mul_add, hbase]
    dsimp [k]
    ring
  have hk : (k : ℤ) = (k₀ : ℤ) + a * j := by simp [k]
  have hkge : 1 ≤ k := hlo
  have hkT : k ≤ T := hhi
  fin_cases i
  · change (30 : ℤ) * j + b₀ = ((b₀ + 30 * j : ℕ) : ℤ)
    push_cast
    ring
  · change (30 * (a : ℤ)) * j + (30 * (k₀ : ℤ) - 7) =
      ((a * (b₀ + 30 * j) - 8 : ℕ) : ℤ)
    rw [hmul, Nat.cast_sub (show 8 ≤ 30 * k + 1 by omega)]
    push_cast [hk]
    ring
  · change (30 * (a : ℤ)) * j + (30 * (k₀ : ℤ) - 1) =
      ((a * (b₀ + 30 * j) - 2 : ℕ) : ℤ)
    rw [hmul, Nat.cast_sub (show 2 ≤ 30 * k + 1 by omega)]
    push_cast [hk]
    ring
  · change (6 * (a : ℤ)) * j + (6 * (k₀ : ℤ) - 1) =
      (((a * (b₀ + 30 * j) - 6) / 5 : ℕ) : ℤ)
    rw [hmul, show (30 * k + 1 - 6) / 5 = 6 * k - 1 by omega,
      Nat.cast_sub (show 1 ≤ 6 * k by omega)]
    push_cast [hk]
    ring
  · change (-30 * (a : ℤ)) * j + (30 * ((T : ℤ) - k₀) + 23) =
      ((30 * T + 16 + 8 - a * (b₀ + 30 * j) : ℕ) : ℤ)
    rw [hmul, show 30 * T + 16 + 8 - (30 * k + 1) = 30 * (T - k) + 23 by omega]
    push_cast [Nat.cast_sub hkT, hk]
    ring
  · change (-6 * (a : ℤ)) * j + (6 * ((T : ℤ) - k₀) + 5) =
      (((30 * T + 16 + 10 - a * (b₀ + 30 * j)) / 5 : ℕ) : ℤ)
    rw [hmul, show (30 * T + 16 + 10 - (30 * k + 1)) / 5 = 6 * (T - k) + 5 by omega]
    push_cast [Nat.cast_sub hkT, hk]
    ring

private theorem base_cast (l : ℕ) {a b₀ k₀ : ℕ} (hbase : a * b₀ = 30 * k₀ + 1) :
    (a : ZMod l) * b₀ = 30 * (k₀ : ZMod l) + 1 := by
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
    congrArg (fun t : ℕ => (t : ZMod l)) hbase

private theorem base_at_factor {a b₀ k₀ : ℕ} (hbase : a * b₀ = 30 * k₀ + 1) :
    (30 : ZMod a) * k₀ = -1 := by
  have h := base_cast a hbase
  rw [ZMod.natCast_self, zero_mul] at h
  linear_combination -h

private theorem left_values_at_factor {a b₀ k₀ : ℕ} (hbase : a * b₀ = 30 * k₀ + 1)
    (T : ℕ) (j : ZMod a) :
    cofactorEval23 (a : ZMod a) b₀ k₀ T j 4 = ((30 * T + 24 : ℕ) : ZMod a) ∧
      5 * cofactorEval23 (a : ZMod a) b₀ k₀ T j 5 = ((30 * T + 26 : ℕ) : ZMod a) := by
  have h := base_at_factor hbase
  constructor
  · change (-30 * (a : ZMod a)) * j + (30 * ((T : ZMod a) - k₀) + 23) =
      ((30 * T + 24 : ℕ) : ZMod a)
    simp only [ZMod.natCast_self, mul_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    linear_combination -h
  · change 5 * ((-6 * (a : ZMod a)) * j + (6 * ((T : ZMod a) - k₀) + 5)) =
      ((30 * T + 26 : ℕ) : ZMod a)
    simp only [ZMod.natCast_self, mul_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    linear_combination -h

private theorem exists_cutting_no_roots {l : ℕ} (hl : l.Prime) (F : Fin 6 → ZMod l × ZMod l)
    (hzero : ∀ i, (F i).1 = 0 → (F i).2 ≠ 0)
    (hcard : ((Finset.univ : Finset (Fin 6)).filter (fun i => (F i).1 ≠ 0)).card < l) :
    ∃ j : ZMod l, ∀ i, (F i).1 * j + (F i).2 ≠ 0 := by
  classical
  let : Fact l.Prime := ⟨hl⟩
  let : NeZero l := ⟨hl.ne_zero⟩
  let S := (Finset.univ : Finset (Fin 6)).filter (fun i => (F i).1 ≠ 0)
  let roots := S.image fun i => -(F i).2 / (F i).1
  have hlt : roots.card < (Finset.univ : Finset (ZMod l)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact (Finset.card_image_le (s := S)).trans_lt hcard
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨j, fun i hh => ?_⟩
  by_cases hs : (F i).1 = 0
  · exact hzero i hs (by simpa only [hs, zero_mul, zero_add] using hh)
  · have hr : -(F i).2 / (F i).1 = j := (div_eq_iff hs).mpr (by linear_combination -hh)
    exact hj (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, hr⟩)

private theorem cofactor_local_two :
    ∀ a b₀ k₀ T : ZMod 2, a * b₀ = 30 * k₀ + 1 →
      ∃ j : ZMod 2, ∀ i, cofactorEval23 a b₀ k₀ T j i ≠ 0 := by decide

private theorem cofactor_local_three :
    ∀ a b₀ k₀ T : ZMod 3, a * b₀ = 30 * k₀ + 1 →
      ∃ j : ZMod 3, ∀ i, cofactorEval23 a b₀ k₀ T j i ≠ 0 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem cofactor_local_five :
    ∀ a b₀ k₀ T : ZMod 5, a * b₀ = 30 * k₀ + 1 →
      ∃ j : ZMod 5, ∀ i, cofactorEval23 a b₀ k₀ T j i ≠ 0 := by decide

private theorem cast_fixed_lt {l m : ℕ} (h0 : 0 < m) (hl : m < l) :
    (m : ZMod l) ≠ 0 := by
  intro h
  exact hl.not_ge (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m l).mp h))

private theorem cofactor_local_large {l a b₀ k₀ T : ℕ}
    (hl : l.Prime) (hl₇ : 7 ≤ l) (ha : a.Prime) (hbase : a * b₀ = 30 * k₀ + 1)
    (h8 : ¬ a ∣ 30 * T + 24) (h10 : ¬ a ∣ 30 * T + 26) :
    ∃ j : ZMod l, ∀ i, cofactorEval23 (a : ZMod l) b₀ k₀ T j i ≠ 0 := by
  classical
  let : Fact l.Prime := ⟨hl⟩
  have htwo : (2 : ZMod l) ≠ 0 := cast_fixed_lt (m := 2) (by omega) (by omega)
  have hthree : (3 : ZMod l) ≠ 0 := cast_fixed_lt (m := 3) (by omega) (by omega)
  have hfive : (5 : ZMod l) ≠ 0 := cast_fixed_lt (m := 5) (by omega) (by omega)
  have hsix : (6 : ZMod l) ≠ 0 := by
    rw [show (6 : ZMod l) = 2 * 3 by ring]
    exact mul_ne_zero htwo hthree
  have hthirty : (30 : ZMod l) ≠ 0 := by
    rw [show (30 : ZMod l) = 5 * 6 by ring]
    exact mul_ne_zero hfive hsix
  let F := cofactorForms23 (a : ZMod l) b₀ k₀ T
  suffices hzero : ∀ i, (F i).1 = 0 → (F i).2 ≠ 0 by
    refine exists_cutting_no_roots hl F hzero ?_
    have hcard := Finset.card_filter_le (s := (Finset.univ : Finset (Fin 6)))
      (p := fun i => (F i).1 ≠ 0)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  by_cases heq : l = a
  · subst l
    have hk := base_at_factor hbase
    have hR₈ : (8 : ZMod a) ≠ 0 := by
      rw [show (8 : ZMod a) = 2 ^ 3 by ring]
      exact pow_ne_zero 3 htwo
    have hC₁ : 30 * (k₀ : ZMod a) - 7 = -8 := by linear_combination hk
    have hC₂ : 30 * (k₀ : ZMod a) - 1 = -2 := by linear_combination hk
    have hC₃ : 5 * (6 * (k₀ : ZMod a) - 1) = -6 := by linear_combination hk
    have hval := left_values_at_factor hbase T 0
    have hC₄ : (F 4).2 = ((30 * T + 24 : ℕ) : ZMod a) := by
      simpa only [cofactorEval23, mul_zero, zero_add, F] using hval.1
    have hC₅ : 5 * (F 5).2 = ((30 * T + 26 : ℕ) : ZMod a) := by
      simpa only [cofactorEval23, mul_zero, zero_add, F] using hval.2
    intro i hi
    fin_cases i
    · exact (hthirty hi).elim
    · change 30 * (k₀ : ZMod a) - 7 ≠ 0
      rw [hC₁]
      exact neg_ne_zero.mpr hR₈
    · change 30 * (k₀ : ZMod a) - 1 ≠ 0
      rw [hC₂]
      exact neg_ne_zero.mpr htwo
    · change 6 * (k₀ : ZMod a) - 1 ≠ 0
      intro hz
      rw [hz, mul_zero] at hC₃
      exact (neg_ne_zero.mpr hsix) hC₃.symm
    · change (F 4).2 ≠ 0
      rw [hC₄]
      exact fun hz => h8 ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    · intro hz
      change (F 5).2 = 0 at hz
      rw [hz, mul_zero] at hC₅
      exact h10 ((ZMod.natCast_eq_zero_iff _ _).mp hC₅.symm)
  · have hA : (a : ZMod l) ≠ 0 := by
      intro h
      exact heq ((Nat.prime_dvd_prime_iff_eq hl ha).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
    have hslopes : ∀ i, (F i).1 ≠ 0 := by
      intro i
      fin_cases i
      · exact hthirty
      · exact mul_ne_zero hthirty hA
      · exact mul_ne_zero hthirty hA
      · exact mul_ne_zero hsix hA
      · exact mul_ne_zero (neg_ne_zero.mpr hthirty) hA
      · exact mul_ne_zero (neg_ne_zero.mpr hsix) hA
    exact fun i hi => (hslopes i hi).elim

/-- The six affine prime forms for a fixed possible factor are locally admissible
exactly when that factor avoids the two left-side shifts of the target. -/
theorem cofactor_local_iff {a b₀ k₀ T : ℕ} (ha : a.Prime) (hbase : a * b₀ = 30 * k₀ + 1) :
    (∀ l : ℕ, l.Prime → ∃ j : ZMod l, ∀ i, cofactorEval23 (a : ZMod l) b₀ k₀ T j i ≠ 0) ↔
      ¬ a ∣ 30 * T + 24 ∧ ¬ a ∣ 30 * T + 26 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := h a ha
    have hval := left_values_at_factor hbase T j
    constructor
    · intro hd
      exact hj 4 (hval.1.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
    · intro hd
      let : Fact a.Prime := ⟨ha⟩
      have hz := (mul_eq_zero.mp (hval.2.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd)))
      rcases hz with hz | hz
      · have hd5 := (ZMod.natCast_eq_zero_iff 5 a).mp hz
        have hmod : (a * b₀) % 5 = 1 := by omega
        have hprime5 : (5 : ℕ).Prime := by decide
        have heq := (Nat.prime_dvd_prime_iff_eq ha hprime5).mp hd5
        have hm : 5 ∣ a * b₀ := by rw [← heq]; exact dvd_mul_right a b₀
        have hh := Nat.mod_eq_zero_of_dvd hm
        omega
      · exact hj 5 hz
  · rintro ⟨h8, h10⟩ l hl
    by_cases hl₇ : 7 ≤ l
    · exact cofactor_local_large hl hl₇ ha hbase h8 h10
    · have hcases : l = 2 ∨ l = 3 ∨ l = 5 := by
        interval_cases l <;> norm_num at *
      rcases hcases with rfl | rfl | rfl
      · exact cofactor_local_two _ _ _ _ (base_cast _ hbase)
      · exact cofactor_local_three _ _ _ _ (base_cast _ hbase)
      · exact cofactor_local_five _ _ _ _ (base_cast _ hbase)

theorem cofactor_seven_local_on_clean_targets {T : ℕ} (hT : T % 7 = 5) :
    ∀ l : ℕ, l.Prime → ∃ j : ZMod l, ∀ i,
      cofactorEval23 (7 : ZMod l) (13 : ℕ) (3 : ℕ) T j i ≠ 0 := by
  apply (cofactor_local_iff (a := 7) (b₀ := 13) (k₀ := 3) (by decide) (by decide)).mpr
  constructor
  · intro hd
    have h := Nat.mod_eq_zero_of_dvd hd
    omega
  · intro hd
    have h := Nat.mod_eq_zero_of_dvd hd
    omega

def LeftQuotientMark23 (c : ℕ) : Prop :=
  c % 6 = 5 ∧ c.Prime ∧ (5 * c - 2).Prime

def RightQuotientMark23 (a b d : ℕ) : Prop :=
  d % 6 = 5 ∧ d.Prime ∧ (5 * d - 2).Prime ∧ (5 * d + 4).Prime ∧
    a.Prime ∧ b.Prime ∧ a ≤ b ∧ a * b = 5 * d + 6

/-- In quotient coordinates the target is `c+d=6*T+4`. The whole right
prime condition is independent of the target in this convolution. -/
theorem factorRow23_iff_quotient_marks {T a b : ℕ} :
    FactorRow23 (30 * T + 16) a b ↔
      ∃! d : ℕ, d ≤ 6 * T + 4 ∧ LeftQuotientMark23 (6 * T + 4 - d) ∧
        RightQuotientMark23 a b d := by
  constructor
  · rintro ⟨ha, hb, hab, hlo, hhi, hmod, hq, hq6, hq2, hp, hp2⟩
    let d := (a * b - 6) / 5
    let c := 6 * T + 4 - d
    have hmul : a * b = 5 * d + 6 := by
      have hdiv : 5 ∣ (a * b - 6) := Nat.dvd_of_mod_eq_zero (by omega)
      have hs := Nat.mul_div_cancel' hdiv
      change 5 * d = a * b - 6 at hs
      omega
    have hd₆ : d % 6 = 5 := by omega
    have hcd : c + d = 6 * T + 4 := by dsimp [c]; omega
    have hc₆ : c % 6 = 5 := by omega
    have hp_eq : 30 * T + 16 + 8 - a * b = 5 * c - 2 := by omega
    have hp2_eq : (30 * T + 16 + 10 - a * b) / 5 = c := by omega
    have hq_eq : a * b - 8 = 5 * d - 2 := by omega
    have hq6_eq : a * b - 2 = 5 * d + 4 := by omega
    have hLeft : LeftQuotientMark23 c := ⟨hc₆, by rwa [← hp2_eq], by rwa [← hp_eq]⟩
    have hRight : RightQuotientMark23 a b d :=
      ⟨hd₆, hq2, by rwa [← hq_eq], by rwa [← hq6_eq], ha, hb, hab, hmul⟩
    refine ⟨d, ⟨by omega, hLeft, hRight⟩, ?_⟩
    intro e he
    obtain ⟨_, _, _, _, _, _, _, hme⟩ := he.2.2
    omega
  · rintro ⟨d, ⟨hd, hleft, hright⟩, _⟩
    let c := 6 * T + 4 - d
    change LeftQuotientMark23 c at hleft
    obtain ⟨hc₆, hc, hp⟩ := hleft
    obtain ⟨hd₆, hdPrime, hq, hq6, ha, hb, hab, hmul⟩ := hright
    have hcd : c + d = 6 * T + 4 := by dsimp [c]; omega
    refine ⟨ha, hb, hab, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [show a * b - 8 = 5 * d - 2 by omega]
    · rwa [show a * b - 2 = 5 * d + 4 by omega]
    · rwa [show (a * b - 6) / 5 = d by omega]
    · rwa [show 30 * T + 16 + 8 - a * b = 5 * c - 2 by omega]
    · rwa [show (30 * T + 16 + 10 - a * b) / 5 = c by omega]

open Finset

private def boundedFactors (D : ℕ) : Finset ℕ := (Nat.primesLE D).filter (7 ≤ ·)

private theorem boundedFactors_prime_coprime {D a : ℕ} (h : a ∈ boundedFactors D) :
    a.Prime ∧ a.Coprime 30 := by
  obtain ⟨hmem, h₇⟩ := mem_filter.mp h
  have ha := Nat.prime_of_mem_primesLE hmem
  refine ⟨ha, ha.coprime_iff_not_dvd.mpr ?_⟩
  intro hd
  rcases ha.dvd_mul.mp (show a ∣ 5 * 6 from hd) with hd₅ | hd₆
  · have h₅ := Nat.le_of_dvd (by decide : 0 < 5) hd₅
    omega
  · have h₆ := Nat.le_of_dvd (by decide : 0 < 6) hd₆
    omega

def smallFactorPeriod (D : ℕ) : ℕ := 30 * ∏ a ∈ boundedFactors D, a

theorem smallFactorPeriod_le (D : ℕ) : smallFactorPeriod D ≤ 30 * 4 ^ D := by
  let K : ℕ := ∏ a ∈ boundedFactors D, a
  have hK : 0 < K := prod_pos fun a ha => (boundedFactors_prime_coprime ha).1.pos
  have hlogEq : Real.log (K : ℝ) = ∑ a ∈ boundedFactors D, Real.log a := by
    dsimp [K]
    rw [Nat.cast_prod]
    exact Real.log_prod fun a ha => Nat.cast_ne_zero.mpr (boundedFactors_prime_coprime ha).1.ne_zero
  have hlog : Real.log (K : ℝ) ≤ Real.log 4 * (D : ℝ) := calc
    Real.log (K : ℝ) = ∑ a ∈ boundedFactors D, Real.log a := hlogEq
    _ ≤ ∑ a ∈ Nat.primesLE D, Real.log a := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun a ha _ =>
        Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primesLE ha).one_lt.le)
    _ = Chebyshev.theta (D : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log D).symm
    _ ≤ Real.log 4 * (D : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
  have hreal : (K : ℝ) ≤ (4 : ℝ) ^ D := by
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr hK) (by positivity)).mp
    rwa [Real.log_pow, mul_comm]
  have hnat : K ≤ 4 ^ D := by exact_mod_cast hreal
  exact Nat.mul_le_mul_left 30 hnat

/-- Targets missed by the short composite branch with `q ≤ X`. -/
noncomputable def shortCompositeFailures23 (X D : ℕ) : Finset ℕ := by
  classical
  exact (Icc (X + X / 2 + 1) (2 * X)).filter fun n =>
    n % 30 = 16 ∧ ¬∃ a b : ℕ, a ≤ D ∧ a * b ≤ X + 8 ∧ FactorRow23 n a b

private theorem first_progression_point {P c : ℕ} (hP : 0 < P) (hc : c < P) (L : ℕ) :
    ∃ j : ℕ, L ≤ c + P * j ∧ c + P * j < L + P := by
  have hm := Nat.mod_lt L hP
  have hdiv := Nat.mod_add_div L P
  by_cases h : L ≤ c + P * (L / P)
  · exact ⟨L / P, h, by omega⟩
  · refine ⟨L / P + 1, ?_, ?_⟩
    all_goals rw [Nat.mul_add, mul_one]; omega

theorem short_composite_failures_lower {X D : ℕ} (hD : D ≤ X / 2) :
    (X - X / 2) / smallFactorPeriod D ≤ (shortCompositeFailures23 X D).card := by
  classical
  let L := X + X / 2 + 1
  let P := smallFactorPeriod D
  let K := (X - X / 2) / P
  obtain ⟨c, hc, hprog⟩ := fixed_family_progression_period (boundedFactors D)
    (fun a ha => boundedFactors_prime_coprime ha)
  have hcP : c < P := hc
  have hP : 0 < P := lt_of_le_of_lt (Nat.zero_le c) hcP
  obtain ⟨j₀, hfirst, hfirst'⟩ := first_progression_point hP hcP L
  let f : ℕ → ℕ := fun j => c + P * (j₀ + j)
  have hf : Function.Injective f := by
    intro a b hab
    have hMul := Nat.add_left_cancel hab
    have hsum := Nat.eq_of_mul_eq_mul_left hP hMul
    exact Nat.add_left_cancel hsum
  have hsub : (range K).image f ⊆ shortCompositeFailures23 X D := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    have hj' : j + 1 ≤ (X - X / 2) / P := by
      have := mem_range.mp hj
      omega
    have hStep : P * j + P ≤ X - X / 2 := by
      have hmul := (Nat.le_div_iff_mul_le hP).mp hj'
      simpa only [mul_comm (j + 1) P, Nat.mul_add, mul_one] using hmul
    have heq : f j = c + P * j₀ + P * j := by simp only [f, Nat.mul_add, Nat.add_assoc]
    have hhalf := Nat.div_le_self X 2
    have hlow : L ≤ f j := by omega
    have hhigh : f j ≤ 2 * X := by dsimp [L] at hfirst' hlow; omega
    change f j ∈ (Icc L (2 * X)).filter (fun n =>
      n % 30 = 16 ∧ ¬∃ a b : ℕ, a ≤ D ∧ a * b ≤ X + 8 ∧ FactorRow23 n a b)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hlow, hhigh⟩, (hprog (j₀ + j)).1, ?_⟩
    rintro ⟨a, b, haD, habX, hRow⟩
    have ha : a ∈ boundedFactors D :=
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨haD, hRow.1⟩, (factorRow23_large hRow).1⟩
    have hleft : f j + 8 - a * b = a := (hprog (j₀ + j)).2 a ha b hRow
    dsimp [L] at hlow
    omega
  calc
    K = (range K).card := (card_range K).symm
    _ = ((range K).image f).card := (card_image_of_injective _ hf).symm
    _ ≤ (shortCompositeFailures23 X D).card := card_le_card hsub

theorem short_composite_failures_explicit_lower {X D : ℕ} (hD : D ≤ X / 2) :
    (X - X / 2) / (30 * 4 ^ D) ≤ (shortCompositeFailures23 X D).card := by
  have hP : 0 < smallFactorPeriod D := Nat.mul_pos (by decide) <|
    prod_pos fun a ha => (boundedFactors_prime_coprime ha).1.pos
  have hmono : (X - X / 2) / (30 * 4 ^ D) ≤ (X - X / 2) / smallFactorPeriod D := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    exact (Nat.mul_le_mul_left _ (smallFactorPeriod_le D)).trans (Nat.div_mul_le_self _ _)
  exact hmono.trans (short_composite_failures_lower hD)

#print axioms composite_witness23_iff
#print axioms cofactor_interval_iff
#print axioms factorRow23_left_obstructions
#print axioms factorRow23_large_left_avoids
#print axioms fixed_family_progression_left_eq
#print axioms exists_inverse_progression
#print axioms cofactor_eval_eq_values
#print axioms cofactor_local_iff
#print axioms cofactor_seven_local_on_clean_targets
#print axioms factorRow23_iff_quotient_marks
#print axioms short_composite_failures_explicit_lower

end Chen39FixedCofactor
