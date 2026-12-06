import Chen39RightProjection
import Chen39FiveAdjustedWeight

/-! The forced-five branch in the fixed-power window has distinct, prescribed
cofactor pools on specific target progressions. The projection counts distinct
cofactors in the original interval, and the capacity estimate applies to both
the actual rough family and its subfamily with genuine right primes. -/

namespace QuantRowsToJoint39ForcedFiveSupply

open Finset Filter ArithmeticFunction
open ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.ChenMinor
open QuantRowsToJoint39Assembly QuantRowsToJoint39FourMoment QuantRowsToJoint39Squarefree
open Sol39Chen
open scoped Classical Topology
noncomputable section

open private Chen39RightProjection.left_upper from Chen39RightProjection
open private Chen39FiveAdjustedWeight.five_length from Chen39FiveAdjustedWeight

def cofactor (q : ℕ) : ℕ := (q + 8) / 5

def targetRow (X r : ℕ) : Finset ℕ :=
  (Icc (X + X / 2 + 1) (2 * X)).filter fun n => n % 210 = r

def rightProjection (X r : ℕ) (F : ℕ → Finset ℕ) : Finset ℕ :=
  (targetRow X r).biUnion F

def cofactorProjection (X r : ℕ) (F : ℕ → Finset ℕ) : Finset ℕ :=
  (rightProjection X r F).image cofactor

private theorem clean_mod {w p a : ℕ} (h : Clean w a) (hp : p.Prime)
    (hpw : p ≤ w) : a % p ≠ 0 := fun hzero =>
  h p (Nat.mem_primesLE.mpr ⟨hpw, hp⟩) (Nat.dvd_of_mod_eq_zero hzero)

private theorem residues_seven (x y : Fin 7) :
    (5 * x.val) % 7 = (y.val + 1) % 7 →
    (x.val = 1 ↔ y.val = 4) ∧ (x.val = 2 ↔ y.val = 2) ∧ (x.val = 5 ↔ y.val = 3) := by
  revert x y
  decide

private theorem cofactor_mod_seven {b q : ℕ} (h : 5 * b = q + 8) :
    (b % 7 = 1 ↔ q % 7 = 4) ∧ (b % 7 = 2 ↔ q % 7 = 2) ∧ (b % 7 = 5 ↔ q % 7 = 3) := by
  apply residues_seven ⟨b % 7, Nat.mod_lt b (by decide)⟩ ⟨q % 7, Nat.mod_lt q (by decide)⟩
  calc
    _ = (5 * b) % 7 := (Nat.mul_mod 5 b 7).symm
    _ = (q + 8) % 7 := congrArg (· % 7) h
    _ = _ := Nat.add_mod q 8 7

private theorem right_residues (r : Fin 7) :
    r.val ≠ 0 → (r.val + 2) % 7 ≠ 0 → (r.val + 6) % 7 ≠ 0 → (r.val + 1) % 7 ≠ 0 →
      r.val = 2 ∨ r.val = 3 ∨ r.val = 4 := by
  revert r
  decide

private theorem not_left_residue {n q k : ℕ} (hq : q ≤ n)
    (hp : (n - q + k) % 7 ≠ 0) : q % 7 ≠ (n + k) % 7 := by
  intro h
  have hN : q + (n - q + k) = n + k := by omega
  have hMod : q + (n - q + k) ≡ q + 0 [MOD 7] := by
    rw [hN, Nat.add_zero]
    exact h.symm
  exact hp (by simpa [Nat.ModEq] using Nat.ModEq.add_left_cancel' q hMod)

/-- In the two target classes which exclude the other right wheel mod 5, the
cofactor has three regular residues mod 7. The left conditions discard the
two residues for which either left form is zero mod 7. -/
theorem forced_cofactor {X n q : ℕ} {γ : ℝ} (hY : 7 ≤ powerFloor X γ)
    (hn : n % 30 = 16 ∨ n % 30 = 4) (hq : q ∈ fixedPowerRight X n γ) :
    q % 150 = 47 ∧ 5 * cofactor q = q + 8 ∧ cofactor q % 30 = 11 ∧
    (cofactor q % 7 = 1 ∨ cofactor q % 7 = 2 ∨ cofactor q % 7 = 5) ∧
    q % 7 ≠ n % 7 ∧ q % 7 ≠ (n + 2) % 7 := by
  obtain ⟨_, hpI, _, _, _, _, hp, hp₂, _, _, _, _, hWheel⟩ :=
    mem_filter.mp (show q ∈ jointRight (3 * X / 5) n
      (powerFloor X γ) (powerFloor X γ) from hq)
  have hqle : q ≤ n := by have := (mem_Ioc.mp hpI).1; omega
  have hp5 := clean_mod hp (by decide : Nat.Prime 5) (by omega)
  have hp₂5 := clean_mod hp₂ (by decide : Nat.Prime 5) (by omega)
  have hp7 := clean_mod hp (by decide : Nat.Prime 7) hY
  have hp₂7 := clean_mod hp₂ (by decide : Nat.Prime 7) hY
  obtain ⟨hWheel, h7, h72, h76, h78⟩ := hWheel
  have hq150 : q % 150 = 47 := by
    rcases hWheel with h | h
    · rcases hn with hn | hn <;> omega
    · exact h
  have heq : 5 * cofactor q = q + 8 := by dsimp [cofactor]; omega
  have hb30 : cofactor q % 30 = 11 := by omega
  have hmod7 : q % 7 = 2 ∨ q % 7 = 3 ∨ q % 7 = 4 := by
    simp only [Nat.dvd_iff_mod_eq_zero] at h7 h72 h76 h78
    rw [Nat.add_mod q 2 7] at h72
    rw [Nat.add_mod q 6 7] at h76
    rw [Nat.add_mod q 8 7] at h78
    exact right_residues ⟨q % 7, Nat.mod_lt q (by decide)⟩ h7 h72 h76 h78
  obtain ⟨h₁, h₂, h₅⟩ := cofactor_mod_seven heq
  have hb7 : cofactor q % 7 = 1 ∨ cofactor q % 7 = 2 ∨ cofactor q % 7 = 5 := by
    simpa only [h₁, h₂, h₅, or_comm, or_left_comm] using hmod7
  have hp₀ : (n - q + 0) % 7 ≠ 0 := by simpa only [Nat.add_zero] using hp7
  have hleft : q % 7 ≠ n % 7 := by
    simpa only [Nat.add_zero] using not_left_residue hqle hp₀
  exact ⟨hq150, heq, hb30, hb7, hleft, not_left_residue hqle hp₂7⟩

private theorem crt_cofactor {b c : ℕ} (hb : b % 30 = c % 30)
    (hc : b % 7 = c % 7) (hsmall : c < 210) : b % 210 = c := by
  have h := (Nat.modEq_and_modEq_iff_modEq_mul
    (show Nat.Coprime 30 7 by decide)).mp ⟨hb, hc⟩
  exact (show b % 210 = c % 210 from h).trans (Nat.mod_eq_of_lt hsmall)

/-- In residue 16 the left two conditions force the single row 131. In
residue 106 the same left conditions exclude it and permit rows 71 and 191. -/
theorem disjoint_slots {X n q : ℕ} {γ : ℝ} (hY : 7 ≤ powerFloor X γ)
    (hq : q ∈ fixedPowerRight X n γ) :
    (n % 210 = 16 → cofactor q % 210 = 131) ∧
    (n % 210 = 106 → cofactor q % 210 = 71 ∨ cofactor q % 210 = 191) := by
  constructor
  · intro hn
    have hn30 : n % 30 = 16 := by omega
    obtain ⟨_, heq, hb30, hb7, hleft, hleft₂⟩ :=
      forced_cofactor hY (Or.inl hn30) hq
    have hn7 : n % 7 = 2 := by omega
    have hn7' : (n + 2) % 7 = 4 := by omega
    obtain ⟨h₁, h₂, h₅⟩ := cofactor_mod_seven heq
    have hb7' : cofactor q % 7 = 5 := by omega
    exact crt_cofactor hb30 hb7' (by decide)
  · intro hn
    have hn30 : n % 30 = 16 := by omega
    obtain ⟨_, heq, hb30, hb7, hleft, hleft₂⟩ :=
      forced_cofactor hY (Or.inl hn30) hq
    have hn7' : (n + 2) % 7 = 3 := by omega
    have h₅ := (cofactor_mod_seven heq).2.2
    have hb7' : cofactor q % 7 = 1 ∨ cofactor q % 7 = 2 := by omega
    rcases hb7' with hb7 | hb7
    · exact Or.inl (crt_cofactor hb30 hb7 (by decide))
    · exact Or.inr (crt_cofactor hb30 hb7 (by decide))

/-- Positivity of the adjusted right weight on this row produces three actual
primes in the cofactor variable. This keeps both Chen summands in the same
fixed-power, squarefree witness. -/
theorem cofactor_primes_of_success {X n q : ℕ} {γ : ℝ}
    (hY : 7 ≤ powerFloor X γ) (hn : n % 30 = 16 ∨ n % 30 = 4)
    (hq : q ∈ Chen39FiveAdjustedWeight.successes X n γ) :
    q = 5 * cofactor q - 8 ∧ (cofactor q).Prime ∧
      (5 * cofactor q - 8).Prime ∧ (5 * cofactor q - 2).Prime := by
  obtain ⟨hq, h₆, h₈⟩ := mem_filter.mp hq
  have hf : q ∈ fixedPowerRight X n γ := (mem_filter.mp hq).1
  obtain ⟨h150, heq, _, _, _, _⟩ := forced_cofactor hY hn hf
  have h5 : 5 ∣ q + 8 := ⟨cofactor q, heq.symm⟩
  have hlen := Chen39FiveAdjustedWeight.five_length h5 (by omega : 5 < q + 8)
  have hb : 1 < cofactor q := by omega
  have hpos : 0 < (cofactor q).primeFactorsList.length :=
    cardFactors_pos_iff_one_lt.mpr hb
  change (q+8).primeFactorsList.length = 1 + (cofactor q).primeFactorsList.length at hlen
  have hUp : 1 + (cofactor q).primeFactorsList.length ≤ 1 + 1 := hlen ▸ h₈
  have hbPrime : (cofactor q).Prime :=
    cardFactors_eq_one_iff_prime.mp (Nat.le_antisymm (Nat.le_of_add_le_add_left hUp) hpos)
  have hChen := (mem_filter.mp (show q ∈ jointRight (3 * X / 5) n
      (powerFloor X γ) (powerFloor X γ) from hf)).2.2.1
  have hqPrime : q.Prime := hChen.1
  have hEq₀ : q = 5 * cofactor q - 8 := by omega
  have hEq₆ : q + 6 = 5 * cofactor q - 2 := by omega
  exact ⟨hEq₀, hbPrime, hEq₀ ▸ hqPrime, hEq₆ ▸ h₆⟩

private theorem targetRow_card {X r : ℕ} (hX : 1680 ≤ X) (hr : r < 210) :
    X ≤ 1680 * (targetRow X r).card := by
  let f (i : ℕ) := 210 * ((X + X / 2) / 210 + 1 + i) + r
  have hcard : X / 840 ≤ (targetRow X r).card := by
    rw [← card_range (X / 840)]
    apply card_le_card_of_injOn f
    · intro i hi
      have hi' := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩,
        by dsimp [f]; omega⟩
    · intro i _ j _ hij
      dsimp only [f] at hij
      omega
  omega

/-- The physical pair `(n-q,b)` determines both `n` and `q` on the
forced-five branch. -/
theorem cofactor_capacity {X r : ℕ} {γ : ℝ} (F : ℕ → Finset ℕ) (G : Finset ℕ)
    (hY : 7 ≤ powerFloor X γ) (hG : G ⊆ targetRow X r)
    (hrow : r % 30 = 16 ∨ r % 30 = 4)
    (hF : ∀ n ∈ G, F n ⊆ fixedPowerRight X n γ) :
    (∑ n ∈ G, (F n).card) ≤
      (Chen39RightProjection.leftPool X γ).card * (cofactorProjection X r F).card := by
  have hnrow (n : ℕ) (hn : n ∈ G) : n % 30 = 16 ∨ n % 30 = 4 := by
    have hm := (mem_filter.mp (hG hn)).2
    have he : n % 30 = r % 30 := by omega
    simpa only [he] using hrow
  have hP (n q : ℕ) (hn : n ∈ G) (hq : q ∈ F n) :
      n - q ∈ Chen39RightProjection.leftPool X γ := by
    have hf := hF n hn hq
    obtain ⟨_, hp, _, _, _, _, hp₁, hp₂, _⟩ :=
      mem_filter.mp (show q ∈ jointRight (3 * X / 5) n
        (powerFloor X γ) (powerFloor X γ) from hf)
    exact mem_filter.mpr ⟨hp, hp₁, hp₂⟩
  have hqle (n q : ℕ) (hn : n ∈ G) (hq : q ∈ F n) : q ≤ n := by
    have hp := (mem_Ioc.mp (mem_filter.mp (hP n q hn hq)).1).1
    omega
  let f (a : (n : ℕ) × ℕ) := (a.1 - a.2, cofactor a.2)
  rw [← card_sigma, ← card_product]
  apply card_le_card_of_injOn f
  · rintro ⟨n, q⟩ h
    obtain ⟨hn, hq⟩ := mem_sigma.mp h
    exact mem_product.mpr ⟨hP n q hn hq,
      mem_image.mpr ⟨q, mem_biUnion.mpr ⟨n, hG hn, hq⟩, rfl⟩⟩
  · rintro ⟨n, q⟩ h ⟨m, s⟩ h' he
    obtain ⟨hn, hq⟩ := mem_sigma.mp h
    obtain ⟨hm, hs⟩ := mem_sigma.mp h'
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    change cofactor q = cofactor s at he₂
    have hqeq := (forced_cofactor hY (hnrow n hn) (hF n hn hq)).2.1
    have hseq := (forced_cofactor hY (hnrow m hm) (hF m hm hs)).2.1
    have hqs : q = s := by
      rw [he₂] at hqeq
      exact Nat.add_right_cancel (hqeq.symm.trans hseq)
    subst s
    change n - q = m - q at he₁
    have hnm : n = m := by
      have := hqle n q hn hq
      have := hqle m q hm hs
      omega
    subst m
    rfl

/-- A uniform per-target count on any of the forced-five rows is transferred
to distinct cofactors at a cost of exactly two logarithmic powers from
the available left summands. -/
theorem project_row_counts {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (r : ℕ), r < 210 → r % 30 = 16 ∨ r % 30 = 4 →
      ∀ (E : Finset ℕ), (E.card : ℝ) ≤ (X : ℝ) / 3360 →
      ∀ (F : ℕ → Finset ℕ), (∀ n, F n ⊆ fixedPowerRight X n γ) →
      ∀ H : ℝ, 0 ≤ H →
        (∀ n ∈ targetRow X r \ E, H ≤ ((F n).card : ℝ)) →
        H * (1 + Real.log X)^2 / C ≤ ((cofactorProjection X r F).card : ℝ) := by
  obtain ⟨C, hC, hUpper⟩ := Chen39RightProjection.left_upper hγ
  have hCut := ((tendsto_rpow_atTop hγ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (7 : ℝ)
  refine ⟨3360 * C, by positivity, ?_⟩
  filter_upwards [hCut, hUpper, eventually_ge_atTop (1680 : ℕ)] with X hCut hUpper hX
  intro r hr hrow E hE F hF H hH hcount
  have hY : 7 ≤ powerFloor X γ := Nat.le_floor hCut
  have hXPos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  let G := targetRow X r \ E
  let L := 1 + Real.log (X : ℝ)
  let M := (cofactorProjection X r F).card
  have hL : 0 < L := by
    dsimp [L]
    linarith only [Real.log_natCast_nonneg X]
  have hcover : (targetRow X r).card ≤ G.card + E.card := by
    refine (card_le_card (t := G ∪ E) ?_).trans (card_union_le _ _)
    intro n hn
    by_cases h : n ∈ E
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn, h⟩)
  have hsize : (X : ℝ) ≤ 1680 * ((G.card : ℝ) + E.card) := by
    exact_mod_cast (targetRow_card hX hr).trans (Nat.mul_le_mul_left 1680 hcover)
  have hgood : (X : ℝ) / 3360 ≤ (G.card : ℝ) := by
    linarith only [hsize, hE]
  have hsum : (G.card : ℝ) * H ≤ ∑ n ∈ G, ((F n).card : ℝ) := by
    simpa using (sum_le_sum (s := G) hcount)
  have hcap : (∑ n ∈ G, ((F n).card : ℝ)) ≤
      ((Chen39RightProjection.leftPool X γ).card : ℝ) * (M : ℝ) := by
    exact_mod_cast cofactor_capacity F G hY sdiff_subset hrow (fun n _ => hF n)
  have hleft : ((Chen39RightProjection.leftPool X γ).card : ℝ) ≤ C * X / L^2 :=
    (le_div_iff₀ (sq_pos_of_pos hL)).mpr hUpper
  have hTotal : ((X : ℝ) / 3360) * H ≤ (C * X / L^2) * M :=
    (mul_le_mul_of_nonneg_right hgood hH).trans
      (hsum.trans (hcap.trans (mul_le_mul_of_nonneg_right hleft (Nat.cast_nonneg _))))
  change H * L^2 / (3360 * C) ≤ (M : ℝ)
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left (a := (X : ℝ)) _ hXPos
  calc
    (X : ℝ) * (H * L^2) = (3360 * L^2) * (((X : ℝ) / 3360) * H) := by ring
    _ ≤ (3360 * L^2) * ((C * X / L^2) * M) :=
      mul_le_mul_of_nonneg_left hTotal (by positivity)
    _ = (X : ℝ) * ((M : ℝ) * (3360 * C)) := by
      field_simp [hL.ne']

private theorem eventual_exception_bound {ρ A : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ X : ℕ in atTop, A * (X : ℝ) ^ (1 - ρ) ≤ (X : ℝ) / 3360 := by
  have hPow := ((tendsto_rpow_atTop hρ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (3360 * A)
  filter_upwards [hPow, eventually_ge_atTop (1 : ℕ)] with X hPow hX
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_sub hx, Real.rpow_one]
  calc
    _ = ((X : ℝ) / 3360) * ((3360 * A) / (X : ℝ)^ρ) := by ring
    _ ≤ ((X : ℝ) / 3360) * 1 := mul_le_mul_of_nonneg_left
      ((div_le_one (Real.rpow_pos_of_pos hx ρ)).mpr hPow) (div_nonneg hx.le (by norm_num))
    _ = _ := mul_one _

/-- The unconditional fixed-power, squarefree count already supplies cofactors
of order X/log⁴ X separately on every target row forced onto this branch. -/
theorem rough_supply_by_row :
    ∃ γ k : ℝ, 0 < γ ∧ 0 < k ∧ ∀ᶠ X : ℕ in atTop,
      ∀ r : ℕ, r < 210 → r % 30 = 16 ∨ r % 30 = 4 →
        k * (X : ℝ) / (1 + Real.log X)^4 ≤
          ((cofactorProjection X r (fun n => squarefreeFixedPowerRight X n γ)).card : ℝ) := by
  obtain ⟨c, γ, ρ, _, hc, hγ, hρ, _, hCount⟩ := fixed_power_joint_squarefree_count
  obtain ⟨C, hC, hProjection⟩ := project_row_counts hγ
  refine ⟨γ, c / (2 * C), hγ, by positivity, ?_⟩
  have hPow := eventual_exception_bound (A := 1050^2) hρ
  filter_upwards [hCount, hProjection, hPow] with X hCount hProjection hPow
  obtain ⟨E, hE, hCount⟩ := hCount
  intro r hr hrow
  let L := 1 + Real.log (X : ℝ)
  have hL : 0 < L := by
    dsimp [L]
    linarith only [Real.log_natCast_nonneg X]
  let H := (c / 2) * (X : ℝ) / L^6
  have hH : 0 ≤ H := by
    dsimp only [H]
    positivity
  have hLower := hProjection r hr hrow E (hE.trans hPow)
    (fun n => squarefreeFixedPowerRight X n γ) (fun _ => filter_subset _ _) H hH
  have hEach : ∀ n ∈ targetRow X r \ E,
      H ≤ ((squarefreeFixedPowerRight X n γ).card : ℝ) := by
    intro n hn
    obtain ⟨hn, hne⟩ := mem_sdiff.mp hn
    obtain ⟨hI, hrn⟩ := mem_filter.mp hn
    obtain ⟨hLo, hHi⟩ := mem_Icc.mp hI
    have hn₆ : n % 6 = 4 := by rcases hrow with h | h <;> omega
    exact (hCount n (by omega) hHi hn₆ hne).2.1
  convert hLower hEach using 1
  change c / (2 * C) * (X : ℝ) / L^4 = ((c / 2) * (X : ℝ) / L^6) * L^2 / C
  field_simp [hL.ne', hC.ne']

theorem rightProjection_subset {X r : ℕ} {γ : ℝ} {F : ℕ → Finset ℕ}
    (hrow : r % 30 = 16 ∨ r % 30 = 4)
    (hF : ∀ n, F n ⊆ squarefreeFixedPowerRight X n γ) :
    rightProjection X r F ⊆ Chen39RightProjection.projections X γ := by
  intro q hq
  obtain ⟨n, hn, hq⟩ := mem_biUnion.mp hq
  obtain ⟨hI, hres⟩ := mem_filter.mp hn
  have h6 : n % 6 = 4 := by rcases hrow with h | h <;> omega
  exact mem_biUnion.mpr ⟨n, mem_filter.mpr ⟨hI, h6⟩, hF n hq⟩

private theorem q_mod_of_cofactor {q b : ℕ} (h : 5 * cofactor q = q + 8)
    (hb : cofactor q % 210 = b) (hb₀ : 2 ≤ b) (hb₁ : b < 210) :
    q % 1050 = 5 * b - 8 := by
  have hx : cofactor q ≡ b [MOD 210] := hb.trans (Nat.mod_eq_of_lt hb₁).symm
  have h5 := hx.mul_left' 5
  change (5 * cofactor q) % 1050 = (5 * b) % 1050 at h5
  rw [h, Nat.mod_eq_of_lt (by omega : 5 * b < 1050)] at h5
  omega

/-- The disjoint cofactor pools correspond to explicit residue classes of the
right endpoint in the original count. -/
theorem rightProjection_slots {X : ℕ} {γ : ℝ} {F : ℕ → Finset ℕ}
    (hY : 7 ≤ powerFloor X γ) (hF : ∀ n, F n ⊆ fixedPowerRight X n γ) :
    (∀ q ∈ rightProjection X 16 F, q % 1050 = 647) ∧
      (∀ q ∈ rightProjection X 106 F, q % 1050 = 347 ∨ q % 1050 = 947) := by
  constructor
  · intro q hq
    obtain ⟨n, hn, hq⟩ := mem_biUnion.mp hq
    have hmod : n % 210 = 16 := (mem_filter.mp hn).2
    have h₃₀ : n % 30 = 16 := by omega
    have hf := hF n hq
    have hb := (disjoint_slots hY hf).1 hmod
    have hEq := (forced_cofactor hY (Or.inl h₃₀) hf).2.1
    exact q_mod_of_cofactor hEq hb (by decide) (by decide)
  · intro q hq
    obtain ⟨n, hn, hq⟩ := mem_biUnion.mp hq
    have hmod : n % 210 = 106 := (mem_filter.mp hn).2
    have h₃₀ : n % 30 = 16 := by omega
    have hf := hF n hq
    have hb := (disjoint_slots hY hf).2 hmod
    have hEq := (forced_cofactor hY (Or.inl h₃₀) hf).2.1
    rcases hb with hb | hb
    · exact Or.inl (q_mod_of_cofactor hEq hb (by decide) (by decide))
    · exact Or.inr (q_mod_of_cofactor hEq hb (by decide) (by decide))

/-- Each of the two disjoint right pools contains at least cX/log⁴ X genuine
Chen endpoints of fixed-power, fully squarefree representations. The two
extra right forms retain their proved roughness in this conclusion. -/
theorem right_reference_supply_two_slots :
    ∃ γ k : ℝ, 0 < γ ∧ 0 < k ∧ ∀ᶠ X : ℕ in atTop,
      let P := Chen39RightProjection.projections X γ
      let H := k * (X : ℝ) / (1 + Real.log X)^4
      H ≤ ((P.filter (fun q => q % 1050 = 647)).card : ℝ) ∧
      H ≤ ((P.filter (fun q => q % 1050 = 347 ∨ q % 1050 = 947)).card : ℝ) := by
  obtain ⟨γ, k, hγ, hk, hLower⟩ := rough_supply_by_row
  have hCut := ((tendsto_rpow_atTop hγ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (7 : ℝ)
  refine ⟨γ, k, hγ, hk, ?_⟩
  filter_upwards [hLower, hCut] with X hLower hCut
  let F : ℕ → Finset ℕ := fun n => squarefreeFixedPowerRight X n γ
  have hF : ∀ n, F n ⊆ fixedPowerRight X n γ := fun _ => filter_subset _ _
  have hY : 7 ≤ powerFloor X γ := Nat.le_floor hCut
  obtain ⟨hA, hB⟩ := rightProjection_slots hY hF
  have hSub {r : ℕ} (hr : r % 30 = 16 ∨ r % 30 = 4) :
      rightProjection X r F ⊆ Chen39RightProjection.projections X γ :=
    rightProjection_subset hr (fun _ => Subset.rfl)
  have hProj {r : ℕ} : (cofactorProjection X r F).card ≤ (rightProjection X r F).card :=
    card_image_le
  have hSub₁ : rightProjection X 16 F ⊆
      (Chen39RightProjection.projections X γ).filter (fun q => q % 1050 = 647) :=
    fun q hq => mem_filter.mpr ⟨hSub (by decide) hq, hA q hq⟩
  have hSub₂ : rightProjection X 106 F ⊆
      (Chen39RightProjection.projections X γ).filter (fun q => q % 1050 = 347 ∨ q % 1050 = 947) :=
    fun q hq => mem_filter.mpr ⟨hSub (by decide) hq, hB q hq⟩
  exact ⟨(hLower 16 (by decide) (by decide)).trans
      (Nat.cast_le.mpr (hProj.trans (card_le_card hSub₁))),
    (hLower 106 (by decide) (by decide)).trans
      (Nat.cast_le.mpr (hProj.trans (card_le_card hSub₂)))⟩

#print axioms disjoint_slots
#print axioms cofactor_primes_of_success
#print axioms cofactor_capacity
#print axioms project_row_counts
#print axioms rough_supply_by_row
#print axioms right_reference_supply_two_slots

end
end QuantRowsToJoint39ForcedFiveSupply