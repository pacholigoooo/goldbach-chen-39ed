import Chen39TripleSwitchBV
import Chen39TripleBVCompression

/-! Trivial envelopes for the same switched stock and second moments for the CRT moduli. -/

namespace Chen39TripleBVSecondMoment

open Finset Filter Chen39TripleSwitch Chen39TripleSwitchBV Chen39TripleBVCompression
open scoped Classical

def pointMultiplicity (Z Y N t : ℕ) : ℕ :=
  (((lowPrimes Z Y ×ˢ highPrimes Y N) ×ˢ highPrimes Y N).filter (fun x => value x = t)).card

private theorem low_prime_unique {Y r s v a b c : ℕ}
    (hr : r.Prime) (hs : s.Prime) (hv : v.Prime) (ha : a.Prime) (haY : a < Y)
    (hsY : Y ≤ s) (hvY : Y ≤ v) (he : a * b * c = r * s * v) : a = r := by
  have hd : a ∣ r * s * v := he ▸ (dvd_mul_right a b).trans (dvd_mul_right (a * b) c)
  rcases ha.dvd_mul.mp hd with h | h
  · rcases ha.dvd_mul.mp h with h | h
    · exact (Nat.prime_dvd_prime_iff_eq ha hr).mp h
    · have heq := (Nat.prime_dvd_prime_iff_eq ha hs).mp h
      omega
  · have heq := (Nat.prime_dvd_prime_iff_eq ha hv).mp h
    omega

private theorem triple_box_mem {Z Y N : ℕ} {x : StockPoint}
    (h : x ∈ (lowPrimes Z Y ×ˢ highPrimes Y N) ×ˢ highPrimes Y N) :
    x.1.1.Prime ∧ x.1.2.Prime ∧ x.2.Prime ∧ x.1.1 < Y ∧ Y ≤ x.1.2 ∧ Y ≤ x.2 := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp h
  obtain ⟨hr, hs⟩ := mem_product.mp h₁
  obtain ⟨hrI, hrP⟩ := mem_filter.mp hr
  obtain ⟨hsI, hsP⟩ := mem_filter.mp hs
  obtain ⟨hvI, hvP⟩ := mem_filter.mp h₂
  exact ⟨hrP, hsP, hvP, (mem_Ico.mp hrI).2, (mem_Icc.mp hsI).1, (mem_Icc.mp hvI).1⟩

/-- A low prime is unique, and its two high partners admit at most two orders. -/
theorem pointMultiplicity_le_two (Z Y N t : ℕ) : pointMultiplicity Z Y N t ≤ 2 := by
  let S := ((lowPrimes Z Y ×ˢ highPrimes Y N) ×ˢ highPrimes Y N).filter (fun x => value x = t)
  change S.card ≤ 2
  by_cases hS : S.Nonempty
  · obtain ⟨base, hb⟩ := hS
    obtain ⟨hb', hbt⟩ := mem_filter.mp hb
    obtain ⟨hbr, hbs, hbv, _, hbY, hbY'⟩ := triple_box_mem hb'
    have hR (x : StockPoint) (hx : x ∈ S) : x.1.1 = base.1.1 := by
      obtain ⟨hx', hxt⟩ := mem_filter.mp hx
      obtain ⟨hxr, _, _, hxY, _⟩ := triple_box_mem hx'
      exact low_prime_unique hbr hbs hbv hxr hxY hbY hbY' (hxt.trans hbt.symm)
    let highPair (x : StockPoint) : ℕ × ℕ := (x.1.2, x.2)
    have hInj : Set.InjOn highPair (↑S : Set StockPoint) := by
      intro x hx y hy he
      change (x.1.2, x.2) = (y.1.2, y.2) at he
      exact Prod.ext (Prod.ext ((hR x hx).trans (hR y hy).symm)
        (congrArg (fun p : ℕ × ℕ => p.1) he)) (congrArg (fun p : ℕ × ℕ => p.2) he)
    rw [← card_image_of_injOn hInj]
    apply two_high_coefficient (t := base.1.2 * base.2)
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨hx', hxt⟩ := mem_filter.mp hx
    obtain ⟨_, hxs, hxv, _⟩ := triple_box_mem hx'
    have h := hxt.trans hbt.symm
    rw [value, value, hR x hx, mul_assoc, mul_assoc] at h
    exact ⟨hxs, hxv, Nat.eq_of_mul_eq_mul_left hbr.pos h⟩
  · rw [not_nonempty_iff_eq_empty.mp hS]
    simp

theorem windowMass_eq_sum_multiplicity (Z Y N L U : ℕ) (A : ℕ → Prop) :
    windowMass (lowPrimes Z Y) (highPrimes Y N) (highPrimes Y N) L U A =
      ∑ t ∈ (Ioc L U).filter A, (pointMultiplicity Z Y N t : ℝ) := by
  let Box := (lowPrimes Z Y ×ˢ highPrimes Y N) ×ˢ highPrimes Y N
  let T := (Ioc L U).filter A
  let B := Box.filter (fun x => value x ∈ T)
  have hm : ∀ x ∈ B, value x ∈ T := fun _ hx => (mem_filter.mp hx).2
  calc
    _ = ∑ _x ∈ B, (1 : ℝ) := by
      simp only [windowMass, B, Box, T, sum_filter, mem_filter, mem_Ioc, and_assoc]
    _ = ∑ t ∈ T, ∑ _x ∈ B.filter (fun x => value x = t), (1 : ℝ) := by
      exact (sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ))).symm
    _ = _ := by
      apply sum_congr rfl
      intro t ht
      have hEq : B.filter (fun x => value x = t) = Box.filter (fun x => value x = t) := by
        ext x
        simp only [B, mem_filter]
        constructor
        · rintro ⟨⟨hx, _⟩, he⟩
          exact ⟨hx, he⟩
        · rintro ⟨hx, rfl⟩
          exact ⟨⟨hx, ht⟩, rfl⟩
      simp [hEq, pointMultiplicity, Box]

theorem windowMass_nonneg (Z Y N L U : ℕ) (A : ℕ → Prop) :
    0 ≤ windowMass (lowPrimes Z Y) (highPrimes Y N) (highPrimes Y N) L U A := by
  rw [windowMass_eq_sum_multiplicity]
  positivity

theorem windowMass_le_twice_card (Z Y N L U : ℕ) (A : ℕ → Prop) :
    windowMass (lowPrimes Z Y) (highPrimes Y N) (highPrimes Y N) L U A ≤
      2 * (((Ioc L U).filter A).card : ℝ) := by
  rw [windowMass_eq_sum_multiplicity, mul_comm (2 : ℝ), ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun t _ => by exact_mod_cast pointMultiplicity_le_two Z Y N t)

theorem modClass_card_le (L U h a : ℕ) :
    ((Ioc L U).filter (fun t => t ≡ a [MOD h])).card ≤ U / h + 1 := by
  let S := (Ioc L U).filter (fun t => t ≡ a [MOD h])
  have hInj : Set.InjOn (fun t : ℕ => t / h) (↑S : Set ℕ) := by
    intro s hs t ht he
    change s / h = t / h at he
    have hM := (mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm
    change s % h = t % h at hM
    calc
      s = s % h + h * (s / h) := (Nat.mod_add_div s h).symm
      _ = t % h + h * (t / h) := by rw [hM, he]
      _ = t := Nat.mod_add_div t h
  have hSub : S.image (fun t => t / h) ⊆ range (U / h + 1) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hq
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp ht).1).2))
  have hCard := card_le_card hSub
  rwa [card_image_of_injOn hInj, card_range] at hCard

theorem windowMass_le_twice_upper (Z Y N L U : ℕ) (A : ℕ → Prop) :
    windowMass (lowPrimes Z Y) (highPrimes Y N) (highPrimes Y N) L U A ≤ 2 * (U : ℝ) := by
  refine (windowMass_le_twice_card Z Y N L U A).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hC := card_le_card (filter_subset A (Ioc L U))
  rw [Nat.card_Ioc] at hC
  exact_mod_cast hC.trans (Nat.sub_le U L)

/-- In the working modulus range the sharp switched stock in any class has a trivial AP bound. -/
theorem windowMass_ap_le_four_div_totient {L U h a : ℕ} (Z Y N : ℕ)
    (hh : 0 < h) (hhU : h ≤ U) :
    windowMass (lowPrimes Z Y) (highPrimes Y N) (highPrimes Y N) L U
      (fun t => t ≡ a [MOD h]) ≤ 4 * (U : ℝ) / h.totient := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have hφ : (0 : ℝ) < (h.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hFloor : ((U / h : ℕ) : ℝ) ≤ U / (h : ℝ) :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self U h)
  have hOne : (1 : ℝ) ≤ U / (h : ℝ) := (le_div_iff₀ hp).mpr (by
    rw [one_mul]
    exact_mod_cast hhU)
  have hRatio : (U : ℝ) / h ≤ (U : ℝ) / h.totient :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg U) hφ (Nat.cast_le.mpr (Nat.totient_le h))
  let T := @Finset.filter ℕ (fun t => t ≡ a [MOD h])
    (fun t => Classical.propDecidable (t ≡ a [MOD h])) (Ioc L U)
  have hSet : T = (Ioc L U).filter (fun t => t ≡ a [MOD h]) := by
    ext t
    simp only [T, mem_filter]
  have hK : (T.card : ℝ) ≤ ((U / h : ℕ) : ℝ) + 1 := by
    rw [hSet]
    exact_mod_cast modClass_card_le L U h a
  have hM := windowMass_le_twice_card Z Y N L U (fun t => t ≡ a [MOD h])
  change _ ≤ 2 * (T.card : ℝ) at hM
  rw [mul_div_assoc]
  calc
    _ ≤ 2 * (((U / h : ℕ) : ℝ) + 1) := hM.trans (mul_le_mul_of_nonneg_left hK (by norm_num))
    _ ≤ 2 * ((U : ℝ) / h + (U : ℝ) / h) :=
      mul_le_mul_of_nonneg_left (add_le_add hFloor hOne) (by norm_num)
    _ = 4 * ((U : ℝ) / h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hRatio (by norm_num)

theorem abs_switchError_le_two_div_totient {X h a : ℕ} (hX : 480 ≤ X)
    (Z Y : ℕ) (hh : 0 < h) (hhX : h ≤ X) :
    |switchError X Z Y h a| ≤ 2 * (X : ℝ) / h.totient := by
  have hu := (switch_endpoints hX).2.2
  let R := lowPrimes Z Y
  let H := highPrimes Y X
  let L := lowerShift X
  let U := upperShift X
  have hφ : (0 : ℝ) ≤ (h.totient : ℝ) := Nat.cast_nonneg _
  have hC : windowMass R H H L U (fun t => t.Coprime h) / (h.totient : ℝ) ≤ 2 * X / h.totient := by
    apply div_le_div_of_nonneg_right _ hφ
    exact (windowMass_le_twice_upper Z Y X L U _).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by norm_num))
  have hA : windowMass R H H L U (fun t => t ≡ a [MOD h]) ≤ 4 * (X : ℝ) / h.totient := by
    have hExt : windowMass R H H L U (fun t => t ≡ a [MOD h]) ≤
        windowMass R H H L X (fun t => t ≡ a [MOD h]) := by
      unfold windowMass
      apply sum_le_sum
      intro x _
      split
      · rename_i hx
        simp [show L < value x ∧ value x ≤ X ∧ value x ≡ a [MOD h] from
          ⟨hx.1, hx.2.1.trans hu, hx.2.2⟩]
      · split <;> norm_num
    exact hExt.trans (windowMass_ap_le_four_div_totient Z Y X hh hhX)
  have hA₀ : 0 ≤ windowMass R H H L U (fun t => t ≡ a [MOD h]) :=
    windowMass_nonneg Z Y X L U _
  have hC₀ : 0 ≤ windowMass R H H L U (fun t => t.Coprime h) / (h.totient : ℝ) :=
    div_nonneg (windowMass_nonneg Z Y X L U _) hφ
  change |(windowMass R H H L U (fun t => t ≡ a [MOD h]) -
    windowMass R H H L U (fun t => t.Coprime h) / (h.totient : ℝ)) / 2| ≤ _
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  apply (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).mpr
  simp only [mul_div_assoc] at hA hC ⊢
  rw [abs_le]
  constructor <;> linarith only [hA, hA₀, hC, hC₀, (show 0 ≤ (X : ℝ) / h.totient by positivity)]

open ChenSquareSample.RoughModel (prime_product_band)
open ChenSquareSample.WindowModel (primeProduct)

open private Chen39TripleBVCompression.block_coprime Chen39TripleBVCompression.small_row_recovered
  from Chen39TripleBVCompression

private theorem block_totient_product {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (blockModulus P).totient = ∏ p ∈ P, (p - 1) := by
  induction P using Finset.induction_on with
  | empty => simp [blockModulus]
  | @insert p P hp ih =>
    have hPrime := hP p (mem_insert_self ..)
    have hRest : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hc : p.Coprime (blockModulus P) := by
      have h := Chen39TripleBVCompression.block_coprime (P := {p}) (Q := P) (by simpa using hPrime) hRest
        (disjoint_singleton_left.mpr hp)
      simpa [blockModulus] using h
    calc
      _ = (p * blockModulus P).totient := by simp [blockModulus, prod_insert hp]
      _ = (p - 1) * (blockModulus P).totient := by rw [Nat.totient_mul hc, Nat.totient_prime hPrime]
      _ = _ := by rw [prod_insert hp, ih hRest]

private theorem product_div_totient {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k : ℝ) :
    (∏ p ∈ P, k / ((p : ℝ) - 1)) = k ^ P.card / ((blockModulus P).totient : ℝ) := by
  rw [prod_div_distrib, prod_const, block_totient_product hP, Nat.cast_prod]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hP p hp).one_lt.le, Nat.cast_one]

noncomputable def actualSecondMoment (Rows : Finset SieveRow) (w : ℕ) : ℝ :=
  ∑ h ∈ Rows.image rowModulus, (25 : ℝ) ^ smallFactorCount w h / h.totient

/-- The Euler envelope on the two sets of possible prime divisors. -/
theorem actual_secondMoment_le_euler {P : Finset ℕ} {w : ℕ} (Rows : Finset SieveRow)
    (hP : ∀ p ∈ P, p.Prime) (hRows : ∀ R ∈ Rows, rowSupported w R)
    (hSub : ∀ R ∈ Rows, R.1 ⊆ P ∧ R.2 ⊆ P) :
    actualSecondMoment Rows w ≤
      ((∏ p ∈ P with p ≤ w, (1 + 25 / ((p : ℝ) - 1))) *
        ∏ p ∈ P with ¬ p ≤ w, (1 + 1 / ((p : ℝ) - 1))) / (1050 : ℕ).totient := by
  let PA := P.filter (· ≤ w)
  let PT := P.filter (fun p => ¬ p ≤ w)
  let gA (p : ℕ) : ℝ := 25 / ((p : ℝ) - 1)
  let gT (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)
  let f (R : SieveRow) : ℝ := (∏ p ∈ R.1, gA p) * ∏ p ∈ R.2, gT p
  let W : ℝ := ((1050 : ℕ).totient : ℝ)
  have hPA : PA ⊆ P := filter_subset _ _
  have hPT : PT ⊆ P := filter_subset _ _
  have hAll : Rows ⊆ PA.powerset ×ˢ PT.powerset := by
    intro R hR
    refine mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr ?_⟩
    · exact fun p hp => mem_filter.mpr ⟨(hSub R hR).1 hp, ((hRows R hR).1 p hp).2.2⟩
    · exact fun p hp => mem_filter.mpr ⟨(hSub R hR).2 hp, not_le_of_gt ((hRows R hR).2 p hp).2.2⟩
  have hNonneg (R : SieveRow) (hR : R ∈ PA.powerset ×ˢ PT.powerset) : 0 ≤ f R := by
    obtain ⟨ha, ht⟩ := mem_product.mp hR
    have hDenom (p : ℕ) (hp : p ∈ P) : 0 ≤ (p : ℝ) - 1 := by
      exact sub_nonneg.mpr (by exact_mod_cast (hP p hp).one_lt.le)
    exact mul_nonneg
      (prod_nonneg fun p hp => div_nonneg (by norm_num) (hDenom p (hPA (mem_powerset.mp ha hp))))
      (prod_nonneg fun p hp => div_nonneg (by norm_num) (hDenom p (hPT (mem_powerset.mp ht hp))))
  calc
    _ = (1 / W) * ∑ R ∈ Rows, f R := by
      rw [actualSecondMoment, ← row_sum_consolidated Rows hRows, mul_sum]
      apply sum_congr rfl
      intro R hR
      have hExp := congrArg Finset.card (Chen39TripleBVCompression.small_row_recovered (hRows R hR))
      change smallFactorCount w (rowModulus R) = R.1.card at hExp
      have hPrimeA : ∀ p ∈ R.1, p.Prime := fun p hp => ((hRows R hR).1 p hp).1
      have hPrimeT : ∀ p ∈ R.2, p.Prime := fun p hp => ((hRows R hR).2 p hp).1
      dsimp only [f, gA, gT, W]
      rw [hExp, row_totient (hRows R hR), Nat.cast_mul, Nat.cast_mul, product_div_totient hPrimeA,
        product_div_totient hPrimeT, one_pow]
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    _ ≤ (1 / W) * ∑ R ∈ (PA.powerset ×ˢ PT.powerset), f R :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hAll fun R hR _ => hNonneg R hR)
        (one_div_nonneg.mpr (Nat.cast_nonneg _))
    _ = _ := by
      change (1 / W) * (∑ R ∈ (PA.powerset ×ˢ PT.powerset), f R) =
        ((∏ p ∈ PA, (1 + gA p)) * ∏ p ∈ PT, (1 + gT p)) / W
      rw [sum_product, Finset.prod_one_add, Finset.prod_one_add]
      simp_rw [f, ← mul_sum]
      rw [sum_mul]
      ring

private theorem local_euler_le_power {p : ℕ} (hp : p.Prime) :
    1 + 25 / ((p : ℝ) - 1) ≤ (1 + 1 / ((p : ℝ) - 1)) ^ 25 := by
  have hp' : 0 ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le)
  have hv : 0 ≤ 1 / ((p : ℝ) - 1) := one_div_nonneg.mpr hp'
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((p : ℝ) - 1) by linarith) 25
  simpa only [Nat.cast_ofNat, mul_one_div] using h

private theorem local_unit_le_power {p : ℕ} (hp : p.Prime) :
    1 + 1 / ((p : ℝ) - 1) ≤ (1 + 1 / ((p : ℝ) - 1)) ^ 25 := by
  have hp' : 0 ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le)
  have hV : 0 ≤ 1 / ((p : ℝ) - 1) := one_div_nonneg.mpr hp'
  have h := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 25) hV
  exact (show 1 + 1 / ((p : ℝ) - 1) ≤ 1 + 25 / ((p : ℝ) - 1) by
    simpa only [one_mul, mul_one_div] using add_le_add_right h 1).trans (local_euler_le_power hp)

private theorem euler_product_le_prime_product {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (w : ℕ) :
    (∏ p ∈ P with p ≤ w, (1 + 25 / ((p : ℝ) - 1))) *
        (∏ p ∈ P with ¬ p ≤ w, (1 + 1 / ((p : ℝ) - 1))) ≤ (primeProduct P) ^ 25 := by
  let H (p : ℕ) : ℝ := 1 + 1 / ((p : ℝ) - 1)
  have hDenom (p : ℕ) (hp : p ∈ P) : 0 ≤ (p : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast (hP p hp).one_lt.le)
  have hA := prod_le_prod₀ (s := P.filter (· ≤ w)) (g := fun p => H p ^ 25)
    (fun p hp => add_nonneg zero_le_one (div_nonneg (by norm_num) (hDenom p (mem_filter.mp hp).1)))
    (fun p hp => local_euler_le_power (hP p (mem_filter.mp hp).1))
  have hT := prod_le_prod₀ (s := P.filter (fun p => ¬ p ≤ w)) (g := fun p => H p ^ 25)
    (fun p hp => add_nonneg zero_le_one (one_div_nonneg.mpr (hDenom p (mem_filter.mp hp).1)))
    (fun p hp => local_unit_le_power (hP p (mem_filter.mp hp).1))
  calc
    _ ≤ (∏ p ∈ P with p ≤ w, H p ^ 25) * ∏ p ∈ P with ¬ p ≤ w, H p ^ 25 := by
      apply mul_le_mul hA hT
      · exact prod_nonneg (fun p hp => add_nonneg zero_le_one
          (one_div_nonneg.mpr (hDenom p (mem_filter.mp hp).1)))
      · exact prod_nonneg (fun p hp => pow_nonneg (add_nonneg zero_le_one
          (one_div_nonneg.mpr (hDenom p (mem_filter.mp hp).1))) 25)
    _ = _ := by
      rw [prod_filter_mul_prod_filter_not, prod_pow]
      rfl

theorem actual_secondMoment_le_prime_product {X w : ℕ} (Rows : Finset SieveRow)
    (hRows : ∀ R ∈ Rows, rowSupported w R)
    (hX : ∀ R ∈ Rows, (∀ p ∈ R.1, p ≤ X) ∧ (∀ p ∈ R.2, p ≤ X)) :
    actualSecondMoment Rows w ≤ (primeProduct X.primesLE) ^ 25 / (1050 : ℕ).totient := by
  have hP : ∀ p ∈ X.primesLE, p.Prime := fun _ hp => Nat.prime_of_mem_primesLE hp
  have hSub : ∀ R ∈ Rows, R.1 ⊆ X.primesLE ∧ R.2 ⊆ X.primesLE := by
    intro R hR
    exact ⟨fun p hp => Nat.mem_primesLE.mpr ⟨(hX R hR).1 p hp, ((hRows R hR).1 p hp).1⟩,
      fun p hp => Nat.mem_primesLE.mpr ⟨(hX R hR).2 p hp, ((hRows R hR).2 p hp).1⟩⟩
  exact (actual_secondMoment_le_euler Rows hP hRows hSub).trans
    (div_le_div_of_nonneg_right (euler_product_le_prime_product hP w) (Nat.cast_nonneg _))

theorem actual_secondMoment_log_power :
    ∃ C : ℝ, 0 < C ∧ ∀ X w : ℕ, ∀ Rows : Finset SieveRow,
      (∀ R ∈ Rows, rowSupported w R) →
      (∀ R ∈ Rows, (∀ p ∈ R.1, p ≤ X) ∧ (∀ p ∈ R.2, p ≤ X)) →
      actualSecondMoment Rows w ≤ C * (1 + Real.log ((X : ℝ) + 1)) ^ 25 := by
  obtain ⟨K, hK, hBand⟩ := prime_product_band
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hWheel : 0 < (((1050 : ℕ).totient : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by decide : (0 : ℕ) < 1050)
  refine ⟨K ^ 25 / (1050 : ℕ).totient, div_pos (pow_pos hK₀ _) hWheel, ?_⟩
  intro X w Rows hRows hX
  have hP : primeProduct X.primesLE ≤ K * (1 + Real.log ((X : ℝ) + 1)) := by
    simpa using hBand X 0 (Nat.zero_le X)
  have hp₀ : 0 ≤ primeProduct X.primesLE := by
    unfold primeProduct
    apply prod_nonneg
    intro p hp
    have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
    exact add_nonneg zero_le_one (one_div_nonneg.mpr (sub_nonneg.mpr hp'))
  calc
    _ ≤ (primeProduct X.primesLE) ^ 25 / (1050 : ℕ).totient :=
      actual_secondMoment_le_prime_product Rows hRows hX
    _ ≤ (K * (1 + Real.log ((X : ℝ) + 1))) ^ 25 / (1050 : ℕ).totient :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hp₀ hP _) hWheel.le
    _ = _ := by rw [mul_pow]; ring

theorem actual_secondMoment_eventually :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ (w : ℕ) (Rows : Finset SieveRow),
      (∀ R ∈ Rows, rowSupported w R) → (∀ R ∈ Rows, ∀ p ∈ R.1 ∪ R.2, p ≤ X) →
      actualSecondMoment Rows w ≤ C * Real.log (X : ℝ) ^ (25 : ℝ) := by
  obtain ⟨C, hC, hFull⟩ := actual_secondMoment_log_power
  refine ⟨C * (3 : ℝ) ^ (25 : ℕ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with X hX
  intro w Rows hRows hCut
  have h3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hPos : (0 : ℝ) < X := by linarith
  have hOne : 1 ≤ Real.log (X : ℝ) :=
    (Real.le_log_iff_exp_le hPos).mpr (Real.exp_one_lt_three.le.trans h3)
  have hSq : (X : ℝ) + 1 ≤ (X : ℝ) ^ 2 := by
    have h := mul_nonneg (show 0 ≤ (X : ℝ) - 2 by linarith) (show 0 ≤ (X : ℝ) + 1 by linarith)
    nlinarith only [h]
  have hLog : Real.log ((X : ℝ) + 1) ≤ 2 * Real.log (X : ℝ) := by
    have hh := Real.log_le_log (show 0 < (X : ℝ) + 1 by linarith) hSq
    norm_num only [Real.log_pow, Nat.cast_ofNat] at hh
    exact hh
  have hBase : 0 ≤ 1 + Real.log ((X : ℝ) + 1) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hScale : 1 + Real.log ((X : ℝ) + 1) ≤ 3 * Real.log (X : ℝ) := by linarith
  have hCut' (R : SieveRow) (hR : R ∈ Rows) : (∀ p ∈ R.1, p ≤ X) ∧ (∀ p ∈ R.2, p ≤ X) :=
    ⟨fun p hp => hCut R hR p (mem_union_left _ hp), fun p hp => hCut R hR p (mem_union_right _ hp)⟩
  rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ C * (1 + Real.log ((X : ℝ) + 1)) ^ 25 := hFull X w Rows hRows hCut'
    _ ≤ C * (3 * Real.log (X : ℝ)) ^ 25 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hBase hScale _) hC.le
    _ = _ := by rw [mul_pow, mul_assoc]

#print axioms pointMultiplicity_le_two
#print axioms windowMass_eq_sum_multiplicity
#print axioms modClass_card_le
#print axioms windowMass_ap_le_four_div_totient
#print axioms abs_switchError_le_two_div_totient
#print axioms actual_secondMoment_le_euler
#print axioms actual_secondMoment_le_prime_product
#print axioms actual_secondMoment_log_power
#print axioms actual_secondMoment_eventually

end Chen39TripleBVSecondMoment
