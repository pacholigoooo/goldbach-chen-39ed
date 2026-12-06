import Chen39FilteredHyperbola

namespace Chen39TrueMassGap

open ArithmeticFunction Finset Sol39Chen Chen39HyperbolaWeights
open private Chen39HyperbolaWeights.small_factor_if_two Chen39HyperbolaWeights.primeLog_nonneg
  Chen39HyperbolaWeights.chenLog_nonneg from Chen39HyperbolaWeights
open scoped Classical
noncomputable section

private theorem prime_value {p : ℕ} (hp : p.Prime) : primeLog p=Real.log p := by
  simp [primeLog,hp,vonMangoldt_apply_prime hp]

private theorem log_two_le {p : ℕ} (hp : p.Prime) : Real.log 2 ≤ Real.log p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)

theorem hyperbola_min {t : ℕ} (ht : 1 < t) (hc : t.primeFactorsList.length ≤ 2) :
    (Real.log 2/2)*Real.log t ≤ hyperbola primeLog t := by
  have h₂ : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  by_cases hp : t.Prime
  · apply le_trans _ (le_add_of_nonneg_right
      (sum_nonneg (fun a (_ : a ∈ smallFactors t) => mul_nonneg vonMangoldt_nonneg
        (Chen39HyperbolaWeights.primeLog_nonneg (t/a)))))
    rw [prime_value hp]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₂,log_two_le hp]) (Real.log_natCast_nonneg t)
  obtain ⟨a,ha,hb⟩ := Chen39HyperbolaWeights.small_factor_if_two ht hp hc
  obtain ⟨hd,ha',hab⟩ := mem_filter.mp ha
  have hm := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hlog : Real.log t=Real.log a+Real.log (t/a:ℕ) := calc
    _ = Real.log ((a:ℝ)*((t/a:ℕ):ℝ)) := congrArg Real.log (by exact_mod_cast hm.symm)
    _ = _ := Real.log_mul (Nat.cast_ne_zero.mpr ha'.ne_zero) (Nat.cast_ne_zero.mpr hb.ne_zero)
  have hl := Real.log_le_log (Nat.cast_pos.mpr ha'.pos) (Nat.cast_le.mpr hab : (a:ℝ) ≤ (t/a:ℕ))
  have hterm : (Real.log 2/2)*Real.log t ≤ vonMangoldt a*primeLog (t/a) := by
    rw [vonMangoldt_apply_prime ha',prime_value hb]
    calc _ ≤ (Real.log 2/2)*(2*Real.log (t/a:ℕ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlog,hl]) (by positivity)
         _ = Real.log 2*Real.log (t/a:ℕ) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (log_two_le ha') (Real.log_natCast_nonneg _)
  exact (hterm.trans (single_le_sum (f:=fun a => vonMangoldt a*primeLog (t/a))
    (fun a (_ : a ∈ smallFactors t) =>
      mul_nonneg (vonMangoldt_nonneg (n:=a)) (Chen39HyperbolaWeights.primeLog_nonneg (t/a))) ha)).trans
    (le_add_of_nonneg_left (mul_nonneg (Chen39HyperbolaWeights.primeLog_nonneg t)
      (Real.log_natCast_nonneg _)))

theorem chen_min {t : ℕ} (ht : ChenPrime t) :
    (Real.log 2/2)*Real.log t^2 ≤ chenLog primeLog t := by
  have hl : Real.log t ≤ Real.log (t+2:ℕ) :=
    Real.log_le_log (Nat.cast_pos.mpr ht.1.pos) (by exact_mod_cast (show t≤t+2 by omega))
  rw [chenLog,prime_value ht.1]
  calc _ = Real.log t*((Real.log 2/2)*Real.log t) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left
         ((mul_le_mul_of_nonneg_left hl (by positivity)).trans (hyperbola_min (by omega) ht.2))
         (Real.log_natCast_nonneg t)

private theorem chen_constant {t : ℕ} (ht : ChenPrime t) :
    (Real.log 2)^3/2 ≤ chenLog primeLog t := calc
  _ = (Real.log 2/2)*(Real.log 2)^2 := by ring
  _ ≤ (Real.log 2/2)*Real.log t^2 := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (log_two_le ht.1) 2) (by positivity)
  _ ≤ _ := chen_min ht

def gap (n : ℕ) : ℝ := Real.log 2^7/8 * Real.log ((n:ℝ)/2)^2

theorem gap_of_representation {n : ℕ} (h : HasRepresentation n) :
    gap n ≤ tripleMass primeLog n := by
  obtain ⟨p,hpN,hp,hq,h6⟩ := h
  let q := n-p
  have hp₀ := hp.1.two_le
  have hq₀ : 2≤q := hq.1.two_le
  have hn := mem_range.mp hpN
  have hrel : p+q=n := by dsimp [q]; omega
  have hqr : q ∈ Ioo 0 n := mem_Ioo.mpr ⟨by omega,by omega⟩
  have hq' : ChenPrime q := hq
  have h6' : ChenPrime (q+6) := h6
  let A := Real.log 2^3/2
  let B := (Real.log 2/2)*Real.log ((n:ℝ)/2)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB' : 1≤(n:ℝ)/2 := by
    have hn' : (4:ℝ)≤n := by exact_mod_cast (show 4≤n by omega)
    linarith
  have hc {t : ℕ} (hC : ChenPrime t) (hbig : n≤2*t) : B ≤ chenLog primeLog t := by
    have htd : (n:ℝ)/2 ≤ t := by exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : n≤t*2))
    have hlog := Real.log_le_log (zero_lt_one.trans_le hB') htd
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hB') hlog 2)
      (by positivity)).trans (chen_min hC)
  have hlow : gap n ≤ chenLog primeLog p*chenLog primeLog q*chenLog primeLog (q+6) := by
    by_cases hle : q ≤ p
    · calc _ = B*A*A := by dsimp [gap,A,B]; ring
           _ ≤ _ := mul_le_mul (mul_le_mul (hc hp (by omega)) (chen_constant hq') hA
               (hB.trans (hc hp (by omega)))) (chen_constant h6') hA
               (mul_nonneg (hB.trans (hc hp (by omega))) (hA.trans (chen_constant hq')))
    · calc _ = A*B*A := by dsimp [gap,A,B]; ring
           _ ≤ _ := mul_le_mul (mul_le_mul (chen_constant hp) (hc hq' (by omega)) hB
               (hA.trans (chen_constant hp))) (chen_constant h6') hA
               (mul_nonneg (hA.trans (chen_constant hp)) (hB.trans (hc hq' (by omega))))
  have hsingle := single_le_sum (s:=Ioo 0 n) (f:=fun z =>
    chenLog primeLog (n-z)*chenLog primeLog z*chenLog primeLog (z+6))
    (fun z _ => mul_nonneg (mul_nonneg
      (Chen39HyperbolaWeights.chenLog_nonneg Chen39HyperbolaWeights.primeLog_nonneg (n-z))
      (Chen39HyperbolaWeights.chenLog_nonneg Chen39HyperbolaWeights.primeLog_nonneg z))
      (Chen39HyperbolaWeights.chenLog_nonneg Chen39HyperbolaWeights.primeLog_nonneg (z+6))) hqr
  rw [show n-q=p by omega] at hsingle
  exact hlow.trans hsingle

theorem representation_iff_gap {n : ℕ} (hn : 4 ≤ n) :
    HasRepresentation n ↔ gap n ≤ tripleMass primeLog n := by
  refine ⟨gap_of_representation,fun h => (exact_triple_pos_iff n).mp ((show 0<gap n from ?_).trans_le h)⟩
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  have hl := Real.log_pos (show 1<(n:ℝ)/2 by linarith)
  dsimp [gap]
  positivity

#print axioms chen_min
#print axioms representation_iff_gap

end
end Chen39TrueMassGap
