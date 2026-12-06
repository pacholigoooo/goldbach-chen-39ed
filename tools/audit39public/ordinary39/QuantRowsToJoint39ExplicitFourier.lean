import QuantRowsToJoint39Auxiliary

/-! Explicit witness versions of ten Goldbach project proofs, adapted from Apache-2.0 source revision de423746b17cfa099340988b7f9f45a04039cdf6. Each statement uses the exponent provided by the original mathematical proof. -/

namespace ChenSquareSample.SieveFourier

open Finset Filter OAI.Problem337 RosserPacking
open scoped Classical Topology
open private ChenSquareSample.SieveFourier.rational_arc_split
  ChenSquareSample.SieveFourier.shifted_small
  ChenSquareSample.SieveFourier.prime_transfer_triangle
  ChenSquareSample.SieveFourier.absorb_power_sum from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxHeartbeats 4000000 in
theorem remove_presieved_logprime_explicit39 {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ≤1/32) :
    let κ : ℝ := ρ / 8388608 / 4; 0<κ ∧ κ<1 ∧ ∀ᶠ N : ℕ in atTop,∀ (H D Y : ℕ) (v w : ℕ → ℂ) (θ : ℝ),
      0<H → 0<D → N≤Y → Y≤2*N →
      ((H*D:ℕ):ℝ)≤(N:ℝ)^(1/2-2*ρ) → (H:ℝ)≤(N:ℝ)^(1/3-2*ρ) →
      (∀ e ∈ Icc 1 H,‖v e‖≤1) → (∀ d ∈ Icc 1 D,‖w d‖≤1) → FactorableSum D w ((N:ℝ)^κ) →
      (∀ e ∈ shiftModuli H v,∀ d ∈ shiftModuli D w,e.Coprime d) →
      (∀ d ∈ shiftModuli D w,∀ p : ℕ,p.Prime → p∣d → 2*((2*N:ℕ):ℝ)^ρ<(p:ℝ)) →
      ‖∑ n ∈ Ioc N Y,RealPhase.phase (θ*n)*(logPrime n:ℂ)*shiftedMultiplier H v n*
        (shiftedMultiplier D w n-sieveMean D w)‖≤(N:ℝ)^(1-κ) := by
  classical
  let σ := ρ/8388608
  have hσ : 0<σ := div_pos hρ (by norm_num)
  refine ⟨by positivity,by linarith only [hρ'],?_⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (shifted_presieve_minor hσ)
  have grow (e : ℝ) (he : 0<e) := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [shifted_presieve_major hρ hρ',presieve_proper_powers,ChenSquareSample.SieveFourier.shifted_small (show 0<σ/4 by positivity),
    eventually_ge_atTop (max 8 J),(grow (ρ/128) (by positivity)).eventually_ge_atTop (2*Real.pi),
    (grow (σ/4) (by positivity)).eventually_ge_atTop 16] with N hmajor hpp hsmall hN hpi hbig
  intro H D Y v w θ hH hD hNY hY hDD hHH hv hw hfac hc hrough
  let X := 2*N
  let x : ℝ := N
  let Z : ℝ := ((4*X:ℕ):ℝ)
  let T := Z^σ
  let A := Z^(ρ/256)
  change 2*Real.pi≤x^(ρ/128) at hpi
  change 16≤x^(σ/4) at hbig
  have hx₈ : 8≤x := by dsimp only [x]; exact_mod_cast (show 8≤N by omega)
  have hx₁ : 1≤x := by linarith only [hx₈]
  have hx := zero_lt_one.trans_le hx₁
  have hNZ : N≤X := by dsimp [X]; omega
  have hxX : x≤(X:ℝ) := Nat.cast_le.mpr hNZ
  have hZ : Z=8*x := by dsimp [Z,X,x]; push_cast; ring
  have hz : 0<Z := by rw [hZ]; positivity
  have hxZ : x≤Z := by rw [hZ]; linarith only [hx]
  have hz₂ : Z≤x^2 := by rw [hZ]; nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx₈)]
  have ht : 0<T := Real.rpow_pos_of_pos hz _
  have hT₁ : 1≤T := Real.one_le_rpow (hx₁.trans hxZ) hσ.le
  have hA : 0<A := Real.rpow_pos_of_pos hz _
  have heA : T^32768=A := by
    dsimp only [T,A]; rw [←Real.rpow_mul_natCast hz.le]; apply congrArg (fun e : ℝ => Z^e)
    dsimp only [σ]; push_cast; ring
  have ha : A≤x^(ρ/128) := by
    apply (Real.rpow_le_rpow hz.le hz₂ (by positivity : 0≤ρ/256)).trans_eq
    rw [←Real.rpow_natCast_mul hx.le]; apply congrArg (fun e : ℝ => x^e); push_cast; ring
  have hAX : A≤X := ha.trans (((Real.rpow_le_rpow_of_exponent_le hx₁
    (show ρ/128≤1 by linarith only [hρ'])).trans_eq (Real.rpow_one x)).trans hxX)
  have hθ : (2*Real.pi)*A≤x^(ρ/64) := by
    apply (mul_le_mul hpi ha hA.le (Real.rpow_nonneg hx.le _)).trans_eq
    rw [←Real.rpow_add hx]; apply congrArg (fun e : ℝ => x^e); ring
  have hAD : A*((H*D:ℕ):ℝ)≤x^(1/2-ρ) := by
    apply (mul_le_mul ha hDD (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)).trans
    rw [←Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ])
  have hDA : ((H*D:ℕ):ℝ)^2*A^8≤X := by
    apply le_trans _ hxX
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hDD 2)
      (pow_le_pow_left₀ hA.le ha 8) (by positivity) (by positivity)).trans
    rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith only [hρ])).trans_eq (Real.rpow_one x)
  have hHA : (H:ℝ)^3*A^8≤N := by
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hHH 3)
      (pow_le_pow_left₀ hA.le ha 8) (by positivity) (by positivity)).trans
    rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith only [hρ])).trans_eq (Real.rpow_one x)
  have hHDN : H*D≤N := Nat.cast_le.mp ((hDD.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1/2-2*ρ≤1 by linarith only [hρ]))).trans_eq (Real.rpow_one _))
  have hDN := (Nat.le_mul_of_pos_left D hH).trans hHDN
  have hHN := (Nat.le_mul_of_pos_right H hD).trans hHDN
  have hmean := (hsmall D w hDN hw).2
  obtain ⟨a,r,hr,hcop,happ,hRU,hm|hm⟩ := ChenSquareSample.SieveFourier.rational_arc_split θ X A hA hAX
  · have hminor := hJ X ((le_max_right _ _).trans (hN.trans hNZ)) θ a r H D N Y v w (x^(σ/4)) hr hH hD hcop happ
      (by change T^32768≤_; rwa [heA]) (by change (r:ℝ)*T^32768≤_; rwa [heA])
      (by change ((H*D:ℕ):ℝ)^2*(T^32768)^8≤_; rwa [heA]) (by change (H:ℝ)^3*(T^32768)^8≤_; rwa [heA])
      hNY hY (fun i hi => (hv i hi).trans hT₁) hfac hc
    have hxt : x^σ≤T := Real.rpow_le_rpow hx.le hxZ hσ.le
    have hcost : (x^(σ/4)+‖sieveMean D w‖)*(Z/T)≤x^(1-σ/2) := by
      calc
        _ ≤ (2*x^(σ/4))*(Z/T) := mul_le_mul_of_nonneg_right (by linarith only [hmean]) (div_nonneg hz.le ht.le)
        _ = 16*x^(σ/4)*x/T := by rw [hZ]; ring
        _ ≤ x^(σ/4)*x^(σ/4)*x/T := by gcongr
        _ ≤ x^(σ/4)*x^(σ/4)*x/x^σ := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hxt
        _ = (x^(σ/4+σ/4)*x^(1:ℝ))/x^σ := by rw [Real.rpow_add hx,Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add hx,←Real.rpow_sub hx]; apply congrArg (fun e : ℝ => x^e); ring
    have pm := hpp H D Y 1 v w θ (by decide) (by omega) hHN hDN hY hv hw
    have one (n : ℕ) : (if n.Coprime 1 then (ArithmeticFunction.vonMangoldt n:ℂ) else 0)=(ArithmeticFunction.vonMangoldt n:ℂ) := ite_eq_left (Nat.coprime_one_right n)
    have hm' := hminor.trans hcost
    have ht' := ChenSquareSample.SieveFourier.prime_transfer_triangle (Ioc N Y) (fun n => RealPhase.phase (θ*n))
      (fun n => (ArithmeticFunction.vonMangoldt n:ℂ)) (fun n => (logPrime n:ℂ)) (shiftedMultiplier H v)
      (fun n => shiftedMultiplier D w n-sieveMean D w) (x^(1-σ/2)) (x^(3/4:ℝ))
      (by simpa only [mul_assoc] using hm') (by simpa only [one] using pm)
    apply ht'.trans
    have he : 2*(σ/4)=σ/2 := by ring
    have ht₀ : (3/4:ℝ)≤1-2*(σ/4) := by dsimp only [σ]; linarith only [hρ']
    simpa only [he] using ChenSquareSample.SieveFourier.absorb_power_sum (x:=x) (k:=σ/4) hx₁ ((by norm_num : (2:ℝ)≤16).trans hbig) ht₀
  · have hq : ((r*H*D:ℕ):ℝ)≤x^(1/2-ρ) := by
      rw [Nat.mul_assoc,Nat.cast_mul r]
      exact (mul_le_mul_of_nonneg_right hm.1 (Nat.cast_nonneg _)).trans hAD
    apply (hmajor H D Y r (r*H*D) v w a θ hH hD hNY hY hr
      (hm.1.trans (ha.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ] : ρ/128≤ρ/64))))
      ((mul_le_mul_of_nonneg_right hxX (by positivity)).trans (hm.2.trans hθ)) le_rfl hq hv hw hc hrough).trans
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ])

end ChenSquareSample.SieveFourier

namespace ChenSquareSample.ChenSieve

open Filter Finset RosserPacking SieveFourier MathlibNt.SieveTheory.LinearSieve OAI.Problem337
open scoped Classical Topology
open private ChenSquareSample.ChenSieve.shifted_eq
  ChenSquareSample.ChenSieve.rosser_support
  ChenSquareSample.ChenSieve.rosser_norm
  ChenSquareSample.ChenSieve.prime_sum_two_shifts from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxHeartbeats 4000000 in
theorem remove_presieved_rosser_explicit39 (L : ℕ) {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ≤1/32) :
    let κ : ℝ := ρ / 8388608 / 4; 0<κ ∧ κ<1 ∧ ∀ᶠ N : ℕ in atTop,∀ (H P D Y : ℕ) (upper : Bool) (v : ℕ → ℝ) (x : ℝ),
      Squarefree P → (2:ℕ).Coprime P → 0<H → 2≤D → N≤Y → Y≤2*N →
      ((H*D:ℕ):ℝ)≤(N:ℝ)^(1/2-3*ρ) → (H:ℝ)≤(N:ℝ)^(1/3-2*ρ) →
      (∀ p ∈ P.primeFactors,p<D ∧ 2*((2*N:ℕ):ℝ)^ρ<(p:ℝ)) →
      (upper=false → ∀ p ∈ P.primeFactors,p^2≤D) →
      (∀ d ∈ P.divisors,d<D → d.primeFactors.card≤L) →
      (∀ e ∈ Icc 1 H,|v e|≤1) → (∀ e ∈ Icc 1 H,v e≠0 → e.Coprime P) →
      ‖primeSum (Ioc N Y) (fun n => logPrime n*(realShift D (rosser upper P D) n-
        divisorMean P (rosser upper P D))*realShift H v n) x‖≤(N:ℝ)^(1-κ) := by
  let κ : ℝ := ρ / 8388608 / 4
  obtain ⟨hκ,hκ₁,hh⟩ := remove_presieved_logprime_explicit39 hρ hρ'
  have hpower := ((tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop ((2^(L+2):ℕ):ℝ)
  refine ⟨hκ,hκ₁,?_⟩
  filter_upwards [hh,factorable_rosser L hκ,hpower,eventually_ge_atTop (1:ℕ)] with N hrem hfac hpower hN
  intro H P D Y upper v x hP hodd hH hD hNY hY hlev hHlev hp hf hlen hv hc
  let E := D*2^(L+2)
  let w := rosser upper P D
  have hDE : D≤E := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  have hx₁ : (1:ℝ)≤N := Nat.cast_le.mpr hN
  have hx : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hDN : D≤N := (Nat.le_mul_of_pos_left D hH).trans (Nat.cast_le.mp ((hlev.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1/2-3*ρ≤1 by linarith only [hρ]))).trans_eq (Real.rpow_one _)))
  have hs (d : ℕ) (hd : w d≠0) : d∈P.divisors ∧ d<D := ChenSquareSample.ChenSieve.rosser_support upper hd
  have hs' (d : ℕ) (hd : w d≠0) : d∈P.divisors ∧ d<E := ⟨(hs d hd).1,(hs d hd).2.trans_le hDE⟩
  have hEL : ((H*E:ℕ):ℝ)≤(N:ℝ)^(1/2-2*ρ) := by
    calc
      _ = ((H*D:ℕ):ℝ)*((2^(L+2):ℕ):ℝ) := by dsimp only [E]; rw [←Nat.cast_mul,Nat.mul_assoc]
      _ ≤ (N:ℝ)^(1/2-3*ρ)*(N:ℝ)^ρ := mul_le_mul hlev hpower (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [←Real.rpow_add hx]; apply congrArg (fun e : ℝ => (N:ℝ)^e); ring
  have nd {B : ℕ} {f : ℕ → ℝ} {d : ℕ} (hd : d∈shiftModuli B (fun d => (f d:ℂ))) :
      d∈Icc 1 B ∧ f d≠0 := ⟨(mem_filter.mp (mem_filter.mp hd).1).1,fun he => (mem_filter.mp hd).2 (by simp [he])⟩
  have h := hrem H E Y (fun d => (v d:ℂ)) (fun d => (w d:ℂ)) (-x) hH ((show 0<D by omega).trans_le hDE) hNY hY hEL hHlev
    (fun e he => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hv e he) (fun d _ => ChenSquareSample.ChenSieve.rosser_norm upper P D d)
    (hfac P D upper hP hD hDN (fun p h => (hp p h).1.le.trans hDN) hf hlen)
    (fun e he d hd => (hc e (nd he).1 (nd he).2).coprime_dvd_right (Nat.mem_divisors.mp (hs d (nd hd).2).1).1)
    (fun d hd p hpr hpd => (hp p (Nat.mem_primeFactors.mpr ⟨hpr,hpd.trans
      (Nat.mem_divisors.mp (hs d (nd hd).2).1).1,hP.ne_zero⟩)).2)
  rw [←ChenSquareSample.ChenSieve.prime_sum_two_shifts] at h
  have hmean := real_mean_eq hodd w hs'
  have hshift (n : ℕ) : realShift E w n=realShift D w n := by
    rw [ChenSquareSample.ChenSieve.shifted_eq (Nat.pos_of_ne_zero hP.ne_zero) hodd w hs',ChenSquareSample.ChenSieve.shifted_eq (Nat.pos_of_ne_zero hP.ne_zero) hodd w hs]
  simpa only [hshift,hmean,w] using h

end ChenSquareSample.ChenSieve

namespace ChenSquareSample.SieveFourier

open Finset Filter OAI.Problem337 RosserPacking
open scoped Classical Topology
open private ChenSquareSample.SieveFourier.rational_arc_split
  ChenSquareSample.SieveFourier.shifted_small from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxHeartbeats 4000000 in
theorem remove_presieved_switch_explicit39 {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ≤1/32) :
    let κ : ℝ := ρ / 8388608 / 4; 0<κ ∧ κ<1 ∧ ∀ᶠ N : ℕ in atTop,∀ (H D Y B z y : ℕ) (first : ℕ → Prop) (v w : ℕ → ℂ) (θ : ℝ),
      0<H → 0<D → N≤Y → Y≤2*N →
      ((H*D:ℕ):ℝ)≤(N:ℝ)^(1/2-2*ρ) → (H:ℝ)≤(N:ℝ)^(1/32:ℝ) → ((2*N:ℕ):ℝ)^(1/16:ℝ)≤z →
      (∀ e ∈ Icc 1 H,‖v e‖≤1) → (∀ d ∈ Icc 1 D,‖w d‖≤1) → FactorableSum D w ((N:ℝ)^κ) →
      (∀ e ∈ shiftModuli H v,∀ d ∈ shiftModuli D w,e.Coprime d) →
      (∀ d ∈ shiftModuli D w,∀ p : ℕ,p.Prime → p∣d → 2*((2*N:ℕ):ℝ)^ρ<(p:ℝ)) →
      ‖∑ n ∈ Ioc N Y,RealPhase.phase (θ*n)*(switchCount B z y n first:ℂ)*switchMultiplier H v n*
        (switchMultiplier D w n-sieveMean D w)‖≤(N:ℝ)^(1-κ) := by
  classical
  let σ := ρ/8388608
  have hσ : 0<σ := div_pos hρ (by norm_num)
  refine ⟨by positivity,by linarith only [hρ'],?_⟩
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (switch_presieve_minor hσ)
  have grow (e : ℝ) (he : 0<e) := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [switch_presieve_major hρ hρ',ChenSquareSample.SieveFourier.shifted_small (show 0<σ/4 by positivity),
    eventually_ge_atTop (max 8 J),(grow (ρ/128) (by positivity)).eventually_ge_atTop (2*Real.pi),
    (grow (σ/4) (by positivity)).eventually_ge_atTop 16,(grow (1/64) (by norm_num)).eventually_ge_atTop 64] with N hmajor hsmall hN hpi hbig h64
  intro H D Y B z y first v w θ hH hD hNY hY hDD hHH hzcut hv hw hfac hc hrough
  let X := 2*N
  let x : ℝ := N
  let Z : ℝ := ((4*X:ℕ):ℝ)
  let T := Z^σ
  let A := Z^(ρ/256)
  change 2*Real.pi≤x^(ρ/128) at hpi
  change 16≤x^(σ/4) at hbig
  have hx₈ : 8≤x := by dsimp only [x]; exact_mod_cast (show 8≤N by omega)
  have hx₁ : 1≤x := by linarith only [hx₈]
  have hx := zero_lt_one.trans_le hx₁
  have hNZ : N≤X := by dsimp [X]; omega
  have hxX : x≤(X:ℝ) := Nat.cast_le.mpr hNZ
  have hZ : Z=8*x := by dsimp [Z,X,x]; push_cast; ring
  have hz : 0<Z := by rw [hZ]; positivity
  have hxZ : x≤Z := by rw [hZ]; linarith only [hx]
  have hz₂ : Z≤x^2 := by rw [hZ]; nlinarith only [mul_nonneg hx.le (sub_nonneg.mpr hx₈)]
  have ht : 0<T := Real.rpow_pos_of_pos hz _
  have hT₁ : 1≤T := Real.one_le_rpow (hx₁.trans hxZ) hσ.le
  have hA : 0<A := Real.rpow_pos_of_pos hz _
  have heA : T^32768=A := by
    dsimp only [T,A]; rw [←Real.rpow_mul_natCast hz.le]; apply congrArg (fun e : ℝ => Z^e)
    dsimp only [σ]; push_cast; ring
  have ha : A≤x^(ρ/128) := by
    apply (Real.rpow_le_rpow hz.le hz₂ (by positivity : 0≤ρ/256)).trans_eq
    rw [←Real.rpow_natCast_mul hx.le]; apply congrArg (fun e : ℝ => x^e); push_cast; ring
  have hAX : A≤X := ha.trans (((Real.rpow_le_rpow_of_exponent_le hx₁
    (show ρ/128≤1 by linarith only [hρ'])).trans_eq (Real.rpow_one x)).trans hxX)
  have hθ : (2*Real.pi)*A≤x^(ρ/64) := by
    apply (mul_le_mul hpi ha hA.le (Real.rpow_nonneg hx.le _)).trans_eq
    rw [←Real.rpow_add hx]; apply congrArg (fun e : ℝ => x^e); ring
  have hAD : A*((H*D:ℕ):ℝ)≤x^(1/2-ρ) := by
    apply (mul_le_mul ha hDD (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)).trans
    rw [←Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ])
  have hDA : ((H*D:ℕ):ℝ)^2*A^8≤X := by
    apply le_trans _ hxX
    apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hDD 2)
      (pow_le_pow_left₀ hA.le ha 8) (by positivity) (by positivity)).trans
    rw [←Real.rpow_mul_natCast hx.le,←Real.rpow_mul_natCast hx.le,←Real.rpow_add hx]
    exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by push_cast; linarith only [hρ])).trans_eq (Real.rpow_one x)
  have hlz : x^(1/16:ℝ)≤z :=
    (Real.rpow_le_rpow hx.le hxX (by norm_num : (0:ℝ)≤1/16)).trans hzcut
  have hAH : 64*A*(H:ℝ)≤z := by
    change 64≤x^(1/64:ℝ) at h64
    calc
      _ ≤ (x^(1/64:ℝ)*x^(ρ/128))*x^(1/32:ℝ) :=
        mul_le_mul (mul_le_mul h64 ha hA.le (Real.rpow_nonneg hx.le _)) hHH (Nat.cast_nonneg _) (by positivity)
      _ = x^(1/64+ρ/128+1/32) := by rw [Real.rpow_add hx,Real.rpow_add hx]
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ'] : 1/64+ρ/128+1/32≤1/16)).trans hlz
  have hHDN : H*D≤N := Nat.cast_le.mp ((hDD.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1/2-2*ρ≤1 by linarith only [hρ]))).trans_eq (Real.rpow_one _))
  have hDN := (Nat.le_mul_of_pos_left D hH).trans hHDN
  have hHN := (Nat.le_mul_of_pos_right H hD).trans hHDN
  have hmean := (hsmall D w hDN hw).2
  obtain ⟨a,r,hr,hcop,happ,hRU,hm|hm⟩ := ChenSquareSample.SieveFourier.rational_arc_split θ X A hA hAX
  · have hminor := hJ X ((le_max_right _ _).trans (hN.trans hNZ)) θ a r H D N Y B z y first v w (x^(σ/4)) hr hH hD hcop happ
      (by change T^32768≤_; rwa [heA]) (by change (r:ℝ)*T^32768≤_; rwa [heA])
      (by change 64*(T^32768)*(H:ℝ)≤_; rwa [heA]) (by change ((H*D:ℕ):ℝ)^2*(T^32768)^8≤_; rwa [heA])
      hNY hY hv hfac hc
    have hxt : x^σ≤T := Real.rpow_le_rpow hx.le hxZ hσ.le
    have hcost : (x^(σ/4)+‖sieveMean D w‖)*(Z/T)≤x^(1-σ/2) := by
      calc
        _ ≤ (2*x^(σ/4))*(Z/T) := mul_le_mul_of_nonneg_right (by linarith only [hmean]) (div_nonneg hz.le ht.le)
        _ = 16*x^(σ/4)*x/T := by rw [hZ]; ring
        _ ≤ x^(σ/4)*x^(σ/4)*x/T := by gcongr
        _ ≤ x^(σ/4)*x^(σ/4)*x/x^σ := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hx _) hxt
        _ = (x^(σ/4+σ/4)*x^(1:ℝ))/x^σ := by rw [Real.rpow_add hx,Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add hx,←Real.rpow_sub hx]; apply congrArg (fun e : ℝ => x^e); ring
    exact (hminor.trans hcost).trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by change 1 - σ / 2 ≤ 1 - σ / 4; linarith only [hσ]))
  · have hq : ((r*H*D:ℕ):ℝ)≤x^(1/2-ρ) := by
      rw [Nat.mul_assoc,Nat.cast_mul r]
      exact (mul_le_mul_of_nonneg_right hm.1 (Nat.cast_nonneg _)).trans hAD
    have hrz : r≤z := Nat.cast_le.mp (hm.1.trans (ha.trans ((Real.rpow_le_rpow_of_exponent_le hx₁
      (by linarith only [hρ'] : ρ/128≤1/16)).trans hlz)))
    apply (hmajor H D Y r (r*H*D) B z y first v w a θ hD hNY hY hr hrz hzcut
      (hm.1.trans (ha.trans (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ] : ρ/128≤ρ/64))))
      ((mul_le_mul_of_nonneg_right hxX (by positivity)).trans (hm.2.trans hθ)) le_rfl hq hv hw hc hrough).trans
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hρ])

end ChenSquareSample.SieveFourier

namespace ChenSquareSample.ChenSieve

open Filter Finset RosserPacking SieveFourier MathlibNt.SieveTheory.LinearSieve OAI.Problem337
open scoped Classical Topology
open private ChenSquareSample.ChenSieve.rosser_support
  ChenSquareSample.ChenSieve.rosser_norm
  ChenSquareSample.ChenSieve.switch_level_eq
  ChenSquareSample.ChenSieve.switch_sum_two_sieves from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxHeartbeats 4000000 in
theorem remove_switched_rosser_explicit39 (L : ℕ) {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ≤1/32) :
    let κ : ℝ := ρ / 8388608 / 4; 0<κ ∧ κ<1 ∧ ∀ᶠ N : ℕ in atTop,∀ (H P D Y B z y : ℕ) (first : ℕ → Prop) (upper : Bool) (v : ℕ → ℝ) (x : ℝ),
      Squarefree P → (2:ℕ).Coprime P → 0<H → 2≤D → N≤Y → Y≤2*N →
      ((H*D:ℕ):ℝ)≤(N:ℝ)^(1/2-3*ρ) → (H:ℝ)≤(N:ℝ)^(1/32:ℝ) → ((2*N:ℕ):ℝ)^(1/16:ℝ)≤z →
      (∀ p ∈ P.primeFactors,p<D ∧ 2*((2*N:ℕ):ℝ)^ρ<(p:ℝ)) →
      (upper=false → ∀ p ∈ P.primeFactors,p^2≤D) →
      (∀ d ∈ P.divisors,d<D → d.primeFactors.card≤L) →
      (∀ e ∈ Icc 1 H,|v e|≤1) → (∀ e ∈ Icc 1 H,v e≠0 → e.Coprime P) →
      ‖primeSum (Ioc N Y) (fun n => (switchCount B z y n first:ℝ)*(realSwitch D (rosser upper P D) n-
        divisorMean P (rosser upper P D))*realSwitch H v n) x‖≤(N:ℝ)^(1-κ) := by
  let κ : ℝ := ρ / 8388608 / 4
  obtain ⟨hκ,hκ₁,hh⟩ := remove_presieved_switch_explicit39 hρ hρ'
  have hpower := ((tendsto_rpow_atTop hρ).comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop ((2^(L+2):ℕ):ℝ)
  refine ⟨hκ,hκ₁,?_⟩
  filter_upwards [hh,factorable_rosser L hκ,hpower,eventually_ge_atTop (1:ℕ)] with N hrem hfac hpower hN
  intro H P D Y B z y first upper v x hP hodd hH hD hNY hY hlev hHlev hzcut hp hf hlen hv hc
  let E := D*2^(L+2)
  let w := rosser upper P D
  have hDE : D≤E := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  have hx₁ : (1:ℝ)≤N := Nat.cast_le.mpr hN
  have hx : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hDN : D≤N := (Nat.le_mul_of_pos_left D hH).trans (Nat.cast_le.mp ((hlev.trans (Real.rpow_le_rpow_of_exponent_le hx₁
    (show 1/2-3*ρ≤1 by linarith only [hρ]))).trans_eq (Real.rpow_one _)))
  have hs (d : ℕ) (hd : w d≠0) : d∈P.divisors ∧ d<D := ChenSquareSample.ChenSieve.rosser_support upper hd
  have hs' (d : ℕ) (hd : w d≠0) : d∈P.divisors ∧ d<E := ⟨(hs d hd).1,(hs d hd).2.trans_le hDE⟩
  have hEL : ((H*E:ℕ):ℝ)≤(N:ℝ)^(1/2-2*ρ) := by
    calc
      _ = ((H*D:ℕ):ℝ)*((2^(L+2):ℕ):ℝ) := by dsimp only [E]; rw [←Nat.cast_mul,Nat.mul_assoc]
      _ ≤ (N:ℝ)^(1/2-3*ρ)*(N:ℝ)^ρ := mul_le_mul hlev hpower (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
      _ = _ := by rw [←Real.rpow_add hx]; apply congrArg (fun e : ℝ => (N:ℝ)^e); ring
  have nd {B : ℕ} {f : ℕ → ℝ} {d : ℕ} (hd : d∈shiftModuli B (fun d => (f d:ℂ))) :
      d∈Icc 1 B ∧ f d≠0 := ⟨(mem_filter.mp (mem_filter.mp hd).1).1,fun he => (mem_filter.mp hd).2 (by simp [he])⟩
  have h := hrem H E Y B z y first (fun d => (v d:ℂ)) (fun d => (w d:ℂ)) (-x) hH ((show 0<D by omega).trans_le hDE) hNY hY hEL hHlev hzcut
    (fun e he => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hv e he) (fun d _ => ChenSquareSample.ChenSieve.rosser_norm upper P D d)
    (hfac P D upper hP hD hDN (fun p h => (hp p h).1.le.trans hDN) hf hlen)
    (fun e he d hd => (hc e (nd he).1 (nd he).2).coprime_dvd_right (Nat.mem_divisors.mp (hs d (nd hd).2).1).1)
    (fun d hd p hpr hpd => (hp p (Nat.mem_primeFactors.mpr ⟨hpr,hpd.trans
      (Nat.mem_divisors.mp (hs d (nd hd).2).1).1,hP.ne_zero⟩)).2)
  rw [←ChenSquareSample.ChenSieve.switch_sum_two_sieves] at h
  have hmean := real_mean_eq hodd w hs'
  have hshift (n : ℕ) : realSwitch E w n=realSwitch D w n := by
    exact ChenSquareSample.ChenSieve.switch_level_eq hDE w (fun d hd => (hs d hd).2.le) n
  simpa only [hshift,hmean,w] using h

end ChenSquareSample.ChenSieve

namespace ChenSquareSample.WindowModel

open Finset Filter SieveFourier
open scoped Topology
open scoped Classical Topology
open private ChenSquareSample.WindowModel.class_mass from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxHeartbeats 4000000 in
theorem two_box_residual_explicit39 {η α : ℝ} (hη : 0<η) (hη' : η≤1/128) (hα : 0<α) (hα' : α≤1/32) :
    let κ : ℝ := min (η / 2097152) (α / 16); 0<κ ∧ κ<1 ∧ ∀ᶠ X : ℕ in atTop,
    let Q := ⌊(X:ℝ)^η⌋₊
    let H := ⌊(X:ℝ)^(1-6*η)⌋₊
    ∀ (a b B z y w L : ℕ) (first : ℕ → Prop) (U V : Finset ℕ) (c k : ℕ → ℝ) (s t : ℕ → ℕ) (μ x : ℝ),
    a≤b → b≤X → (X:ℝ)^(1/16:ℝ)≤z → (X:ℝ)^α≤w → (L:ℝ)≤(X:ℝ)^(η/2097152) →
    ((Q*L*L:ℕ):ℝ)≤(X:ℝ)^(1/16:ℝ) → U⊆Icc 1 L → V⊆Icc 1 L →
    (∀ d ∈ U,d.primeFactors⊆w.primesLE ∧ |c d|≤1) →
    (∀ d ∈ V,d.primeFactors⊆w.primesLE ∧ |k d|≤1) → |μ|≤1 →
    let size := fun f => ‖primeSum (Ioc a b) (fun n => modelResidual Q H w μ f n*realClass U c s n*realClass V k t n) x‖
    size logPrime≤(X:ℝ)^(1-κ) ∧ size (fun n => (switchCount B z y n first:ℝ))≤(X:ℝ)^(1-κ) := by
  let κ := min (η/2097152) (α/16)
  have hk : 0<κ := lt_min (by positivity) (by positivity)
  have hkη : κ≤η/2097152 := min_le_left ..
  have hkα : κ≤α/16 := min_le_right ..
  have ht := (tendsto_rpow_atTop hk).comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  refine ⟨hk,by linarith only [hkα,hα'],?_⟩
  filter_upwards [raw_window_power hη hη',high_part_power hα hα',ht.eventually_ge_atTop 2,eventually_ge_atTop (1:ℕ)]
    with X hraw hhigh htwo hX
  intro Q H a b B z y w L first U V c k s t μ x hab hXb hz hw hL hlev hU hV hc hK hμ size
  have hx : 0<(X:ℝ) := Nat.cast_pos.mpr hX
  have hx₁ : 1≤(X:ℝ) := Nat.one_le_cast.mpr hX
  have hi := hhigh a b Q L L w U V (fun d => (c d:ℂ)) (fun d => (k d:ℂ)) s t x hab hXb hlev hw hU hV
    (fun d hd => ⟨(hc d hd).1,by simpa only [Complex.norm_real,Real.norm_eq_abs] using (hc d hd).2⟩)
    (fun d hd => ⟨(hK d hd).1,by simpa only [Complex.norm_real,Real.norm_eq_abs] using (hK d hd).2⟩)
  let E := (X:ℝ)^(1-η/262144)
  let F := (X:ℝ)^(1-α/4)
  let S := (X:ℝ)^(1-2*κ)
  have hc₁ := (ChenSquareSample.WindowModel.class_mass c hU (fun d hd => (hc d hd).2)).trans hL
  have hk₁ := (ChenSquareSample.WindowModel.class_mass k hV (fun d hd => (hK d hd).2)).trans hL
  have hE : 0≤E := Real.rpow_nonneg hx.le _
  have hF : 0≤F := Real.rpow_nonneg hx.le _
  have h₁ : (X:ℝ)^(η/2097152)*((X:ℝ)^(η/2097152)*E)≤S := by
    dsimp only [E,S]
    rw [←Real.rpow_add hx,←Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hkη,hη])
  have h₂ : F≤S := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hkα,hα])
  have hfinal : S+S≤(X:ℝ)^(1-κ) := by
    change 2≤(X:ℝ)^κ at htwo
    rw [show 1-κ=κ+(1-2*κ) by ring,Real.rpow_add hx]
    linarith only [mul_le_mul_of_nonneg_right htwo (show 0≤S from Real.rpow_nonneg hx.le _)]
  have bound (f : ℕ → ℝ) (hf : ∀ θ : ℝ,‖transform (Ioc a b) (fun n => (f n:ℂ)) θ-transform (Ioc a b) (fun n => window Q H n f) θ‖≤E) :
      size f≤(X:ℝ)^(1-κ) := by
    have h := residual_fourier a b Q H w μ f U V c k s t E F x (fun d hd => (mem_Icc.mp (hU hd)).1)
      (fun d hd => (mem_Icc.mp (hV hd)).1) hf hi
    apply h.trans ((add_le_add _ _).trans hfinal)
    · exact (mul_le_mul hk₁ (mul_le_mul_of_nonneg_right hc₁ hE) (mul_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hE)
        (Real.rpow_nonneg hx.le _)).trans h₁
    · exact (mul_le_mul_of_nonneg_right hμ hF).trans ((one_mul F).le.trans h₂)
  exact ⟨bound _ (fun θ => (hraw a b B z y first θ hab hXb hz).1),bound _ (fun θ => (hraw a b B z y first θ hab hXb hz).2)⟩

end ChenSquareSample.WindowModel

namespace ChenSquareSample.ChenMinor

open Finset Filter BrunCut ChenSieve SieveFourier RosserPacking WindowModel
open scoped Classical
open scoped Classical Topology
open private ChenSquareSample.ChenMinor.logprime_clean
  ChenSquareSample.ChenMinor.coprime_shift
  ChenSquareSample.ChenMinor.coprime_of_clean_two
  ChenSquareSample.ChenMinor.mask_norm
  ChenSquareSample.ChenMinor.mask_odd from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxHeartbeats 4000000 in
theorem prime_row_fourier_explicit39 (k : ℕ) {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ≤1/32) :
    let κ : ℝ := ρ / 8388608 / 4; 0<κ ∧ κ<1 ∧ ∀ᶠ N : ℕ in atTop,∀ (Y H w : ℕ) (r : Row) (u : Bool) (U : Finset ℕ) (v : ℕ → ℝ) (G : ℝ),
    2≤w → 0<H → N≤Y → Y≤2*N → (H:ℝ)≤(N:ℝ)^(1/3-2*ρ) → r.Ready w N H k ρ u →
    U⊆Icc 1 H → (∀ d ∈ U,d.Coprime (r.modulus w)) → 0<G → (∀ d ∈ U,|v d|≤G) →
    FourierBound (Ioc N Y) (fun n => logPrime n*(r.shift u w n-r.mean u w)*polySum U v (n+2)) (G*(N:ℝ)^(1-κ)) := by
  let κ : ℝ := ρ / 8388608 / 4
  obtain ⟨hκ,hκ₁,hrem⟩ := remove_presieved_rosser_explicit39 k hρ hρ'
  refine ⟨hκ,hκ₁,?_⟩
  filter_upwards [hrem,eventually_ge_atTop (2:ℕ)] with N hh hN Y H w r u U v G hw hH hY hY' hscale hr hU hc hG hv
  let V := masked U v G
  have h (x : ℝ) := hh H (r.modulus w) r.D Y u V x (r.squarefree w) (r.odd hw) hH hr.positive hY hY' hr.extent hscale hr.primes
    hr.lower_level hr.depth (fun d _ => ChenSquareSample.ChenMinor.mask_norm U v hG hv d) (fun d _ hn => hc d (by by_contra hnot; exact hn (ite_eq_right hnot)))
  have hg : FourierBound (Ioc N Y) (fun n => logPrime n*(r.shift u w n-r.mean u w)*realShift H V n) ((N:ℝ)^(1-κ)) := h
  apply ((hg.smul G).mono (by rw [abs_of_pos hG])).congr
  intro n hn
  by_cases hf : logPrime n=0
  · simp [hf]
  have ho := ChenSquareSample.ChenMinor.coprime_shift (ChenSquareSample.ChenMinor.coprime_of_clean_two le_rfl (ChenSquareSample.ChenMinor.logprime_clean (w:=2) (hN.trans_lt (mem_Ioc.mp hn).1) hf))
  rw [ChenSquareSample.ChenMinor.mask_odd H (n+2) U v hG ho hU]
  unfold realShift
  ring

end ChenSquareSample.ChenMinor

namespace ChenSquareSample.ChenMinor

open Finset Filter BrunCut ChenSieve SieveFourier RosserPacking WindowModel
open scoped Classical
open scoped Classical Topology
open private ChenSquareSample.ChenMinor.switch_clean
  ChenSquareSample.ChenMinor.coprime_unshift
  ChenSquareSample.ChenMinor.coprime_of_clean_two
  ChenSquareSample.ChenMinor.mask_norm
  ChenSquareSample.ChenMinor.mask_odd from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxHeartbeats 4000000 in
theorem switch_row_fourier_explicit39 (k : ℕ) {ρ : ℝ} (hρ : 0<ρ) (hρ' : ρ≤1/32) :
    let κ : ℝ := ρ / 8388608 / 4; 0<κ ∧ κ<1 ∧ ∀ᶠ a : ℕ in atTop,∀ (N Y H B z y w : ℕ) (r : Row) (u : Bool)
    (U : Finset ℕ) (v : ℕ → ℝ) (first : ℕ → Prop) (G : ℝ), a=N+2 →
    2≤w → w≤z → 0<H → N≤Y → Y+2≤2*a → (H:ℝ)≤(a:ℝ)^(1/32:ℝ) → ((2*a:ℕ):ℝ)^(1/16:ℝ)≤z → r.Ready w a H k ρ u →
    U⊆Icc 1 H → (∀ d ∈ U,d.Coprime (r.modulus w)) → 0<G → (∀ d ∈ U,|v d|≤G) →
    FourierBound (Ioc N Y) (fun n => (switchCount B z y (n+2) first:ℝ)*(r.sw u w n-r.mean u w)*polySum U v n) (G*(a:ℝ)^(1-κ)) := by
  let κ : ℝ := ρ / 8388608 / 4
  obtain ⟨hκ,hκ₁,hrem⟩ := remove_switched_rosser_explicit39 k hρ hρ'
  refine ⟨hκ,hκ₁,?_⟩
  filter_upwards [hrem] with a hh N Y H B z y w r u U v first G he hw hwz hH hY hY' hscale hz hr hU hc hG hv
  subst a
  let V := masked U v G
  have h (x : ℝ) := hh H (r.modulus w) r.D (Y+2) B z y first u V x (r.squarefree w) (r.odd hw) hH hr.positive (by omega)
    hY' hr.extent hscale hz hr.primes hr.lower_level hr.depth (fun d _ => ChenSquareSample.ChenMinor.mask_norm U v hG hv d)
    (fun d _ hn => hc d (by by_contra hnot; exact hn (ite_eq_right hnot)))
  have hg : FourierBound (Ioc (N+2) (Y+2)) (fun n => (switchCount B z y n first:ℝ)*
    (realSwitch r.D (rosser u (r.modulus w) r.D) n-r.mean u w)*realSwitch H V n) (((N+2:ℕ):ℝ)^(1-κ)) := h
  apply ((hg.translate.smul G).mono (by rw [abs_of_pos hG])).congr
  intro n _
  by_cases hf : switchCount B z y (n+2) first=0
  · simp [hf]
  have ho := ChenSquareSample.ChenMinor.coprime_unshift (ChenSquareSample.ChenMinor.coprime_of_clean_two hw (ChenSquareSample.ChenMinor.switch_clean hwz hf))
  rw [ChenSquareSample.ChenMinor.mask_odd H n U v hG ho hU,real_switch_add_two H V n]
  unfold Row.sw
  ring

end ChenSquareSample.ChenMinor

namespace ChenSquareSample.ChenMinor

open Finset Filter SieveFourier WindowModel BrunCut
open scoped Classical Topology

set_option maxHeartbeats 4000000 in
theorem residual_boxes_explicit39 {η α : ℝ} (hη : 0<η) (hη' : η≤1/128) (hα : 0<α) (hα' : α≤1/32) :
    let κ : ℝ := min (η / 2097152) (α / 16); 0<κ ∧ κ<1 ∧ ∀ᶠ B : ℕ in atTop,
    let Q := powerFloor B η
    let H := powerFloor B (1-6*η)
    ∀ (N Y z y w b K : ℕ),N≤Y → Y+2≤B → 2≤w → (B:ℝ)^(1/16:ℝ)≤z → (B:ℝ)^α≤w →
    ((level w b K:ℕ):ℝ)≤(B:ℝ)^(η/2097152) → ((Q*level w b K*level w b K:ℕ):ℝ)≤(B:ℝ)^(1/16:ℝ) →
    let M := (width w)^2*(B:ℝ)^(1-κ)
    (∀ v : Bool,FourierBound (Ioc N Y) (fun n => modelResidual Q H w 1 logPrime n*upper w b K n*boxValue v w b K (n+2)) M) ∧
    (∀ (first : ℕ → Prop) (μ : ℝ),|μ|≤1 → FourierBound (Ioc N Y) (fun n =>
      modelResidual Q H w μ (fun n => (switchCount B z y n first:ℝ)) (n+2)*upper w b K n*upper w b K (n+2)) M) := by
  let κ : ℝ := min (η / 2097152) (α / 16)
  obtain ⟨hκ,hκ₁,hh⟩ := two_box_residual_explicit39 hη hη' hα hα'
  refine ⟨hκ,hκ₁,?_⟩
  filter_upwards [hh] with B hB Q H N Y z y w b K hNY hY hw hz hw' hl hlev M
  let T := moduli w b K
  let G := width w
  let c := fun v : Bool => coefficients v w b K
  have hG : 0<G := by dsimp only [G,width]; positivity
  have hT : T⊆Icc 1 (level w b K) := filter_subset ..
  have hnorm (u : Bool) (d : ℕ) : |c u d/G|≤1 := by rw [abs_div,abs_of_pos hG]; exact (div_le_one hG).mpr (coef_size w b K d u)
  have spec (u : Bool) (d : ℕ) (hd : d∈T) : d.primeFactors⊆w.primesLE ∧ |c u d/G|≤1 := ⟨(mem_filter.mp hd).2,hnorm u d⟩
  have both (a t : ℕ) (ha : a≤t) (ht : t≤B) (u v : Bool) (s r : ℕ → ℕ) (first : ℕ → Prop) (μ : ℝ) (hμ : |μ|≤1) :
      let mask := fun f n => modelResidual Q H w μ f n*realClass T (c u) s n*realClass T (c v) r n
      FourierBound (Ioc a t) (mask logPrime) M ∧ FourierBound (Ioc a t) (mask (fun m => (switchCount B z y m first:ℝ))) M := by
    intro mask
    have h (x : ℝ) := hB a t B z y w (level w b K) first T T (fun d => c u d/G) (fun d => c v d/G) s r μ x ha ht hz hw' hl hlev hT hT (spec u) (spec v) hμ
    exact ⟨normalized_classes (Ioc a t) T (c u) (c v) s r _ hG (fun x => (h x).1),
      normalized_classes (Ioc a t) T (c u) (c v) s r _ hG (fun x => (h x).2)⟩
  constructor
  · intro v
    have h := (both N Y hNY (by omega) true v (fun _ => 0) (residueMinus 2) (fun _ => True) 1 (by norm_num)).1
    apply h.congr
    intro n _
    have h₀ := box_residue_sub hw b K n 0 true (Nat.zero_le _)
    simp only [Nat.sub_zero] at h₀
    rw [show upper w b K n=realClass T (c true) (fun _ => 0) n from h₀,box_residue_add hw]
  · intro first μ hμ
    have h := (both (N+2) (Y+2) (by omega) hY true true (fun _ => 2) (fun _ => 0) first μ hμ).2
    apply h.translate.congr
    intro n _
    have h₂ := box_residue_sub hw b K (n+2) 2 true (by omega)
    have h₀ := box_residue_sub hw b K (n+2) 0 true (by omega)
    simp only [Nat.add_sub_cancel,Nat.sub_zero] at h₂ h₀
    rw [show upper w b K n=realClass T (c true) (fun _ => 2) (n+2) from h₂,
      show upper w b K (n+2)=realClass T (c true) (fun _ => 0) (n+2) from h₀]

end ChenSquareSample.ChenMinor

namespace ChenSquareSample.ChenMinor

open Finset Filter BrunCut SieveFourier
open scoped Topology
open scoped Classical Topology
open private ChenSquareSample.SieveFourier.log2_width
  ChenSquareSample.ChenMinor.bin_bracket
  ChenSquareSample.ChenMinor.mask_mass from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxHeartbeats 4000000 in
theorem fourier_rows_explicit39 {q b : ℕ} {η τ ρ σ κ : ℝ} (hρ : 0<ρ) (hρ' : ρ≤1/32) (hκ : 0<κ) (hκ' : κ<1)
    (hℓ : 0≤rankExtent b q) (hℓκ : rankExtent b q<κ/4)
    (hmed : ∀ᶠ N : ℕ in atTop,∀ (D Y : ℕ) (T U : Finset ℕ) (c v : ℕ → ℝ) (G : ℝ),
      0<D → N≤Y → Y≤2*N → (D:ℝ)≤(N:ℝ)^(1/3-2*σ) → 0<G →
      (∀ p ∈ T,p.Prime ∧ p≤D ∧ (2:ℕ).Coprime p ∧ 2*(2*(N:ℝ))^σ<(p:ℝ) ∧ |c p|≤G) →
      (∀ d ∈ U,0<d) → (∑ d ∈ U,|v d|)≤(N:ℝ)^κ →
      FourierBound (Ioc N Y) (fun n => logPrime n*((∑ p ∈ T,ind (p∣n+2)*c p)-(∑ p ∈ T,c p/((p:ℝ)-1)))*polySum U v (n+2))
        (G*(N:ℝ)^(1-κ))) :
    let k : ℝ := min κ (min (ρ / 8388608 / 4) (ρ / 8388608 / 4)); 0<k ∧ k<1 ∧ ∀ᶠ N : ℕ in atTop,let B := 3*N; let w := smallCut B q
    let z := roughCut B η; let y := middleCut B τ; let a := mainSieve B η; let s := switchSieve B η
    let r := fun p => forcedSieve B η (bin p)
    ∀ W K : ℕ,∀ C : ℝ,SmallBounds N B q b W → SieveBounds N B q K η τ →
    FourierScales N B q b η τ ρ σ → 1≤C → (∀ p ∈ medium z y,|(r p).mean true w|≤C) →
    FourierBound (Ioc N (2*N)) (fun n => raw B z w y b q a s r n-averaged B z w y b q a s r n)
      ((9+4*Real.log B)*(width w+C)*(B:ℝ)^(1-k)) := by
  let p₀ : ℝ := ρ / 8388608 / 4
  obtain ⟨hp₀,hp₁,hprime⟩ := prime_row_fourier_explicit39 (q^3) hρ hρ'
  let s₀ : ℝ := ρ / 8388608 / 4
  obtain ⟨hs₀,hs₁,hswitch⟩ := switch_row_fourier_explicit39 (q^3) hρ hρ'
  let k := min κ (min p₀ s₀)
  have hk : 0<k := lt_min hκ (lt_min hp₀ hs₀)
  have hkκ : k≤κ := min_le_left ..
  have hkp : k≤p₀ := (min_le_right ..).trans (min_le_left ..)
  have hks : k≤ s₀ := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨S₀,hS₀⟩ := eventually_atTop.mp hswitch
  refine ⟨hk,hkκ.trans_lt hκ',?_⟩
  filter_upwards [hprime,hmed,ChenSquareSample.ChenMinor.mask_mass hκ hℓ hℓκ,eventually_ge_atTop S₀,eventually_ge_atTop (5:ℕ)]
    with N hp hm hmass hsN hN B w z y a s r W K C sm sb fs hC hforced
  let H := level w b q
  let U := moduli w b q
  let G := width w
  let I := Ioc N (2*N)
  let T := medium z y
  let J := T.image bin
  let R := (B:ℝ)^(1-k)
  let M := (G+C)*R
  have hB : N+2≤B := by dsimp only [B]; omega
  have hB₁ : 1≤(B:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hw : 2≤w := by have := sm.lower; have := le_max_right W 3; change 2≤ smallCut B q; omega
  have hG : 0<G := by dsimp only [G,width]; positivity
  have hC₀ := zero_lt_one.trans_le hC
  have hM : 0≤M := by dsimp only [M,R]; positivity
  have hU : U⊆Icc 1 H := filter_subset ..
  have hU' (d : ℕ) (hd : d∈U) : 0<d ∧ d.primeFactors⊆w.primesLE := ⟨(mem_Icc.mp (hU hd)).1,(mem_filter.mp hd).2⟩
  have hcop (t : Row) (d : ℕ) (hd : d∈U) := t.coprime_of_factors (hU' d hd).1 (fun p h => Or.inl (Nat.mem_primesLE.mp ((hU' d hd).2 h)).1)
  have hcap (t : Bool) (d : ℕ) (_ : d∈U) : |coefficients t w b q d|≤G := coef_size w b q d t
  have Fbound {t V : ℝ} (ht : t<1) (hkt : k≤t) {X : ℕ} (hX : X≤B) (hV : 0≤V) (hv : V≤G+C) :
      V*(X:ℝ)^(1-t)≤M := mul_le_mul hv
    ((Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hX) (sub_nonneg.mpr ht.le)).trans
      (Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith only [hkt]))) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hV.trans hv)
  have hY : N≤2*N := by omega
  have hNB : N≤B := by omega
  have hGp := Fbound hp₁ hkp hNB hG.le (le_add_of_nonneg_right hC₀.le)
  have hGs := Fbound hs₁ hks hB hG.le (le_add_of_nonneg_right hC₀.le)
  have hCm := Fbound hκ' hkκ hNB hC₀.le (le_add_of_nonneg_left hG.le)
  have hT (p : ℕ) (ht : p∈T) : p.Prime ∧ z<p ∧ p≤y := by
    obtain ⟨hi,hpr⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    exact ⟨hpr,h₁,by omega⟩
  have hh := raw_to_averaged J bin (forcedSieve B η) a s B z w y b q N (2*N) hM (Real.log_natCast_nonneg _) hw sb.w_z sm.before
    (fun p ht => mem_image_of_mem _ ht) (M:=M)
  refine (hh ?_ ?_ ?_ ?_).mono ?_
  · intro u t
    have h := hp (2*N) H w a u U (coefficients t w b q) G hw fs.mask_pos hY le_rfl fs.smooth_prime (fs.main u) hU (hcop a) hG (hcap t)
    apply (h.mono hGp).congr
    intro n _
    rw [primeDiff,poly_value hw]
  · intro j hj
    obtain ⟨p,hpT,hpj⟩ := mem_image.mp hj
    let V := T.filter (fun p => bin p=j)
    let row := forcedSieve B η j
    have hspec (v : ℕ) (hv : v∈V) : v.Prime ∧ w<v := ⟨(hT v (mem_filter.mp hv).1).1,sb.w_z.trans_lt (hT v (mem_filter.mp hv).1).2.1⟩
    have hbin (v : ℕ) (hv : v∈V) : v∈Icc 1 (binTop j) := by
      have hb := ChenSquareSample.ChenMinor.bin_bracket (hspec v hv).1.pos
      rw [(mem_filter.mp hv).2] at hb
      exact mem_Icc.mpr ⟨(hspec v hv).1.pos,hb.1.le⟩
    have hrow (v : ℕ) (hv : v∈V) : v.Prime ∧ row.stop≤v := by
      have hz := (sb.forced p hpT).2.2.2.1
      rw [hpj] at hz
      exact ⟨(hspec v hv).1,hz.trans (hT v (mem_filter.mp hv).1).2.1⟩
    have hb := fs.bins p hpT
    rw [hpj] at hb
    have h := hp (2*N) (H*binTop j) w row true (productSet U V) (productCoeff U V (coefficients true w b q)) G hw
      (Nat.mul_pos fs.mask_pos (pow_pos (by decide) _)) hY le_rfl hb.1 hb.2 (product_level hU (fun _ hv => hbin _ hv))
      (fun _ hd => product_coprime row hU' hrow hd) hG (fun d _ => product_size _ G hG.le (hcap true) d)
    apply (h.mono hGp).congr
    intro n _
    rw [product_value _ _ hU' hspec]
    change _=logPrime n*(row.shift true w n-row.mean true w)*(boxValue true w b q (n+2)*_)
    rw [poly_value hw]
  · have hm' := hm y (2*N) T U (fun p => (r p).mean true w) (coefficients true w b q) C sb.y_pos hY le_rfl fs.middle hC₀
      (fun p hp => ⟨(hT p hp).1,(hT p hp).2.2,(hT p hp).1.coprime_iff_not_dvd.mpr (fun hh =>
        (show 2<p from hw.trans_lt (sb.w_z.trans_lt (hT p hp).2.1)).not_ge (Nat.le_of_dvd (by decide) hh)) |>.symm,
        fs.large_primes p hp,hforced p hp⟩)
      (fun d hd => (hU' d hd).1) (hmass W sm true)
    apply (hm'.mono hCm).congr
    intro n _
    change _=logPrime n*_*boxValue true w b q (n+2)
    rw [poly_value hw]
  · intro first
    have h := hS₀ (N+2) (by omega) N (2*N) H B z y w s true U (coefficients true w b q) first G rfl
      hw sb.w_z fs.mask_pos hY (by omega) fs.smooth_switch fs.rough_switch fs.sw hU (hcop s) hG (hcap true)
    apply (h.mono hGs).congr
    intro n _
    change _=(switchCount B z y (n+2) first:ℝ)*(s.sw true w n-s.mean true w)*boxValue true w b q n
    rw [poly_value hw]
  · have hsub : J⊆range (bin B+1) := by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_monotone ((hT p hp).2.2.trans sb.y_B)))
    have hcard : (J.card:ℝ)≤(bin B:ℝ)+1 := by exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
    have hlg := ChenSquareSample.SieveFourier.log2_width (J:=B) (by omega)
    change (bin B:ℝ)+1≤2*Real.log B+1 at hlg
    change _≤(9+4*Real.log B)*(G+C)*R
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hcard,hlg]) hM

end ChenSquareSample.ChenMinor

namespace ChenSquareSample.ChenMinor

open Finset Filter BrunCut WindowModel SieveFourier
open scoped Topology
open scoped Classical Topology
open private ChenSquareSample.ChenMinor.scaled_power_slack
  ChenSquareSample.ChenMinor.tendsto_triple_nat
  ChenSquareSample.ChenMinor.small_heights from Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

set_option maxHeartbeats 4000000 in
theorem block_fourier_explicit39 {q b : ℕ} {η τ k C : ℝ} (hk : 0<k) (hk' : k<1) (hC : 1≤C)
    (hg : 0<arcExponent q) (hg' : arcExponent q≤1/128) (hα : 0<rankAlpha q) (ha : rankAlpha q≤1/32) :
    let h : ℝ := (min k (min (arcExponent q / 2097152) (rankAlpha q / 16))) / 4; 0<h ∧ h≤1/4 ∧ ∀ᶠ N : ℕ in atTop,let B := 3*N; let w := smallCut B q; let z := roughCut B η; let y := middleCut B τ
    let a := mainSieve B η; let s := switchSieve B η; let r := fun p => forcedSieve B η (bin p)
    ∀ (W K : ℕ) (δ : ℝ),SmallBounds N B q b W → SieveBounds N B q K η τ → CoreBounds N B q b η τ C δ →
    |canonicalMean B q η τ|≤C → |a.mean true w|≤C → |s.mean true w|≤C →
    FourierBound (Ioc N (2*N)) (fun n => raw B z w y b q a s r n-averaged B z w y b q a s r n)
      ((9+4*Real.log B)*(width w+C)*(B:ℝ)^(1-k)) →
    FourierBound (Ioc N (2*N)) (fun n => blockRaw B q b η τ n-blockCore B q b η τ n) ((N:ℝ)^(1-h)) := by
  let v : ℝ := min (arcExponent q / 2097152) (rankAlpha q / 16)
  obtain ⟨hv,hv',hh⟩ := residual_boxes_explicit39 hg hg' hα ha
  let k₀ := min k v
  have h₀ : 0<k₀ := lt_min hk hv
  have h₁ : k₀<1 := (min_le_left ..).trans_lt hk'
  let e := k₀/16
  have he : 0<e := by dsimp only [e]; positivity
  have hlim := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop : Tendsto (fun B : ℕ => (B:ℝ)) atTop atTop)
  refine ⟨by positivity,by linarith only [h₁],?_⟩
  filter_upwards [ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually hh,ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (ChenSquareSample.ChenMinor.small_heights he),
    ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (hlim.eventually_ge_atTop C),
    ChenSquareSample.ChenMinor.scaled_power_slack (a:=4*e+(1-k₀)) (by linarith only [he,h₁]) (by dsimp only [e]; linarith only [h₀] : 4*e+(1-k₀)<1-k₀/4) 32 (by norm_num),
    eventually_ge_atTop (5:ℕ)] with N hres hsize hcR hsave hN B w z y a s r W K δ sm sb core hA hU hV hrow
  let R := (B:ℝ)^e
  let Z := (B:ℝ)^(1-k₀)
  let L := Real.log B
  let G := width w
  let I := Ioc N (2*N)
  have hB : B=3*N := rfl
  have hBN : B≤4*N := by omega
  have hx : 1≤(B:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hR : 1≤R := hsize.1
  have hR₀ := zero_le_one.trans hR
  have hC₀ := zero_le_one.trans hC
  have hL : 0≤L := Real.log_natCast_nonneg _
  have hLR : L≤R := hsize.2.1
  have hCR : C≤R := hcR
  have hw : 2≤w := by have := sm.lower; have := le_max_right W 3; change 2≤ smallCut B q; omega
  have hG : 0≤G := by dsimp [G,width]; positivity
  have hGR : G≤R := hsize.2.2.1 w (by omega) (sb.w_z.trans sb.z_B)
  have hp := hres N (2*N) z y w b q (by omega) (by omega) hw sb.z_min sm.lower_power sm.residual_level sm.joint_level
  have hav := averaged_to_extracted (arcLimit B q) (averagingLength B q) B z w y b q N (2*N) a s r
    (M:=G^2*(B:ℝ)^(1-v)) (by positivity) hL hC₀ hA hU hV hp.1 (fun g => hp.2 g _ (core.switch g))
  have hZ : 0≤Z := Real.rpow_nonneg (Nat.cast_nonneg B) _
  have hpwr : (B:ℝ)^(1-k)≤Z := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left ..) 1)
  have hpws : (B:ℝ)^(1-v)≤Z := Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_right ..) 1)
  have hr : (9+4*L)*(G+C)≤26*R^2 := by
    have h := mul_le_mul (show 9+4*L≤13*R by linarith only [hLR,hR]) (show G+C≤2*R by linarith only [hGR,hCR])
      (add_nonneg hG hC₀) (by positivity)
    linarith only [h]
  have hs : C*(4+2*L)*G^2≤6*R^4 := by
    have h := mul_le_mul (mul_le_mul hCR (show 4+2*L≤6*R by linarith only [hLR,hR]) (by positivity) hR₀)
      (pow_le_pow_left₀ hG hGR 2) (sq_nonneg G) (by positivity)
    linarith only [h]
  apply ((hrow.add hav).mono _).congr
  · intro n hn
    dsimp only [blockRaw,blockCore,a,s,r,z,y,w]
    ring
  · have h₂ := mul_le_mul hr hpwr (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    have h₃ := mul_le_mul hs hpws (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    change (9+4*L)*(G+C)*(B:ℝ)^(1-k)+C*(4+2*L)*(G^2*(B:ℝ)^(1-v))≤_
    have h₄ : R^2≤R^4 := pow_le_pow_right₀ hR (by decide)
    have hstep : (9+4*L)*(G+C)*(B:ℝ)^(1-k)+C*(4+2*L)*(G^2*(B:ℝ)^(1-v))≤32*R^4*Z := by
      linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ hZ]
    apply hstep.trans
    have heq : R^4*Z=(B:ℝ)^(4*e+(1-k₀)) := by
      dsimp only [R,Z]; rw [←Real.rpow_mul_natCast (Nat.cast_nonneg B),←Real.rpow_add (zero_lt_one.trans_le hx)]
      congr 1; push_cast; ring
    rw [mul_assoc,heq]
    exact hsave B hBN

end ChenSquareSample.ChenMinor

namespace QuantRowsToJoint39ExplicitFourier

open Finset Filter ChenSquareSample
open ChenSquareSample.BrunCut ChenSquareSample.ChenMinor ChenSquareSample.RoughModel
open ChenSquareSample.WindowModel ChenSquareSample.SieveFourier ChenSquareSample.ChenSieve
open QuantRowsToJoint39Auxiliary
open scoped Topology Classical

open private ChenSquareSample.ChenMinor.tendsto_triple_nat from
  Conjectures.Cuts.Taskbce67d4a088a33fc40a0cd0d

noncomputable def canonicalU (N Q b : ℕ) (η τ : ℝ) : ℕ → ℝ :=
  onBlock N (fun n => blockRaw (3 * N) Q b η τ n - blockCore (3 * N) Q b η τ n)

noncomputable def canonicalModel (N Q : ℕ) (η τ : ℝ) (n : ℕ) : ℝ :=
  modelScalar (3 * N) Q η τ * roughWeight (2 * N) (smallCut (3 * N) Q) n

noncomputable def canonicalGenuine (N Q : ℕ) : ℕ → ℝ :=
  onBlock N (genuine (3 * N) (smallCut (3 * N) Q))

noncomputable def canonicalDebit (N Q b : ℕ) (η C δ : ℝ) : ℕ → ℝ :=
  onBlock N (debit (3 * N) (roughCut (3 * N) η) (smallCut (3 * N) Q) b Q C δ)

structure RankedBlock (N Q b W K : ℕ) (η τ c₀ C δ : ℝ) : Prop where
  positive_scale : 1 ≤ N
  small : SmallBounds N (3 * N) Q b W
  levels : LevelBounds (3 * N) η τ
  sieve : SieveBounds N (3 * N) Q K η τ
  core : CoreBounds N (3 * N) Q b η τ C δ
  positive_model : c₀ * rankAlpha Q ^ 2 * Real.log ((3 * N : ℕ) : ℝ) ≤ modelScalar (3 * N) Q η τ
  fourier : FourierBound (Ioc N (2 * N)) (canonicalU N Q b η τ)
    ((N : ℝ) ^ (1 - savingExponent (rankAlpha Q)))

/-- Fix the original analytical parameters first. After fixing a bottom
    rank, all sufficiently large horizontal ranks work, with a scale
    threshold that may depend on the rank. Both estimates use the same
    canonical block. -/
theorem ranked_physical_blocks :
    ∃ (η τ c₀ Cw c A : ℝ) (s K : ℕ),
      0 < η ∧ η ≤ 1 / 1024 ∧ 0 < τ ∧ τ ≤ 1 / 64 ∧
      0 < c₀ ∧ 1 ≤ Cw ∧ 0 < c ∧ 1 ≤ A ∧
      ∀ b : ℕ, ∀ᶠ Q : ℕ in atTop,
        let C := A * (Q : ℝ)^s
        let δ := rankError Cw c Q
        1 ≤ Q ∧ 0 < rankAlpha Q ∧ 2 * rankAlpha Q < 1 / 262144 ∧
          1 ≤ C ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
          ∃ W : ℕ, ∀ᶠ N : ℕ in atTop, RankedBlock N Q b W K η τ c₀ C δ := by
  obtain ⟨c₀, η, τ, K, hc₀, hη, hη', hτ, hτ', hpositive⟩ := positive_parameters
  obtain ⟨Cw, c, hCw, hc, hwindows⟩ := physical_block
  obtain ⟨U, s, hU, hmeans⟩ := mean_parameters
  let σ := τ / 32
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hσ' : σ ≤ 1 / 32 := by dsimp only [σ]; linarith only [hτ']
  obtain ⟨κ, hκ, hκ', hmedium⟩ := medium_fourier hσ hσ'
  let A := U + Cw
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [hCw, hU]
  let j := min (κ / 4) (min (η / 16) (τ / 16))
  have hj : 0 < j := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨η, τ, c₀, Cw, c, A, s, K, hη, hη', hτ, hτ', hc₀, hCw, hc, hA, ?_⟩
  intro b
  have hRank := choose_rank hc hCw hc₀ (show (0 : ℝ) < 1 by norm_num) hA hj b s 0
  filter_upwards [hRank, source_exponents_at_large_rank hη hτ hκ] with Q hRank hExp
  intro C δ
  obtain ⟨hQ, hθ, hθloss, hθ₁, hα, hα', hℓ, hℓγ, hℓj, hC, hδ, hδ', _⟩ := hRank
  let α := rankAlpha Q
  let ℓ := rankExtent b Q
  let ρ := min (α / 2) (min (η / 32) (τ / 32))
  let k := min κ (min (ρ / 8388608 / 4) (ρ / 8388608 / 4))
  have hα₁ : α ≤ 1 := by change 2 * α < 1 / 262144 at hα'; linarith only [hα']
  have hℓκ : ℓ < κ / 4 := hℓj.trans_le (min_le_left ..)
  have hℓη : ℓ < η / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hℓτ : ℓ < τ / 16 := hℓj.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hρ : 0 < ρ := lt_min (half_pos hα) (lt_min (by positivity) (by positivity))
  have hρα : ρ < α := (min_le_left ..).trans_lt (half_lt_self hα)
  have hρη : ρ ≤ η / 32 := (min_le_right ..).trans (min_le_left ..)
  have hρτ : ρ ≤ τ / 32 := (min_le_right ..).trans (min_le_right ..)
  have hρ' : ρ ≤ 1 / 32 := by linarith only [hρη, hη']
  obtain ⟨W₀, hcore⟩ := hwindows hQ hθloss hθ₁
  let W := max W₀ K
  have hW : W₀ ≤ W := le_max_left .. 
  have hWK : K ≤ W := le_max_right ..
  have hinc : U * (Q : ℝ)^s ≤ C :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one.trans hCw))
      (pow_nonneg (Nat.cast_nonneg _) _)
  have hCW : Cw ≤ C :=
    (le_add_of_nonneg_left (zero_le_one.trans hU)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ (Nat.one_le_cast.mpr hQ)))
  have hnum := fourier_scales (q := Q) (b := b) hη hη' hτ hτ' hρ hρα hρη hρτ hσ
    (le_refl σ) hℓ.le hℓη hℓτ
  have hRows := fourier_rows_explicit39 (q := Q) (b := b) (η := η) (τ := τ)
    hρ hρ' hκ hκ' hℓ.le hℓκ hmedium
  have hk : 0 < k := hRows.1
  have hk' : k < 1 := hRows.2.1
  have hγ : 0 < arcExponent Q := div_pos hθ (by norm_num)
  have hγ' : arcExponent Q ≤ 1 / 128 := by
    unfold arcExponent
    unfold GoldbachPintzScales.loss at hθloss
    linarith only [hθloss]
  have hα₂ : rankAlpha Q ≤ 1 / 32 := by linarith only [hα']
  have hFourier := (block_fourier_explicit39 (q := Q) (b := b) (η := η) (τ := τ)
    hk hk' hC hγ hγ' hα hα₂).2.2
  have hEx : min k (min (arcExponent Q / 2097152) (α / 16)) / 4 = savingExponent α := by
    have h₁ : ρ / 8388608 / 4 = ρ / (2 : ℝ)^25 := by rw [div_div]; norm_num
    have h₂ : arcExponent Q / 2097152 = arcExponent Q / (2 : ℝ)^21 := by norm_num
    simpa only [k, h₁, h₂] using hExp
  refine ⟨hQ, hα, hα', hC, hδ, hδ', W, ?_⟩
  filter_upwards [small_bounds hQ hθ₁ hα' hℓγ W,
    ChenSquareSample.ChenMinor.tendsto_triple_nat.eventually (level_bounds hη hη' hτ hτ'),
    sieve_bounds (q := Q) hη hη' hτ hτ' hα' K, hnum, hcore, hRows.2.2, hFourier,
    eventually_ge_atTop (5 : ℕ)] with N sm sc sb₀ fs₀ physical rows fft hN
  let B := 3 * N
  have hB : 1 < B := by dsimp only [B]; omega
  have sb : SieveBounds N B Q K η τ := sb₀ b W hWK sm sc
  have fs := fs₀ W K sm sc sb
  have hh := hmeans hQ hB.le hα hα₁ sm sb
  have hA' := hh.1.trans hinc
  have hU' := hh.2.1.trans hinc
  have hV' := hh.2.2.1.trans hinc
  have co : CoreBounds N B Q b η τ C δ := physical b W K η τ C hW sm sc sb hCW hδ' hA' hU' hV'
  have hf := fft W K δ sm sb co hA' hU' hV'
    (rows W K C sm sb fs hC (fun p hp => (hh.2.2.2 p hp).trans hinc))
  change FourierBound (Ioc N (2 * N)) (fun n => blockRaw B Q b η τ n - blockCore B Q b η τ n)
    ((N : ℝ) ^ (1 - min k (min (arcExponent Q / 2097152) (α / 16)) / 4)) at hf
  rw [hEx] at hf
  exact ⟨by omega, sm, sc, sb, co, hpositive hB hα sm sc sb,
    hf.congr (fun _ hn => (ite_eq_left hn).symm)⟩

theorem canonical_lower {N Q b W K : ℕ} {η τ c₀ C δ : ℝ}
    (h : RankedBlock N Q b W K η τ c₀ C δ) (n : ℕ) :
    canonicalModel N Q η τ n + canonicalU N Q b η τ n - canonicalDebit N Q b η C δ n ≤
      canonicalGenuine N Q n := by
  let B := 3 * N
  let w := smallCut B Q
  let y := middleCut B τ
  exact lower_on_block N B (roughCut B η) w b Q C δ (canonicalMean B Q η τ)
    ((switchSieve B η).mean true w) (switchedMass B η τ (· < y)) (switchedMass B η τ (y ≤ ·))
    (primeProduct w.primesLE) _ _ h.core.lower h.core.approx n

theorem canonical_genuine_support {N Q n : ℕ} (h : canonicalGenuine N Q n ≠ 0) :
    n ∈ Ioc N (2 * N) ∧ 3 < n ∧ IsChen n ∧
      Clean (smallCut (3 * N) Q) n ∧ Clean (smallCut (3 * N) Q) (n + 2) := by
  have hn : n ∈ Ioc N (2 * N) := by
    by_contra hh
    exact h (ite_eq_right hh)
  exact ⟨hn, genuine_support (by simpa only [canonicalGenuine, onBlock, ite_eq_left hn] using h)⟩

theorem canonical_genuine_bounds (N Q n : ℕ) :
    0 ≤ canonicalGenuine N Q n ∧ canonicalGenuine N Q n ≤ Real.log ((3 * N : ℕ) : ℝ) := by
  by_cases hn : n ∈ Ioc N (2 * N)
  · simpa only [canonicalGenuine, onBlock, ite_eq_left hn] using
      genuine_bounds (Real.log_natCast_nonneg (3 * N)) (smallCut (3 * N) Q) n
  · simp only [canonicalGenuine, onBlock, ite_eq_right hn, le_refl, true_and]
    exact Real.log_natCast_nonneg _

/-- The auxiliary mask and its floor fit the explicit saving at the same
    horizontal rank. Its frequency bound holds for the actual block error. -/
theorem ranked_block_auxiliary_fourier {Q : ℕ} (hα : 0 < rankAlpha Q) (hα₁ : rankAlpha Q ≤ 1)
    (H b' : ℕ) :
    let γ := maskExponent (rankAlpha Q) H b'
    let κ := savingExponent (rankAlpha Q)
    ∀ᶠ N : ℕ in atTop,
      let B := 3 * N
      let Y := powerFloor B γ
      2 ≤ Y ∧ Y ≤ smallCut B Q ∧ 0 < γ / 4 ∧ γ / 4 ≤ 1 ∧
        (γ / 4) * Real.log ((B : ℝ) + 3) ≤ Real.log (Y : ℝ) ∧
        ∀ (b W K : ℕ) (η τ c₀ C δ : ℝ), RankedBlock N Q b W K η τ c₀ C δ →
          FourierBound (Ioc N (2 * N))
            (fun q => canonicalU N Q b η τ q * QuantRowsToJoint39Auxiliary.upper Y H b' q)
            ((N : ℝ) ^ (1 - κ / 2)) := by
  intro γ κ
  have hγ : 0 < γ := by unfold γ maskExponent; positivity
  have hγa : γ ≤ rankAlpha Q := by
    unfold γ maskExponent
    exact div_le_self hα.le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (by linarith only [Nat.cast_nonneg (α := ℝ) H, Nat.cast_nonneg (α := ℝ) b']))
  have hγ₁ : γ / 4 ≤ 1 := by linarith only [hγa, hα₁]
  have hPower := power_cutoff_log_scale hγ (show γ ≤ 2 * rankAlpha Q by linarith only [hγa, hα])
  have hMask := fourier_upper_power hγ.le H b' (mask_exponent_slack hα H b')
  filter_upwards [hPower, hMask] with N hPower hMask
  intro B Y
  obtain ⟨hY, hYw, hYpow, hYlog⟩ := hPower
  refine ⟨hY, hYw, by positivity, hγ₁, hYlog, ?_⟩
  intro b W K η τ c₀ C δ hb
  exact hMask Y hY hYpow (Ioc N (2 * N)) (canonicalU N Q b η τ) hb.fourier

#print axioms ranked_physical_blocks
#print axioms canonical_lower
#print axioms canonical_genuine_support
#print axioms ranked_block_auxiliary_fourier

end QuantRowsToJoint39ExplicitFourier
