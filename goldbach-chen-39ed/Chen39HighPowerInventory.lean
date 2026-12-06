import Mathlib

namespace Chen39HighPowerInventory

open Finset
open scoped Classical
noncomputable section

def slots (B p e : ℕ) : ℕ := min (p^e) (B/p^e)

/-- Values a p^e in the oriented hyperbola a ≤ p^e, with any base p.
The inventory is allowed to overcount prime bases and repeated values. -/
def sites (B r : ℕ) : Finset ℕ :=
  ((range (Nat.log 2 B+1)).filter (fun e => r≤e)).biUnion fun e =>
    (Ioc 0 B).biUnion fun p =>
      (Ioc 0 (slots B p e)).image (fun a => a*p^e)

theorem mem_sites {B r a p e : ℕ} (ha : 0<a) (hp : p.Prime) (he : 0<e)
    (hr : r≤e) (ho : a≤p^e) (hB : a*p^e≤B) : a*p^e ∈ sites B r := by
  have hpB : p^e≤B := (Nat.le_mul_of_pos_left _ ha).trans hB
  have hlog : e≤Nat.log 2 B := Nat.le_log_of_pow_le (by decide)
    ((Nat.pow_le_pow_left hp.two_le e).trans hpB)
  exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_range.mpr (by omega),hr⟩,
    mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hp.pos,(Nat.le_pow he).trans hpB⟩,
      mem_image.mpr ⟨a,mem_Ioc.mpr ⟨ha,le_min ho ((Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr hB)⟩,rfl⟩⟩⟩

private theorem small (B p e : ℕ) : (slots B p e:ℝ) ≤ Real.sqrt B := by
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast (show slots B p e ^ 2 ≤ B from by
    rw [pow_two]
    exact (Nat.mul_le_mul (min_le_right _ _) (min_le_left _ _)).trans (Nat.div_mul_le_self B (p^e)))

private theorem tail {B p e d H : ℕ} (hH : 0<H) (hp : H<p) (he : d+2≤e) :
    (slots B p e:ℝ) ≤ ((B:ℝ)/(H:ℝ)^d)*(1/((p:ℝ)-1)-1/(p:ℝ)) := by
  have hHR : (0:ℝ)<H := by exact_mod_cast hH
  have hPR : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hPN : (0:ℝ)<p := by linarith
  have hN : (H:ℝ)≤p := by exact_mod_cast hp.le
  have hprod : (H:ℝ)^d*((p:ℝ)-1)*p ≤ (p:ℝ)^e := calc
    _ ≤ (p:ℝ)^d*p*p := by gcongr; linarith
    _ = (p:ℝ)^(d+2) := by ring
    _ ≤ _ := pow_le_pow_right₀ hPR.le he
  have hd : ((B/p^e:ℕ):ℝ)*(p:ℝ)^e ≤ B := by exact_mod_cast Nat.div_mul_le_self B (p^e)
  calc (slots B p e:ℝ) ≤ ((B/p^e:ℕ):ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    _ ≤ (B:ℝ)/(p:ℝ)^e := (le_div_iff₀ (pow_pos hPN _)).mpr hd
    _ ≤ (B:ℝ)/((H:ℝ)^d*((p:ℝ)-1)*p) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hprod
    _ = _ := by
      have hp1 : (p:ℝ)-1≠0 := by linarith
      field_simp
      ring

private theorem telescope {H B : ℕ} (hHB : H≤B) :
    (∑ p∈Ioc H B, (1/((p:ℝ)-1)-1/(p:ℝ)))=1/(H:ℝ)-1/(B:ℝ) := by
  induction B,hHB using Nat.le_induction with
  | base => simp
  | succ B hB ih =>
    rw [sum_Ioc_succ_top hB,ih,Nat.cast_succ]
    ring_nf

theorem exponent_bound {B e d H : ℕ} (hH : 0<H) (hHB : H≤B) (he : d+2≤e) :
    (∑ p∈Ioc 0 B, (slots B p e:ℝ)) ≤ (H:ℝ)*Real.sqrt B+(B:ℝ)/(H:ℝ)^(d+1) := by
  have hbin : Ioc 0 B = Ioc 0 H ∪ Ioc H B := by
    ext p
    simp only [mem_Ioc,mem_union]
    omega
  have hdis : Disjoint (Ioc 0 H) (Ioc H B) := by
    rw [disjoint_left]
    intro p hp ht
    have := (mem_Ioc.mp hp).2
    have := (mem_Ioc.mp ht).1
    omega
  have hsmall : (∑ p∈Ioc 0 H,(slots B p e:ℝ)) ≤ H*Real.sqrt B := by
    calc _ ≤ ∑ _p∈Ioc 0 H,Real.sqrt B := sum_le_sum (fun p _ => small B p e)
         _ = _ := by simp [nsmul_eq_mul]
  have hlarge : (∑ p∈Ioc H B,(slots B p e:ℝ)) ≤ (B:ℝ)/(H:ℝ)^(d+1) := by
    calc _ ≤ ∑ p∈Ioc H B,((B:ℝ)/(H:ℝ)^d)*(1/((p:ℝ)-1)-1/(p:ℝ)) :=
          sum_le_sum (fun _ h => tail hH (mem_Ioc.mp h).1 he)
         _ = ((B:ℝ)/(H:ℝ)^d)*(1/(H:ℝ)-1/(B:ℝ)) := by rw [←mul_sum,telescope hHB]
         _ ≤ ((B:ℝ)/(H:ℝ)^d)*(1/(H:ℝ)) :=
           mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
         _ = _ := by rw [pow_succ]; ring
  rw [hbin,sum_union hdis]
  exact add_le_add hsmall hlarge

theorem card_bound {B H : ℕ} (d : ℕ) (hH : 0<H) (hHB : H≤B) :
    ((sites B (d+2)).card:ℝ) ≤ (Nat.log 2 B+1:ℕ)*
        ((H:ℝ)*Real.sqrt B+(B:ℝ)/(H:ℝ)^(d+1)) := by
  let E := (range (Nat.log 2 B+1)).filter (fun e => d+2≤e)
  let P := Ioc 0 B
  let S := fun e p => (Ioc 0 (slots B p e)).image (fun a => a*p^e)
  have hc : (sites B (d+2)).card ≤ ∑ e∈E,∑ p∈P,slots B p e := by
    calc _ ≤ ∑ e∈E,(P.biUnion (S e)).card := card_biUnion_le
         _ ≤ _ := sum_le_sum (fun e _ => card_biUnion_le.trans (sum_le_sum (fun p _ =>
             (card_image_le.trans (by simp : (Ioc 0 (slots B p e)).card ≤ slots B p e)))))
  have hcR : ((sites B (d+2)).card:ℝ) ≤ ∑ e∈E,∑ p∈P,(slots B p e:ℝ) := by exact_mod_cast hc
  have hcard : E.card≤Nat.log 2 B+1 := (card_le_card (filter_subset ..)).trans_eq (card_range _)
  calc _ ≤ ∑ e∈E,((H:ℝ)*Real.sqrt B+(B:ℝ)/(H:ℝ)^(d+1)) :=
        hcR.trans (sum_le_sum (fun _ he => exponent_bound hH hHB (mem_filter.mp he).2))
       _ ≤ _ := by
         rw [sum_const,nsmul_eq_mul]
         exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

def exponent (d : ℕ) : ℝ := 1/2 + 1/(2*((d:ℝ)+2))

theorem optimized (d B : ℕ) (hB : 0<B) :
    ((sites B (d+2)).card:ℝ) ≤ (Nat.log 2 B+1:ℕ)*(3*(B:ℝ)^exponent d) := by
  let u : ℝ := 1/(2*((d:ℝ)+2))
  let x : ℝ := (B:ℝ)^u
  let H := ⌈x⌉₊
  have hBR : (1:ℝ)≤B := by exact_mod_cast hB
  have hBP : (0:ℝ)<B := lt_of_lt_of_le zero_lt_one hBR
  have hu : 0<u := by dsimp [u]; positivity
  have hu₁ : u≤1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith only [Nat.cast_nonneg (α:=ℝ) d]
  have hx : 1≤x := Real.one_le_rpow hBR hu.le
  have hxB : x≤B := (Real.rpow_le_rpow_of_exponent_le hBR hu₁).trans_eq (Real.rpow_one _)
  have hH : 0<H := by
    have h : (1:ℝ)≤H := hx.trans (Nat.le_ceil x)
    exact Nat.one_le_cast.mp h
  have hHB : H≤B := Nat.ceil_le.mpr hxB
  have hH₂ : (H:ℝ)≤2*x := by
    have hc := Nat.ceil_lt_add_one (lt_of_lt_of_le zero_lt_one hx).le
    change (⌈x⌉₊:ℝ)≤2*x
    linarith
  have hsmall : (H:ℝ)*Real.sqrt B ≤ 2*(B:ℝ)^exponent d := calc
    _ ≤ (2*x)*Real.sqrt B := mul_le_mul_of_nonneg_right hH₂ (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow,exponent,Real.rpow_add hBP]
      dsimp only [x,u]
      ring
  have hxpow : x^(d+1)=(B:ℝ)^(u*((d:ℝ)+1)) := by
    rw [←Real.rpow_natCast x (d+1)]
    dsimp only [x]
    rw [←Real.rpow_mul hBP.le,Nat.cast_add,Nat.cast_one]
  have hbalance : exponent d+u*((d:ℝ)+1)=1 := by
    dsimp [exponent,u]
    have hd : (d:ℝ)+2≠0 := by positivity
    field_simp
    ring
  have htail : (B:ℝ)/(H:ℝ)^(d+1) ≤ (B:ℝ)^exponent d := calc
    _ ≤ (B:ℝ)/x^(d+1) := div_le_div_of_nonneg_left hBP.le
      (pow_pos (zero_lt_one.trans_le hx) _) (pow_le_pow_left₀ (zero_lt_one.trans_le hx).le (Nat.le_ceil x) _)
    _ = _ := by
      apply (div_eq_iff (pow_ne_zero _ (zero_lt_one.trans_le hx).ne')).mpr
      rw [hxpow,←Real.rpow_add hBP,hbalance,Real.rpow_one]
  exact (card_bound d hH hHB).trans (mul_le_mul_of_nonneg_left (by linarith only [hsmall,htail]) (by positivity))

#print axioms mem_sites
#print axioms exponent_bound
#print axioms card_bound
#print axioms optimized

end
end Chen39HighPowerInventory
