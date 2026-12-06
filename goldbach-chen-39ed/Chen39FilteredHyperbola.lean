import Chen39HighPowerInventory
import Chen39FilteredEndpoint
import Chen39SymmetricSquareSieve

namespace Chen39FilteredHyperbola

open Finset Chen39HighPowerInventory Chen39FilteredEndpoint Chen39HyperbolaWeights
  Chen39SymmetricSquareSieve Sol39Chen
open private Chen39SymmetricSquareSieve.forms_injective from Chen39SymmetricSquareSieve
open scoped Classical
noncomputable section

private theorem high_in_sites {B r t : ℕ} (ht : t ≤ B) (hh : high r t) :
    t ∈ sites B r := by
  obtain ⟨p,e,hp,he,hr,rfl⟩ := hh
  have hpos := pow_pos hp.pos e
  simpa only [one_mul] using (mem_sites (a:=1) (by decide) hp he hr (by omega)
    (by simpa only [one_mul] using ht))

private theorem chen_off {B r t : ℕ} (htB : t+2 ≤ B) (ht : t ∉ sites B r)
    (hT : t+2 ∉ sites B r) : chenLog (filtered r) t = chenLog primeLog t := by
  apply chen_eq (fun hh => ht (high_in_sites (by omega) hh))
    (fun hh => hT (high_in_sites htB hh))
  intro a ha hh
  obtain ⟨p,e,hp,he,hr,heq⟩ := hh
  obtain ⟨hd,haP,hs⟩ := mem_filter.mp ha
  have hm := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hPa : a*p^e = t+2 := by rw [heq,hm]
  apply hT
  rw [←hPa]
  exact mem_sites haP.pos hp he hr (heq ▸ hs) (hPa ▸ htB)

def trouble (n B r : ℕ) : Finset ℕ :=
  (univ : Finset (Fin 6)).biUnion fun i => (Ioo 0 n).filter fun q => forms n q i ∈ sites B r

theorem trouble_card (n B r : ℕ) : (trouble n B r).card ≤ 6*(sites B r).card := by
  have h (i : Fin 6) :
      ((Ioo 0 n).filter fun q => forms n q i ∈ sites B r).card ≤ (sites B r).card := by
    apply card_le_card_of_injOn (fun q => forms n q i)
    · intro q hq
      exact (mem_filter.mp hq).2
    · intro x hx y hy hxy
      exact Chen39SymmetricSquareSieve.forms_injective (mem_filter.mp hx).1 (mem_filter.mp hy).1 i hxy
  calc _ ≤ ∑ i : Fin 6, ((Ioo 0 n).filter fun q => forms n q i ∈ sites B r).card := card_biUnion_le
       _ ≤ ∑ _i : Fin 6, (sites B r).card := sum_le_sum (fun i _ => h i)
       _ = _ := by simp

def term (f : ℕ → ℝ) (n q : ℕ) : ℝ :=
  chenLog f (n-q)*chenLog f q*chenLog f (q+6)

def maskedMass (f : ℕ → ℝ) (n : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ S, w q * term f n q

private theorem term_off {n r q : ℕ} (hq : q ∈ Ioo 0 n) (ht : q ∉ trouble n (n+8) r) :
    term (filtered r) n q = term primeLog n q := by
  have hn := (mem_Ioo.mp hq).2
  have hf (i : Fin 6) : forms n q i ∉ sites (n+8) r :=
    fun hh => ht (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hq,hh⟩⟩)
  unfold term
  rw [chen_off (t:=n-q) (by omega) (hf 0) (hf 1),
    chen_off (t:=q) (by omega) (hf 2) (hf 3),
    chen_off (t:=q+6) (by omega) (hf 4) (hf 5)]

private theorem triple_mono {a b c A B C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) : a*b*c ≤ A*B*C :=
  mul_le_mul (mul_le_mul hA hB hb (ha.trans hA)) hC hc (mul_nonneg (ha.trans hA) (hb.trans hB))

private theorem term_nonneg_le (r n q : ℕ) :
    0 ≤ term primeLog n q ∧ term primeLog n q ≤ term (filtered r) n q := by
  obtain ⟨ha,hA,_⟩ := chen_bounds r (n-q)
  obtain ⟨hb,hB,_⟩ := chen_bounds r q
  obtain ⟨hc,hC,_⟩ := chen_bounds r (q+6)
  exact ⟨mul_nonneg (mul_nonneg ha hb) hc,triple_mono ha hb hc hA hB hC⟩

private theorem term_upper {n q : ℕ} (hq : q ∈ Ioo 0 n) (r : ℕ) :
    term (filtered r) n q ≤ 8*Real.log (n+8:ℕ)^9 := by
  have hqn := (mem_Ioo.mp hq).2
  have hN (t : ℕ) := (chen_bounds r t).1.trans (chen_bounds r t).2.1
  calc _ ≤ (2*Real.log (n+8:ℕ)^3)*(2*Real.log (n+8:ℕ)^3)*(2*Real.log (n+8:ℕ)^3) :=
        triple_mono (hN _) (hN _) (hN _) (upper (by omega) r) (upper (by omega) r) (upper (by omega) r)
       _ = _ := by ring

/-- The same exceptional-site estimate works after restricting q by an
arbitrary subset, and after multiplying by any weights in [0,1]. -/
theorem masked_error {n : ℕ} (d : ℕ) {S : Finset ℕ} (hS : S ⊆ Ioo 0 n)
    {w : ℕ → ℝ} (hw : ∀ q ∈ S, 0 ≤ w q ∧ w q ≤ 1) :
    let B := n+8
    let E := maskedMass (filtered (d+2)) n S w - maskedMass primeLog n S w
    0 ≤ E ∧ E ≤ 144*(Nat.log 2 B+1:ℕ)*(B:ℝ)^exponent d*Real.log B^9 := by
  let B := n+8
  let T := trouble n B (d+2)
  let U := 8*Real.log B^9
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let V := fun q => w q*(term (filtered (d+2)) n q-term primeLog n q)
  have heq : maskedMass (filtered (d+2)) n S w-maskedMass primeLog n S w=∑ q ∈ S,V q := by
    unfold maskedMass
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (mul_sub ..).symm
  have hp (q) (hq : q ∈ S) : 0 ≤ V q :=
    mul_nonneg (hw q hq).1 (sub_nonneg.mpr (term_nonneg_le (d+2) n q).2)
  have hu (q) (hq : q ∈ S) : V q ≤ if q ∈ T then U else 0 := by
    by_cases ht : q ∈ T
    · rw [ite_eq_left ht]
      calc V q ≤ 1*(term (filtered (d+2)) n q-term primeLog n q) :=
            mul_le_mul_of_nonneg_right (hw q hq).2 (sub_nonneg.mpr (term_nonneg_le (d+2) n q).2)
           _ ≤ U := by
            rw [one_mul]
            exact (sub_le_self _ (term_nonneg_le (d+2) n q).1).trans (term_upper (hS hq) _)
    · simp only [ite_eq_right ht,V,term_off (hS hq) ht,sub_self,mul_zero,le_refl]
  have hcard : (S.filter (fun q => q ∈ T)).card ≤ T.card :=
    card_le_card fun _ h => (mem_filter.mp h).2
  have hT : (T.card:ℝ) ≤ 6*((sites B (d+2)).card:ℝ) := by
    exact_mod_cast trouble_card n B (d+2)
  have hB := optimized d B (show 0<B by dsimp [B]; omega)
  dsimp only
  rw [heq]
  refine ⟨sum_nonneg hp,?_⟩
  calc (∑ q ∈ S,V q) ≤ ∑ q ∈ S,if q ∈ T then U else 0 := sum_le_sum hu
       _ = ((S.filter (fun q => q ∈ T)).card:ℝ)*U := by rw [←sum_filter,sum_const,nsmul_eq_mul]
       _ ≤ (T.card:ℝ)*U := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hU
       _ ≤ (6*((Nat.log 2 B+1:ℕ)*(3*(B:ℝ)^exponent d)))*U :=
         mul_le_mul_of_nonneg_right (hT.trans (by gcongr)) hU
       _ = _ := by dsimp only [U,B]; ring

def threshold (d n : ℕ) : ℝ :=
  144*(Nat.log 2 (n+8)+1:ℕ)*((n+8:ℕ):ℝ)^exponent d*Real.log (n+8:ℕ)^9

theorem triple_mass_error (d n : ℕ) :
    0 ≤ tripleMass (filtered (d+2)) n-tripleMass primeLog n ∧
    tripleMass (filtered (d+2)) n-tripleMass primeLog n ≤ threshold d n := by
  simpa only [maskedMass,one_mul,term,tripleMass,threshold] using
    (masked_error d (n:=n) (S:=Ioo 0 n) (w:=fun _ => 1) (fun _ h => h)
      (fun _ _ => ⟨zero_le_one,le_rfl⟩))

theorem representation_of_threshold {d n : ℕ} (h : threshold d n < tripleMass (filtered (d+2)) n) :
    HasRepresentation n := (exact_triple_pos_iff n).mp (by linarith only [(triple_mass_error d n).2,h])

#print axioms masked_error
#print axioms representation_of_threshold

end
end Chen39FilteredHyperbola
