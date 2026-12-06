import Chen39FivePrimeCoverData
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Lean.Elab.Tactic.Omega

/-! True five-prime residue coverage. A binary histogram certificate
bounds each modulus in the 48 actual rows. All finite arithmetic is
checked by kernel reduction and the transfer uses the literal original window.
-/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Chen39FivePrimeCover

open Finset
open scoped Classical


private def passes {p : ℕ} (a : Option (Fin p)) (q : ℕ) : Prop :=
  match a with
  | none => True
  | some r => Avoids r.val p q

private instance {p : ℕ} (a : Option (Fin p)) (q : ℕ) : Decidable (passes a q) := by
  cases a <;> unfold passes <;> infer_instance


private def rowList (a : Option (Fin 5)) (b : Option (Fin 7)) : List ℕ :=
  pointList.filter fun q => decide (passes a q ∧ passes b q)

private def row (a : Option (Fin 5)) (b : Option (Fin 7)) : Finset ℕ :=
  endpoints.filter fun q => passes a q ∧ passes b q

private theorem row_list_to_finset (a : Option (Fin 5)) (b : Option (Fin 7)) :
    (rowList a b).toFinset=row a b := by
  rw [rowList,List.toFinset_filter]
  simp only [decide_eq_true_eq,row,endpoints]

private theorem row_list_nodup (a : Option (Fin 5)) (b : Option (Fin 7)) :
    (rowList a b).Nodup := pointList_nodup.filter _

private theorem row_card (a : Option (Fin 5)) (b : Option (Fin 7)) :
    (row a b).card=(rowList a b).length := by
  rw [←row_list_to_finset,List.toFinset_card_of_nodup (row_list_nodup a b)]

private def quota (a : Option (Fin 5)) (b : Option (Fin 7)) : ℕ :=
  5-a.isSome.toNat-b.isSome.toNat

private structure Capacity where
  base : ℕ
  eleven : ℕ
  thirteen : ℕ
  seventeen : ℕ
  nineteen : ℕ

private def profiles : Array Capacity := #[
  ⟨13,25,25,17,16⟩,
  ⟨11,20,17,12,11⟩,
  ⟨10,18,18,15,11⟩,
  ⟨9,17,13,9,10⟩,
  ⟨8,15,14,12,9⟩,
  ⟨9,18,19,13,13⟩,
  ⟨13,22,21,14,13⟩,
  ⟨13,21,24,15,15⟩,
  ⟨10,18,19,13,10⟩,
  ⟨8,15,13,9,7⟩,
  ⟨7,14,15,10,7⟩,
  ⟨7,12,9,7,7⟩,
  ⟨7,12,12,8,6⟩,
  ⟨7,14,13,9,9⟩,
  ⟨10,16,16,11,9⟩,
  ⟨10,15,17,12,9⟩,
  ⟨6,9,8,7,6⟩,
  ⟨5,8,7,5,5⟩,
  ⟨5,6,6,6,6⟩,
  ⟨4,6,5,3,4⟩,
  ⟨4,5,4,5,5⟩,
  ⟨5,7,7,5,5⟩,
  ⟨5,9,7,6,5⟩,
  ⟨6,9,8,7,6⟩,
  ⟨10,18,19,13,10⟩,
  ⟨8,15,13,9,8⟩,
  ⟨8,14,15,10,8⟩,
  ⟨7,12,9,7,7⟩,
  ⟨7,12,12,8,6⟩,
  ⟨7,14,13,9,9⟩,
  ⟨10,16,16,11,9⟩,
  ⟨10,15,17,12,9⟩,
  ⟨10,21,18,13,13⟩,
  ⟨9,17,14,10,10⟩,
  ⟨7,16,14,12,9⟩,
  ⟨7,14,10,9,8⟩,
  ⟨6,13,10,9,7⟩,
  ⟨9,15,14,10,10⟩,
  ⟨10,18,14,12,10⟩,
  ⟨10,18,17,12,12⟩,
  ⟨8,16,14,10,10⟩,
  ⟨6,10,10,7,7⟩,
  ⟨6,10,10,10,8⟩,
  ⟨5,8,8,5,6⟩,
  ⟨5,10,8,9,7⟩,
  ⟨6,12,11,7,8⟩,
  ⟨7,16,12,9,9⟩,
  ⟨7,16,14,9,9⟩
]

private def rowIndex {p : ℕ} (a : Option (Fin p)) : ℕ :=
  match a with
  | none => 0
  | some r => r.val+1

private def profile (a : Option (Fin 5)) (b : Option (Fin 7)) : Capacity :=
  profiles.getD (8*rowIndex a+rowIndex b) ⟨0,0,0,0,0⟩

private def Capacity.cap (c : Capacity) (p : ℕ) : ℕ :=
  if p=11 then c.eleven else if p=13 then c.thirteen else
    if p=17 then c.seventeen else if p=19 then c.nineteen else c.base

private def Capacity.surcharge (c : Capacity) (p : ℕ) : ℕ := c.cap p-c.base

private def exceptional : Finset ℕ := {11,13,17,19}

def mediumPrimes : List ℕ := [
  11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327
]

private def half (parity : ℕ) (xs : List ℕ) : List ℕ :=
  (xs.filter fun x => x%2==parity).map (·/2)

def histogramOK (cap : ℕ) : ℕ → List ℕ → Bool
  | 0, xs => decide (xs.length≤cap)
  | fuel+1, xs =>
    if xs.length≤cap then true else
      histogramOK cap fuel (half 0 xs) && histogramOK cap fuel (half 1 xs)

private theorem count_half (xs : List ℕ) (r : ℕ) :
    (half (r%2) xs).countP (·==r/2)=xs.countP (·==r) := by
  rw [half,List.countP_map,List.countP_filter]
  apply List.countP_congr
  intro x _
  simp only [Function.comp_apply,Bool.and_eq_true,beq_iff_eq]
  omega

private theorem histogram_sound {cap fuel : ℕ} {xs : List ℕ}
    (h : histogramOK cap fuel xs=true) (r : ℕ) : xs.countP (·==r)≤cap := by
  induction fuel generalizing xs r with
  | zero =>
    exact List.countP_le_length.trans (of_decide_eq_true h)
  | succ f ih =>
    by_cases hs : xs.length≤cap
    · exact List.countP_le_length.trans hs
    have hBoth := Bool.and_eq_true_iff.mp (show
      (histogramOK cap f (half 0 xs) && histogramOK cap f (half 1 xs))=true from by
        simpa only [histogramOK,ite_eq_right hs] using h)
    rw [←count_half xs r]
    have hr : r%2=0 ∨ r%2=1 := by omega
    rcases hr with h₀|h₁
    · rw [h₀]
      exact ih hBoth.1 _
    · rw [h₁]
      exact ih hBoth.2 _

def residues (p : ℕ) (xs : List ℕ) : List ℕ :=
  xs.flatMap fun q => [q%p,(q+p-2)%p]

private theorem shifted_residue {p q n : ℕ} (hp : 2≤p) :
    (q+p-2)%p=n%p ↔ q%p=(n+2)%p := by
  change q+p-2 ≡ n [MOD p] ↔ q ≡ n+2 [MOD p]
  have he : q+p-2+2=q+p := by omega
  have hh : q+p ≡ q [MOD p] := by simp [Nat.ModEq]
  constructor
  · intro h
    have ht := h.add_right 2
    rw [he] at ht
    exact hh.symm.trans ht
  · intro h
    apply Nat.ModEq.add_right_cancel' 2
    rw [he]
    exact hh.trans h

private theorem residue_count {p : ℕ} (hp : 11≤p) (n : ℕ) (xs : List ℕ) :
    (residues p xs).countP (·==n%p) =
      xs.countP (fun q => decide (¬Avoids n p q)) := by
  have hNe : n%p≠(n+2)%p := by
    intro h
    have hd : p∣(n+2)-n := (Nat.modEq_iff_dvd' (show n≤n+2 by omega)).mp h
    rw [show n+2-n=2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [residues,List.flatMap_cons,List.countP_append,List.countP_cons,List.countP_singleton]
    change _ + (residues p xs).countP (·==n%p)=_
    rw [ih,List.countP_cons]
    simp only [beq_iff_eq,shifted_residue (show 2≤p by omega),Avoids]
    by_cases h₀ : q%p=n%p <;> by_cases h₂ : q%p=(n+2)%p
    · exact (hNe (h₀.symm.trans h₂)).elim
    · simp [h₀,hNe,Nat.add_comm]
    · simp [h₂,hNe.symm,Nat.add_comm]
    · simp [h₀,h₂]

private theorem killed_count {p : ℕ} (hp : 11≤p) (n : ℕ) {xs : List ℕ}
    (hDistinct : xs.Nodup) :
    (killed xs.toFinset n p).card=(residues p xs).countP (·==n%p) := by
  rw [residue_count hp,List.countP_eq_length_filter]
  rw [←List.toFinset_card_of_nodup (hDistinct.filter _)]
  simp only [List.toFinset_filter,decide_eq_true_eq,killed]

private def heavyPrimes : List ℕ := [11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,109,127,137,149,151,157,173,419]

def lightPrimes : List ℕ :=
  mediumPrimes.filter (fun p => decide (p∉heavyPrimes))

def lightPart (i : ℕ) : List ℕ :=
  (lightPrimes.drop (8*i)).take 8

def rowsOK (a : Option (Fin 5)) (b : Option (Fin 7)) : Prop :=
  let c := profile a b
  let xs := rowList a b
  4≤c.base ∧ quota a b*c.base+(∑ p ∈ exceptional,c.surcharge p)<xs.length ∧
    heavyPrimes.all (fun p => histogramOK (c.cap p) 11 (residues p xs))=true

private instance (a : Option (Fin 5)) (b : Option (Fin 7)) : Decidable (rowsOK a b) := by
  unfold rowsOK
  infer_instance

structure NumericalCertificate : Prop where
  medium : ∀ p : Fin 1348, 11≤p.val → p.val.Prime → p.val∈mediumPrimes
  light : lightPrimes.all (fun p => histogramOK 4 11 (residues p pointList))=true
  rows : ∀ (a : Option (Fin 5)) (b : Option (Fin 7)), rowsOK a b

private theorem large_inj {p : ℕ} (hp : p.Prime) (hBig : 1347<p) :
    Set.InjOn (fun q : ℕ => q%p) (endpoints : Set ℕ) := by
  have impossible {a b : ℕ} (ha : a∈endpoints) (hb : b∈endpoints) (hab : a<b)
      (he : a%p=b%p) : False := by
    obtain ⟨ha₅,_,_,ha₆⟩ := endpoints_verified ha
    obtain ⟨_,hbHi,_,hb₆⟩ := endpoints_verified hb
    obtain ⟨k,hk⟩ : 6∣b-a := Nat.dvd_of_mod_eq_zero (by omega)
    have hD : p∣b-a := (Nat.modEq_iff_dvd' hab.le).mp he
    have hp₆ : ¬p∣6 := fun h => by
      have := Nat.le_of_dvd (by decide : 0<6) h
      omega
    rw [hk] at hD
    have hpK := (hp.dvd_mul.mp hD).resolve_left hp₆
    have := Nat.le_of_dvd (show 0<k by omega) hpK
    omega
  intro a ha b hb he
  rcases lt_trichotomy a b with h|h|h
  · exact (impossible ha hb h he).elim
  · exact h
  · exact (impossible hb ha h he.symm).elim

private theorem killed_budget (certificate : NumericalCertificate) {p n : ℕ} (hp : p.Prime) (h11 : 11≤p)
    (a : Option (Fin 5)) (b : Option (Fin 7)) :
    (killed (row a b) n p).card≤(profile a b).base+(profile a b).surcharge p := by
  let c := profile a b
  obtain ⟨hc,_,hRows⟩ := certificate.rows a b
  by_cases hm : p<1348
  · by_cases hh : p∈heavyPrimes
    · have h := List.all_eq_true.mp hRows p hh
      have hCount := histogram_sound h (n%p)
      rw [←row_list_to_finset,killed_count h11 n (row_list_nodup a b)]
      exact hCount.trans (by dsimp only [Capacity.surcharge]; omega)
    · have hMed : p∈mediumPrimes := certificate.medium ⟨p,hm⟩ h11 hp
      have he : p∈mediumPrimes.filter (fun p => decide (p∉heavyPrimes)) :=
        List.mem_filter.mpr ⟨hMed,decide_eq_true_eq.mpr hh⟩
      have h := List.all_eq_true.mp certificate.light p he
      have hCount := histogram_sound h (n%p)
      have hSub : killed (row a b) n p⊆killed endpoints n p := by
        intro q hq
        obtain ⟨hRow,hBad⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨(mem_filter.mp hRow).1,hBad⟩
      have hUpper : (killed endpoints n p).card≤4 :=
        (killed_count h11 n pointList_nodup).trans_le hCount
      exact (card_le_card hSub).trans (hUpper.trans (hc.trans (Nat.le_add_right _ _)))
  · have hInj : Set.InjOn (fun q : ℕ => q%p) (row a b : Set ℕ) :=
      (large_inj hp (by omega)).mono fun _ h => (mem_filter.mp (mem_coe.mp h)).1
    exact (killed_le_two hInj).trans
      (((by decide : 2≤4).trans hc).trans (Nat.le_add_right _ _))

private theorem surcharge_sum (c : Capacity) (L : Finset ℕ) :
    (∑ p ∈ L,c.surcharge p)≤∑ p ∈ exceptional,c.surcharge p := by
  have hZero (p : ℕ) (h : p∉exceptional) : c.surcharge p=0 := by
    simp only [exceptional,mem_insert,mem_singleton,not_or] at h
    simp [Capacity.surcharge,Capacity.cap,h.1,h.2.1,h.2.2.1,h.2.2.2]
  have hEq : (∑ p ∈ L.filter (·∈exceptional),c.surcharge p)=∑ p ∈ L,c.surcharge p :=
    sum_subset (filter_subset ..)
      (fun p hp hn => hZero p (fun he => hn (mem_filter.mpr ⟨hp,he⟩)))
  rw [←hEq]
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
    (fun p _ _ => Nat.zero_le _)

/-- A single genuine right endpoint covers five distinct prime constraints. -/
theorem choose_avoiding_primes_of (certificate : NumericalCertificate) (n : ℕ) (L : Finset ℕ)
    (hPrimes : ∀ ell∈L,ell.Prime ∧ 5≤ell) (hCard : L.card≤5) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧ ∀ ell∈L,Avoids n ell q := by
  let a : Option (Fin 5) := if 5∈L then some ⟨n%5,Nat.mod_lt _ (by decide)⟩ else none
  let b : Option (Fin 7) := if 7∈L then some ⟨n%7,Nat.mod_lt _ (by decide)⟩ else none
  let S := row a b
  let c := profile a b
  let L' := (L.erase 5).erase 7
  have hCount : L'.card≤quota a b := by
    by_cases h5 : 5∈L <;> by_cases h7 : 7∈L
    · have h7' : 7∈L.erase 5 := mem_erase.mpr ⟨by decide,h7⟩
      have hb : quota a b=3 := by simp [quota,a,b,h5,h7]
      rw [hb]
      change ((L.erase 5).erase 7).card≤3
      rw [card_erase_of_mem h7',card_erase_of_mem h5]
      omega
    · have h7' : 7∉L.erase 5 := fun h => h7 (mem_erase.mp h).2
      have hb : quota a b=4 := by simp [quota,a,b,h5,h7]
      rw [hb]
      change ((L.erase 5).erase 7).card≤4
      rw [erase_eq_of_notMem h7',card_erase_of_mem h5]
      omega
    · have hb : quota a b=4 := by simp [quota,a,b,h5,h7]
      rw [hb]
      change ((L.erase 5).erase 7).card≤4
      rw [erase_eq_of_notMem h5,card_erase_of_mem h7]
      omega
    · have hb : quota a b=5 := by simp [quota,a,b,h5,h7]
      rw [hb]
      change ((L.erase 5).erase 7).card≤5
      rwa [erase_eq_of_notMem h5,erase_eq_of_notMem h7]
  let B := L'.biUnion (killed S n)
  have hB : B.card≤quota a b*c.base+∑ p ∈ exceptional,c.surcharge p := calc
    _ ≤ ∑ ell ∈ L',(killed S n ell).card := card_biUnion_le
    _ ≤ ∑ ell ∈ L', (c.base+c.surcharge ell) := by
      apply sum_le_sum
      intro ell he
      have h7 := (mem_erase.mp he).1
      obtain ⟨h5,he⟩ := mem_erase.mp (mem_erase.mp he).2
      have hP := hPrimes ell he
      exact killed_budget certificate hP.1 (large_prime hP.1 hP.2 h5 h7) a b
    _ = L'.card*c.base+∑ ell ∈ L',c.surcharge ell := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hCount) (surcharge_sum c L')
  have hLess : B.card<S.card := by
    rw [row_card]
    exact hB.trans_lt (certificate.rows a b).2.1
  obtain ⟨q,hq,hNot⟩ := exists_mem_notMem_of_card_lt_card hLess
  obtain ⟨hqE,hq5,hq7⟩ := mem_filter.mp hq
  obtain ⟨_,_,hRight,hSix⟩ := endpoints_verified hqE
  refine ⟨q,hqE,hRight,hSix,?_⟩
  intro ell he
  by_cases h5 : ell=5
  · subst ell
    have ha : Avoids (n%5) 5 q := by simpa only [a,he,ite_eq_left,passes] using hq5
    exact (avoids_congr (Nat.mod_modEq n 5)).mp ha
  by_cases h7 : ell=7
  · subst ell
    have hb : Avoids (n%7) 7 q := by simpa only [b,he,ite_eq_left,passes] using hq7
    exact (avoids_congr (Nat.mod_modEq n 7)).mp hb
  by_contra hBad
  have hM : ell∈L' := mem_erase.mpr ⟨h7,mem_erase.mpr ⟨h5,he⟩⟩
  exact hNot (mem_biUnion.mpr ⟨ell,hM,mem_filter.mpr ⟨hq,hBad⟩⟩)

theorem choose_large_target_coprime_of (certificate : NumericalCertificate) {n d : ℕ} (hd : 0<d) (hn : n%6=4) (hBig : 8087≤n)
    (hCard : (d.primeFactors.filter fun ell => 5≤ell).card≤5) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧ q≤n ∧ ((n-q)*(n-q+2)).Coprime d := by
  let L := d.primeFactors.filter fun ell => 5≤ell
  have hPrimes (ell : ℕ) (he : ell∈L) : ell.Prime ∧ 5≤ell :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  obtain ⟨q,hq,hRight,hSix,hAvoid⟩ := choose_avoiding_primes_of certificate n L hPrimes hCard
  have hLe := (endpoints_bound hq).trans hBig
  refine ⟨q,hq,hRight,hSix,hLe,?_⟩
  apply Nat.coprime_of_dvd'
  intro ell hp hDvd hDivD
  by_cases hLarge : 5≤ell
  · have he : ell∈L := mem_filter.mpr ⟨hp.mem_primeFactors hDivD hd.ne',hLarge⟩
    exact (not_dvd_left_product hLe hp (hAvoid ell he) hDvd).elim
  · have h4 : ell≠4 := fun h => (by decide : ¬(4:ℕ).Prime) (h ▸ hp)
    have hSmall : ell=2 ∨ ell=3 := by have := hp.two_le; omega
    have hLeft : (n-q)%6=5 := by omega
    rcases hp.dvd_mul.mp hDvd with h|h <;> rw [Nat.dvd_iff_mod_eq_zero] at h <;>
      rcases hSmall with rfl|rfl <;> omega

theorem choose_admissible_left_of (certificate : NumericalCertificate) {n d : ℕ} (hd : 0<d) (hn : n%6=4)
    (hCard : (d.primeFactors.filter fun ell => 5≤ell).card≤5) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧
      ∃ a : ℕ, a%6=5 ∧ (a+q)%d=n%d ∧ (a*(a+2)).Coprime d := by
  let m := n+48522*d
  have hm : m%d=n%d := by simp [m,Nat.mul_comm]
  have hm₆ : m%6=4 := by dsimp only [m]; omega
  obtain ⟨q,hq,hRight,hSix,hLe,hCo⟩ :=
    choose_large_target_coprime_of certificate hd hm₆ (by dsimp only [m]; omega) hCard
  refine ⟨q,hq,hRight,hSix,m-q,by omega,?_,hCo⟩
  rwa [Nat.sub_add_cancel hLe]

theorem choose_target_residue_of (certificate : NumericalCertificate) {n d : ℕ} (hd : 0<d) (hn : n%6=4)
    (hCard : (d.primeFactors.filter fun ell => 5≤ell).card≤5) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧
      ∃ a<d,(a+q)%d=n%d ∧ (a*(a+2)).Coprime d := by
  obtain ⟨q,hq,hRight,hSix,a₀,_,hTarget,hCo⟩ := choose_admissible_left_of certificate hd hn hCard
  let a := a₀%d
  have ha : a ≡ a₀ [MOD d] := Nat.mod_modEq _ _
  have hSum : a+q ≡ n [MOD d] := (ha.add_right q).trans hTarget
  have hCoprime : (a*(a+2)).Coprime d := by
    unfold Nat.Coprime
    rw [(ha.mul (ha.add_right 2)).gcd_eq]
    exact hCo
  exact ⟨q,hq,hRight,hSix,a,Nat.mod_lt _ hd,hSum,hCoprime⟩


#print axioms choose_avoiding_primes_of
#print axioms choose_target_residue_of

end Chen39FivePrimeCover
