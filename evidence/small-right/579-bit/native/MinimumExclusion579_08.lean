import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 5000
set_option exponentiation.threshold 1500

private def target : Nat := 3*2^578+243328949982183448322675071144176662284502647976413946716942433165403122886190374452040792913611854671221120716892080864572012979356501166652173321407308910324

private def binPow {A : Type} [Monoid A] (a : A) (e : Nat) : Nat → A
  | 0 => 1
  | k+1 => if e=0 then 1 else
    let h := binPow a (e/2) k
    if e%2=0 then h*h else h*h*a

private lemma binPow_eq {A : Type} [Monoid A] (a : A) (k e : Nat)
    (he : e<2^k) : binPow a e k = a^e := by
  induction k generalizing e with
  | zero =>
    have ez : e=0 := by simpa using he
    simp [binPow,ez]
  | succ k ih =>
    rw [pow_succ (2 : Nat) k] at he
    have hr : e/2 < 2^k := by omega
    by_cases ez : e=0
    · simp [binPow,ez]
    · rw [binPow, ite_eq_right ez, ih (e/2) hr]
      rcases Nat.mod_two_eq_zero_or_one e with ev | od
      · rw [ite_eq_left ev]
        conv_rhs => rw [show e=e/2*2 by omega, pow_mul, sq]
      · rw [ite_eq_right (by omega : ¬ e%2=0)]
        conv_rhs => rw [show e=e/2*2+1 by omega, pow_succ, pow_mul, sq]

private def ft (n : Nat) : Bool := decide (binPow (2 : ZMod n) (n-1) 600 = 1)
private def bigPrime (v : Nat) : Prop := v.Prime ∧ 1000000000 < v ∧ v<2^600
private lemma ftOK (v : Nat) (h : bigPrime v) : ft v = true := by
  rcases h with ⟨pr,lo,hi⟩
  let _ : Fact v.Prime := ⟨pr⟩
  apply decide_eq_true
  rw [binPow_eq _ _ _ (by omega)]
  apply ZMod.pow_card_sub_one_eq_one
  intro hz
  have hdiv := (ZMod.natCast_eq_zero_iff 2 v).mp (by simpa using hz)
  have := Nat.le_of_dvd (by decide : 0<2) hdiv
  omega


private lemma quotient_prime (v s : Nat) (hs : 1<s) (hd : s ∣ v) (hv : 1<v/s)
    (h : v.primeFactorsList.length≤2) : (v/s).Prime := by
  have hprod : s*(v/s)=v := Nat.mul_div_cancel' hd
  have he := (Nat.perm_primeFactorsList_mul (by omega : s≠0) (by omega : v/s≠0)).length_eq
  rw [hprod,List.length_append] at he
  have hsa : s.primeFactorsList.length≠0 := fun hz =>
    ((Nat.primeFactorsList_ne_nil s).2 hs) (List.length_eq_zero_iff.mp hz)
  have hquot : (v/s).primeFactorsList.length≤1 := by omega
  obtain ⟨b,hb⟩ : ∃ b : Nat,(v/s).primeFactorsList=[b] := by
    cases hh : (v/s).primeFactorsList with
    | nil => exact False.elim (((Nat.primeFactorsList_ne_nil _).2 hv) hh)
    | cons b tl =>
      cases tl with
      | nil => exact ⟨b,rfl⟩
      | cons c rest => simp [hh] at hquot
  have pp : b.Prime := Nat.prime_of_mem_primeFactorsList (n:=v/s) (by simp [hb])
  have eq := Nat.prod_primeFactorsList (by omega : v/s≠0)
  rw [hb] at eq
  have eb : b=v/s := by simpa using eq
  exact eb ▸ pp

private def loose (n : Nat) : Bool := if 1000000000<n ∧ n<2^600 then ft n else true
private lemma looseOK (n : Nat) (h : n.Prime) : loose n=true := by
  unfold loose
  split
  · rename_i hh
    exact ftOK n ⟨h,hh⟩
  · rfl

private def divTest (v s : Nat) : Bool :=
  if 1<s ∧ v%s=0 ∧ 1<v/s then loose (v/s) else true
private lemma divTestOK (v s : Nat) (h : v.primeFactorsList.length≤2) : divTest v s=true := by
  unfold divTest
  split
  · rename_i hh
    exact looseOK _ (quotient_prime v s hh.1 (Nat.dvd_of_mod_eq_zero hh.2.1) hh.2.2 h)
  · rfl

private def splits : List Nat := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,83,89,107,109,127,131,149,223,263,277,337,349,353,367,383,521,577,1061,1327,1873,9719,11827,14621,26083,31151,78853,159721,258407,902311,1365877,26296013,31615543,63237017,101491297,1553831563,4873013683,10967811937,15305356331,1797218996311,2441553959544317,21880692497728754769119]
private def light (w n : Nat) : Bool := decide (n≤w ∨ Nat.Coprime n w)
private lemma lightOK {w n : Nat} (hw : 0<w) (hp : n.Prime) : light w n=true := by
  apply decide_eq_true
  rcases le_or_gt n w with h | h
  · exact Or.inl h
  · exact Or.inr (Nat.coprime_of_lt_prime hw.ne' h hp)

private def anchorSmooth (n : Nat) : Bool := if n≤3000 then true else decide (n.Coprime (Nat.factorial 3000))
private lemma anchorSmoothOK (n : Nat) (h : n.Prime) : anchorSmooth n=true := by
  unfold anchorSmooth
  split
  · rfl
  · rename_i hn
    exact decide_eq_true (h.coprime_iff_not_dvd.mpr (fun hd => hn (h.dvd_factorial.mp hd)))

private def froz (q : Nat) : Prop :=
  (target-q).Prime ∧ (target-q+2).primeFactorsList.length≤2 ∧ q.Prime ∧
  (q+2).primeFactorsList.length≤2 ∧ (q+6).Prime ∧ (q+8).primeFactorsList.length≤2

@[inline] private def trio (w q : Nat) : Bool :=
  light w q && light w (q+6) && light w (target-q)

private def admiss (q : Nat) : Bool :=
  trio 30 q && trio 1001 q && trio 7429 q &&
  anchorSmooth (target-q) &&
  decide (q.Prime ∧ (q+6).Prime ∧ (q+2).primeFactorsList.length≤2 ∧
    (q+8).primeFactorsList.length≤2) &&
  loose (target-q) && splits.all (divTest (target-q+2))

private lemma admissOK {q : Nat} (h : froz q) : admiss q=true := by
  rcases h with ⟨pa,pe,qa,qe,ra,re⟩
  have tr {w : Nat} (hw : 0<w) : trio w q=true := by
    simp [trio,lightOK hw qa,lightOK hw ra,lightOK hw pa]
  have right : decide (q.Prime ∧ (q+6).Prime ∧ (q+2).primeFactorsList.length≤2 ∧
    (q+8).primeFactorsList.length≤2)=true := decide_eq_true ⟨qa,ra,qe,re⟩
  have ss : splits.all (divTest (target-q+2))=true :=
    List.all_eq_true.mpr fun s _ => divTestOK _ s pe
  simp [admiss,tr (by decide : 0<30),tr (by decide : 0<1001),tr (by decide : 0<7429),
    anchorSmoothOK _ pa,right,looseOK _ pa,ss]
private def noHit (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | k+1 => if f (lo+k) then false else noHit f lo k

private lemma noHit_sound (f : Nat → Bool) (lo len : Nat) (h : noHit f lo len=true) :
    ∀ i<len, f (lo+i)=false := by
  induction len with
  | zero => omega
  | succ k ih =>
    intro i hi
    cases he : f (lo+k) with
    | true => simp [noHit,he] at h
    | false =>
      have h' : noHit f lo k=true := by simpa [noHit,he] using h
      by_cases small : i<k
      · exact ih h' i small
      · obtain rfl : i=k := by omega
        exact he


private def limit : Nat := 472079087
private def packed (k : Nat) : Bool :=
  (decide (30*k+17<limit) && admiss (30*k+17)) ||
    (decide (30*k+23<limit) && admiss (30*k+23))

private lemma prime_units {v : Nat} (h : v.Prime) (hv : 5<v) :
    v%2≠0 ∧ v%3≠0 ∧ v%5≠0 := by
  have clean (r : Nat) (hr : r.Prime) (hvr : r<v) : v%r≠0 := by
    intro hz
    rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hz) with e|e
    · exact hr.ne_one e
    · omega
  exact ⟨clean 2 (by decide) (by omega),clean 3 (by decide) (by omega),clean 5 (by decide) hv⟩

private lemma in_row (q : Nat) (hit : froz q) (hb : 30<q) (hc : q<limit) :
    q%30=17 ∨ q%30=23 := by
  rcases hit with ⟨pp,_,pq,_,pr,_⟩
  have nts : target%30=16 := by native_decide
  have nbig : limit+6<target := by native_decide
  obtain ⟨a2,a3,a5⟩:=prime_units pq (by omega)
  obtain ⟨b2,b3,b5⟩:=prime_units pr (by omega)
  obtain ⟨c2,c3,c5⟩:=prime_units pp (by omega)
  have bd : q%30<30 := Nat.mod_lt q (by decide)
  interval_cases he : q%30 <;> omega

private lemma smallC : noHit admiss 0 31=true := by native_decide
private def firstBlock : Nat := 12800000
private def endBlock : Nat := 14400000
private lemma chunkC : noHit packed firstBlock (endBlock-firstBlock)=true := by native_decide
example (q : Nat) (hit : froz q) (hc : q<limit)
    (hlo : firstBlock≤q/30) (hhi : q/30<endBlock) : False := by
  have yes:=admissOK hit
  by_cases hq : q<31
  · have sk:=noHit_sound _ _ _ smallC q hq
    simp [yes] at sk
  · have width : q/30-firstBlock < endBlock-firstBlock := by omega
    have sk:=noHit_sound _ _ _ chunkC (q/30-firstBlock) width
    rw [show firstBlock+(q/30-firstBlock)=q/30 by omega] at sk
    rcases in_row q hit (by omega) hc with h|h
    · have eq : 30*(q/30)+17=q := by omega
      simp [packed,eq,hc,yes] at sk
    · have eq : 30*(q/30)+23=q := by omega
      simp [packed,eq,hc,yes] at sk
