import ChenTwoPrimeCover

/-! Finite genuine right endpoints for four distinct large prime divisors.
First respect the rows at 5 and 7, then count the damage from each remaining
prime inside that row. All endpoints and finite row counts are kernel checked.
-/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Chen39HigherPrimeCover

open Finset Sol39ChenObstruction
open ChenTwoPrimeCover (Avoids)

def endpoints : Finset ℕ :=
  {5,11,17,23,41,47,53,83,101,107,131,191,227,233,251,257,263,311,
   353,443,461,503,557,563,641,647,653,677,821,857,881,941,947,971,977,1091,1187}

open private ChenTwoPrimeCover.prime_has_P2 ChenTwoPrimeCover.two_primes_have_P2 from ChenTwoPrimeCover

theorem endpoints_verified :
    ∀ q∈endpoints,5≤q ∧ q≤1187 ∧ RightEndpoint q ∧ q%6=5 := by
  intro q hq
  simp only [endpoints,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=7) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=13) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=13) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=19) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=19) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=5) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=5) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=31) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=43) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=7) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=7) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=11) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=11) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=61) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=17) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=13) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=103) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=109) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=109) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=23) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=19) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=139) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=193) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=199) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=229) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=47) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=47) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=241) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=11) (r:=23) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=37) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=37) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=53) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=53) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=271) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=313) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=11) (r:=29) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=71) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=19) (r:=19) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=89) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=11) (r:=41) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=463) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=67) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=101) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=73) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=13) (r:=43) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=113) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=113) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=571) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=643) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=11) (r:=59) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=11) (r:=59) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=131) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=131) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=661) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=97) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=137) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=823) (by decide)⟩,
      by decide,ChenTwoPrimeCover.prime_has_P2 (p:=829) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=859) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=173) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=883) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=127) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=23) (r:=41) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=13) (r:=73) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=13) (r:=73) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=191) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=139) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=11) (r:=89) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=11) (r:=89) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=197) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.prime_has_P2 (p:=1093) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=7) (r:=157) (by decide) (by decide)⟩,by decide⟩
  · exact ⟨by decide,by decide,⟨⟨by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=29) (r:=41) (by decide) (by decide)⟩,
      by decide,ChenTwoPrimeCover.two_primes_have_P2 (p:=5) (r:=239) (by decide) (by decide)⟩,by decide⟩

theorem endpoints_bound {q : ℕ} (hq : q∈endpoints) : q≤1187 :=
  (endpoints_verified q hq).2.1

private def passes {p : ℕ} (a : Option (Fin p)) (q : ℕ) : Prop :=
  match a with
  | none => True
  | some r => Avoids r.val p q

private instance {p : ℕ} (a : Option (Fin p)) (q : ℕ) : Decidable (passes a q) := by
  cases a <;> unfold passes <;> infer_instance

private def row (a : Option (Fin 5)) (b : Option (Fin 7)) : Finset ℕ :=
  endpoints.filter fun q => passes a q ∧ passes b q

private def quota (a : Option (Fin 5)) (b : Option (Fin 7)) : ℕ :=
  4-a.isSome.toNat-b.isSome.toNat

private def rowCap (a : Option (Fin 5)) (b : Option (Fin 7)) : ℕ :=
  ((row a b).card-1)/quota a b

private def killed (S : Finset ℕ) (n p : ℕ) : Finset ℕ :=
  S.filter fun q => ¬Avoids n p q

private theorem quota_pos (a : Option (Fin 5)) (b : Option (Fin 7)) : 0<quota a b := by
  cases a <;> cases b <;> simp [quota]

private theorem row_room :
    ∀ (a : Option (Fin 5)) (b : Option (Fin 7)), 2*quota a b<(row a b).card := by
  decide

private def mediumPrimes : Finset ℕ := {11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197}

private theorem medium_prime_mem :
    ∀ p : Fin 198, 11≤p.val → p.val.Prime → p.val∈mediumPrimes := by decide

private def possibleColliders (q r : ℕ) : Finset ℕ :=
  mediumPrimes.filter fun p => p∣(r-q)/6

private theorem pair_certificate :
    ∀ (a : Option (Fin 5)) (b : Option (Fin 7)) (q : ℕ), q∈row a b →
      ∀ r ∈ row a b, q<r → ∀ p ∈ possibleColliders q r,
        (killed (row a b) q p).card≤rowCap a b ∧
        (killed (row a b) (q+p-2) p).card≤rowCap a b := by
  decide

private theorem rowCap_ge_two (a : Option (Fin 5)) (b : Option (Fin 7)) :
    2≤rowCap a b := by
  apply (Nat.le_div_iff_mul_le (quota_pos a b)).mpr
  have h := row_room a b
  omega

private theorem quota_mul_cap_lt (a : Option (Fin 5)) (b : Option (Fin 7)) :
    quota a b*rowCap a b<(row a b).card := by
  have h := Nat.div_mul_le_self ((row a b).card-1) (quota a b)
  have hr := row_room a b
  rw [Nat.mul_comm]
  change (((row a b).card-1)/quota a b)*quota a b < (row a b).card
  omega

private theorem avoids_congr {p n m q : ℕ} (h : n ≡ m [MOD p]) :
    Avoids n p q ↔ Avoids m p q := by
  have h₀ : n%p=m%p := h
  have h₂ : (n+2)%p=(m+2)%p := h.add_right 2
  simp only [Avoids,h₀,h₂]

private theorem killed_congr {S : Finset ℕ} {p n m : ℕ} (h : n ≡ m [MOD p]) :
    killed S n p=killed S m p := by
  ext q
  simp only [killed,mem_filter,avoids_congr (q:=q) h]

private theorem bound_from_anchor {p n q C : ℕ} {S : Finset ℕ}
    (h11 : 11≤p) (hq : ¬Avoids n p q)
    (hC : (killed S q p).card≤C ∧ (killed S (q+p-2) p).card≤C) :
    (killed S n p).card≤C := by
  simp only [Avoids,not_and_or,not_not] at hq
  rcases hq with h0|h2
  · rw [killed_congr (show n ≡ q [MOD p] from h0.symm)]
    exact hC.1
  · have hn : q+p-2 ≡ n [MOD p] := by
      apply Nat.ModEq.add_right_cancel' 2
      rw [Nat.sub_add_cancel (show 2≤q+p by omega)]
      exact (show q+p ≡ q [MOD p] by simp [Nat.ModEq]).trans h2
    rw [killed_congr hn.symm]
    exact hC.2

private theorem large_inj {p : ℕ} (hp : p.Prime) (h197 : 197<p) :
    Set.InjOn (fun q : ℕ => q%p) (endpoints : Set ℕ) := by
  have no_lt {a b : ℕ} (ha : a∈endpoints) (hb : b∈endpoints) (hab : a<b)
      (he : a%p=b%p) : False := by
    obtain ⟨ha₅,_,_,ha₆⟩ := endpoints_verified a ha
    obtain ⟨_,hbHi,_,hb₆⟩ := endpoints_verified b hb
    obtain ⟨k,hk⟩ : 6∣b-a := Nat.dvd_of_mod_eq_zero (by omega)
    have hD : p∣b-a := (Nat.modEq_iff_dvd' hab.le).mp he
    have hp₆ : ¬p∣6 := fun h => by
      have := Nat.le_of_dvd (by decide : 0<6) h
      omega
    rw [hk] at hD
    have hpK := (hp.dvd_mul.mp hD).resolve_left hp₆
    have hkp : 0<k := by omega
    have := Nat.le_of_dvd hkp hpK
    omega
  intro a ha b hb he
  rcases lt_trichotomy a b with h|h|h
  · exact (no_lt ha hb h he).elim
  · exact h
  · exact (no_lt hb ha h he.symm).elim

private theorem killed_le_two {S : Finset ℕ} {p n : ℕ}
    (hInj : Set.InjOn (fun q : ℕ => q%p) (S : Set ℕ)) :
    (killed S n p).card≤2 := by
  refine (card_le_card_of_injOn (fun q : ℕ => q%p) (t:={n%p,(n+2)%p}) ?_ ?_).trans card_le_two
  · intro q hq
    have h := (mem_filter.mp (mem_coe.mp hq)).2
    simpa only [mem_coe,mem_insert,mem_singleton,Avoids,not_and_or,not_not] using h
  · intro q hq r hr he
    exact hInj (mem_filter.mp (mem_coe.mp hq)).1 (mem_filter.mp (mem_coe.mp hr)).1 he

private theorem killed_le_cap {p n : ℕ} (hp : p.Prime) (h11 : 11≤p)
    (a : Option (Fin 5)) (b : Option (Fin 7)) :
    (killed (row a b) n p).card≤rowCap a b := by
  by_cases h198 : p<198
  · by_contra! hLarge
    let B := killed (row a b) n p
    have hTwo : 2<B.card := (rowCap_ge_two a b).trans_lt hLarge
    have hInj : ¬Set.InjOn (fun q : ℕ => q%p) (B : Set ℕ) := by
      intro hi
      have hh := killed_le_two (n:=n) hi
      have he : killed B n p=B := by
        ext q
        simp [B,killed]
      rw [he] at hh
      exact hTwo.not_ge hh
    have hPair : ∃ q∈B, ∃ r∈B, q<r ∧ q%p=r%p := by
      simp only [Set.InjOn] at hInj
      push Not at hInj
      obtain ⟨q,hq,r,hr,he,hn⟩ := hInj
      rcases lt_or_gt_of_ne hn with h|h
      · exact ⟨q,mem_coe.mp hq,r,mem_coe.mp hr,h,he⟩
      · exact ⟨r,mem_coe.mp hr,q,mem_coe.mp hq,h,he.symm⟩
    obtain ⟨q,hq,r,hr,hqr,he⟩ := hPair
    obtain ⟨hqR,hqN⟩ := mem_filter.mp hq
    have hrR := (mem_filter.mp hr).1
    have hq₆ := (endpoints_verified q (mem_filter.mp hqR).1).2.2.2
    have hr₆ := (endpoints_verified r (mem_filter.mp hrR).1).2.2.2
    obtain ⟨k,hk⟩ : 6∣r-q := Nat.dvd_of_mod_eq_zero (by omega)
    have hDiv : p∣r-q := (Nat.modEq_iff_dvd' hqr.le).mp he
    have hp₆ : ¬p∣6 := fun h => by
      have := Nat.le_of_dvd (by decide : 0<6) h
      omega
    rw [hk] at hDiv
    have hpk := (hp.dvd_mul.mp hDiv).resolve_left hp₆
    have hMem : p∈possibleColliders q r := mem_filter.mpr
      ⟨medium_prime_mem ⟨p,h198⟩ h11 hp,by simpa only [show (r-q)/6=k by omega] using hpk⟩
    exact hLarge.not_ge
      (bound_from_anchor h11 hqN (pair_certificate a b q hqR r hrR hqr p hMem))
  have hInj : Set.InjOn (fun q : ℕ => q%p) (row a b : Set ℕ) :=
    (large_inj hp (by omega)).mono (fun _ h => (mem_filter.mp (mem_coe.mp h)).1)
  exact (killed_le_two hInj).trans (rowCap_ge_two a b)

private theorem large_prime {p : ℕ} (hp : p.Prime) (h5 : 5≤p) (hnot5 : p≠5) (hnot7 : p≠7) : 11≤p := by
  have h6 : p≠6 := fun h => (by decide : ¬(6:ℕ).Prime) (h ▸ hp)
  have h8 : p≠8 := fun h => (by decide : ¬(8:ℕ).Prime) (h ▸ hp)
  have h9 : p≠9 := fun h => (by decide : ¬(9:ℕ).Prime) (h ▸ hp)
  have h10 : p≠10 := fun h => (by decide : ¬(10:ℕ).Prime) (h ▸ hp)
  omega

/-- Four distinct large prime constraints are covered by one genuine right endpoint. -/
theorem choose_avoiding_primes (n : ℕ) (L : Finset ℕ)
    (hPrimes : ∀ ell∈L,ell.Prime ∧ 5≤ell) (hCard : L.card≤4) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧ ∀ ell∈L,Avoids n ell q := by
  let a : Option (Fin 5) := if 5∈L then some ⟨n%5,Nat.mod_lt _ (by decide)⟩ else none
  let b : Option (Fin 7) := if 7∈L then some ⟨n%7,Nat.mod_lt _ (by decide)⟩ else none
  let S := row a b
  let L' := (L.erase 5).erase 7
  have hCount : L'.card≤quota a b := by
    by_cases h5 : 5∈L <;> by_cases h7 : 7∈L
    · have h7' : 7∈L.erase 5 := mem_erase.mpr ⟨by decide,h7⟩
      have hb : quota a b=2 := by simp [quota,a,b,h5,h7]
      rw [hb]
      change ((L.erase 5).erase 7).card≤2
      rw [card_erase_of_mem h7',card_erase_of_mem h5]
      omega
    · have h7' : 7∉L.erase 5 := fun h => h7 (mem_erase.mp h).2
      have hb : quota a b=3 := by simp [quota,a,b,h5,h7]
      rw [hb]
      change ((L.erase 5).erase 7).card≤3
      rw [erase_eq_of_notMem h7',card_erase_of_mem h5]
      omega
    · have hb : quota a b=3 := by simp [quota,a,b,h5,h7]
      rw [hb]
      change ((L.erase 5).erase 7).card≤3
      rw [erase_eq_of_notMem h5,card_erase_of_mem h7]
      omega
    · have hb : quota a b=4 := by simp [quota,a,b,h5,h7]
      rw [hb]
      change ((L.erase 5).erase 7).card≤4
      rwa [erase_eq_of_notMem h5,erase_eq_of_notMem h7]
  let B := L'.biUnion (killed S n)
  have hB : B.card≤L'.card*rowCap a b := calc
    _ ≤ ∑ ell ∈ L',(killed S n ell).card := card_biUnion_le
    _ ≤ ∑ _ell ∈ L',rowCap a b := by
      apply sum_le_sum
      intro ell he
      have h7 := (mem_erase.mp he).1
      obtain ⟨h5,he⟩ := mem_erase.mp (mem_erase.mp he).2
      have hP := hPrimes ell he
      exact killed_le_cap hP.1 (large_prime hP.1 hP.2 h5 h7) a b
    _ = _ := by simp
  have hLess : B.card<S.card :=
    (hB.trans (Nat.mul_le_mul_right _ hCount)).trans_lt (quota_mul_cap_lt a b)
  obtain ⟨q,hq,hNot⟩ := exists_mem_notMem_of_card_lt_card hLess
  obtain ⟨hqE,hq5,hq7⟩ := mem_filter.mp hq
  obtain ⟨_,_,hRight,hSix⟩ := endpoints_verified q hqE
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

open private ChenTwoPrimeCover.not_dvd_left_product from ChenTwoPrimeCover

/-- Coprimality of the actual two left forms, allowing powers in the modulus. -/
theorem choose_large_target_coprime {n d : ℕ} (hd : 0<d) (hn : n%6=4) (hBig : 1187≤n)
    (hCard : (d.primeFactors.filter fun ell => 5≤ell).card≤4) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧ q≤n ∧ ((n-q)*(n-q+2)).Coprime d := by
  let L := d.primeFactors.filter fun ell => 5≤ell
  have hPrimes (ell : ℕ) (he : ell∈L) : ell.Prime ∧ 5≤ell :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  obtain ⟨q,hq,hRight,hSix,hAvoid⟩ := choose_avoiding_primes n L hPrimes hCard
  have hLe := (endpoints_bound hq).trans hBig
  refine ⟨q,hq,hRight,hSix,hLe,?_⟩
  apply Nat.coprime_of_dvd'
  intro ell hp hDvd hDivD
  by_cases hLarge : 5≤ell
  · have he : ell∈L := mem_filter.mpr ⟨hp.mem_primeFactors hDivD hd.ne',hLarge⟩
    exact (ChenTwoPrimeCover.not_dvd_left_product hLe hp (hAvoid ell he) hDvd).elim
  · have h4 : ell≠4 := fun h => (by decide : ¬(4:ℕ).Prime) (h ▸ hp)
    have hSmall : ell=2 ∨ ell=3 := by have := hp.two_le; omega
    have hLeft : (n-q)%6=5 := by omega
    rcases hp.dvd_mul.mp hDvd with h|h <;> rw [Nat.dvd_iff_mod_eq_zero] at h <;>
      rcases hSmall with rfl|rfl <;> omega

/-- A genuine bounded right endpoint and a compatible left class five modulo six. -/
theorem choose_admissible_left {n d : ℕ} (hd : 0<d) (hn : n%6=4)
    (hCard : (d.primeFactors.filter fun ell => 5≤ell).card≤4) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧
      ∃ a : ℕ, a%6=5 ∧ (a+q)%d=n%d ∧ (a*(a+2)).Coprime d := by
  let m := n+7122*d
  have hm : m%d=n%d := by simp [m,Nat.mul_comm]
  have hm₆ : m%6=4 := by dsimp only [m]; omega
  obtain ⟨q,hq,hRight,hSix,hLe,hCo⟩ :=
    choose_large_target_coprime hd hm₆ (by dsimp only [m]; omega) hCard
  refine ⟨q,hq,hRight,hSix,m-q,by omega,?_,hCo⟩
  rwa [Nat.sub_add_cancel hLe]

/-- The same conclusion in the reduced representative modulo d. -/
theorem choose_target_residue {n d : ℕ} (hd : 0<d) (hn : n%6=4)
    (hCard : (d.primeFactors.filter fun ell => 5≤ell).card≤4) :
    ∃ q∈endpoints, RightEndpoint q ∧ q%6=5 ∧
      ∃ a<d,(a+q)%d=n%d ∧ (a*(a+2)).Coprime d := by
  obtain ⟨q,hq,hRight,hSix,a₀,_,hTarget,hCo⟩ := choose_admissible_left hd hn hCard
  let a := a₀%d
  have ha : a ≡ a₀ [MOD d] := Nat.mod_modEq _ _
  have hSum : a+q ≡ n [MOD d] := (ha.add_right q).trans hTarget
  have hCoprime : (a*(a+2)).Coprime d := by
    unfold Nat.Coprime
    rw [(ha.mul (ha.add_right 2)).gcd_eq]
    exact hCo
  exact ⟨q,hq,hRight,hSix,a,Nat.mod_lt _ hd,hSum,hCoprime⟩

#print axioms endpoints_verified
#print axioms choose_avoiding_primes
#print axioms choose_admissible_left
#print axioms choose_target_residue

end Chen39HigherPrimeCover
