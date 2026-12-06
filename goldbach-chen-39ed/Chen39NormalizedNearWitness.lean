import Chen39SharedFiveGeometry

namespace Chen39NormalizedNearWitness

open Finset Chen39RoughWitnessCount
open private Chen39SharedFiveGeometry.prime_mod_six from Chen39SharedFiveGeometry

/-- Remove precisely the common factor of the left and combined right companions from each side. -/
def normalizedProduct (p q : ℕ) : ℕ :=
  let a := p+2
  let m := (q+2)*(q+8)
  let g := a.gcd m
  (p*q*(q+6))*((a/g)*(m/g))

theorem right_companions_coprime {q : ℕ} (hq : q%6=5) : (q+2).Coprime (q+8) := by
  rw [show q+8=6+(q+2) by omega, Nat.coprime_add_self_right,
    show 6=2*3 by decide, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm⟩

private theorem center_coprime {r c : ℕ} (hp : r.Prime) (hr : r%6=5) (hc : c%6=1)
    (hsize : c<5*r) : r.Coprime c := by
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨k,hk⟩
  have hsmall : k<5 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left r h
    omega
  have hm : 5*(k%6)%6=1 := by simpa only [hk,Nat.mul_mod r k 6,hr] using hc
  omega

theorem normalized_of_squarefree_companions {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : (q+6).Prime) (hp6 : p%6=5) (hq6 : q%6=5) (hpL : 40≤p) (hqL : 40≤q)
    (hpU : p≤2*q) (hqU : q≤2*p) (h1 : p≠q) (h2 : p≠q+6)
    (ha : Squarefree (p+2)) (hb : Squarefree (q+2)) (hc : Squarefree (q+8)) :
    Squarefree (normalizedProduct p q) := by
  let m := (q+2)*(q+8)
  let g := (p+2).gcd m
  have hm : Squarefree m := (Nat.squarefree_mul (right_companions_coprime hq6)).mpr ⟨hb,hc⟩
  have hg : 0<g := Nat.gcd_pos_of_pos_left m (by omega)
  have da : (p+2)/g ∣ p+2 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have dm : m/g ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hfiltered : Squarefree (((p+2)/g)*(m/g)) :=
    (Nat.squarefree_mul (Nat.coprime_div_gcd_div_gcd hg)).mpr
      ⟨ha.squarefree_of_dvd da, hm.squarefree_of_dvd dm⟩
  have centers : Squarefree (p*q*(q+6)) := by
    simp only [Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left]
    exact ⟨⟨(Nat.coprime_primes hp ht).mpr h2,(Nat.coprime_primes hq ht).mpr (by omega)⟩,
      ⟨(Nat.coprime_primes hp hq).mpr h1,hp.squarefree,hq.squarefree⟩,ht.squarefree⟩
  have whole : (p*q*(q+6)).Coprime ((p+2)*m) := by
    dsimp only [m]
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    repeat' apply And.intro
    all_goals apply center_coprime <;> first | assumption | omega
  have cop := Nat.Coprime.of_dvd_right (Nat.mul_dvd_mul da dm) whole
  exact (Nat.squarefree_mul cop).mpr ⟨centers,hfiltered⟩

/-- For either endpoint and either shift, one prime square determines one short target interval. -/
def nearSquareBands (U H : ℕ) : Finset ℕ :=
  (U.primesLE ×ˢ range (2*H+13)).image fun z => 2*z.1^2+z.2-(H+16)

theorem original_near_square_cover {p q X H : ℕ} (hn : p+q≤2*X) (hl : p≤q+H) (hr : q≤p+H)
    (hp : chen p) (hq : chen q) (ht : chen (q+6))
    (bad : ¬Squarefree (p+2) ∨ ¬Squarefree (q+2) ∨ ¬Squarefree (q+8)) :
    p+q∈nearSquareBands (Nat.sqrt (2*X+8)) H := by
  have hit {m t c : ℕ} (hX : m+t≤2*X) (h₁ : m≤t+H) (h₂ : t ≤ m+H)
      (hc₁ : 2≤c) (hc₂ : c≤8) (hP : (m+c).primeFactorsList.length≤2)
      (hb : ¬Squarefree (m+c)) : m+t∈nearSquareBands (Nat.sqrt (2*X+8)) H := by
    obtain ⟨s,hs,he⟩ := Chen39TrueSquareBudget.prime_square_of_P2 (by omega : 1 < m+c) hP hb
    have hsU : s≤Nat.sqrt (2*X+8) := Nat.le_sqrt'.mpr (by omega)
    have hn₁ : 2*s^2 ≤ m+t+H+16 := by omega
    apply mem_image.mpr
    refine ⟨(s,m+t+H+16-2*s^2),mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hsU,hs⟩,mem_range.mpr (by omega)⟩,?_⟩
    dsimp only
    omega
  rcases bad with h|h|h
  · exact hit hn hl hr (by decide : 2≤2) (by decide : 2≤8) hp.2 h
  · rw [Nat.add_comm p q]
    exact hit (by omega) hr hl (by decide : 2≤2) (by decide : 2≤8) hq.2 h
  · rw [Nat.add_comm p q]
    exact hit (by omega) hr hl (by decide : 2≤8) (by decide : 8≤8)
      (by simpa only [Nat.add_assoc] using ht.2) h

theorem near_square_band_count (U H : ℕ) :
    (nearSquareBands U H).card ≤ U.primeCounting*(2*H+13) := by
  simpa only [nearSquareBands,card_product,Nat.primesLE_card_eq_primeCounting,card_range]
    using (card_image_le (f := fun z : ℕ×ℕ => 2*z.1^2+z.2-(H+16))
      (s := U.primesLE ×ˢ range (2*H+13)))

theorem original_normalized_or_band {p q X H : ℕ} (hn : p+q≤2*X) (hn6 : (p+q)%6=4)
    (hl : p≤q+H) (hr : q≤p+H) (hpL : 40≤p) (hqL : 40≤q)
    (hpU : p≤2*q) (hqU : q≤2*p) (h1 : p≠q) (h2 : p≠q+6)
    (hp : chen p) (hq : chen q) (ht : chen (q+6)) :
    Squarefree (normalizedProduct p q) ∨ p+q∈nearSquareBands (Nat.sqrt (2*X+8)) H := by
  classical
  have ps := Chen39SharedFiveGeometry.prime_mod_six hp.1 (by omega)
  have qs := Chen39SharedFiveGeometry.prime_mod_six hq.1 (by omega)
  by_cases bad : ¬Squarefree (p+2) ∨ ¬Squarefree (q+2) ∨ ¬Squarefree (q+8)
  · exact Or.inr (original_near_square_cover hn hl hr hp hq ht bad)
  · push Not at bad
    exact Or.inl (normalized_of_squarefree_companions hp.1 hq.1 ht.1 (by omega) (by omega)
      hpL hqL hpU hqU h1 h2 bad.1 bad.2.1 bad.2.2)

#print axioms right_companions_coprime
#print axioms normalized_of_squarefree_companions
#print axioms original_near_square_cover
#print axioms near_square_band_count
#print axioms original_normalized_or_band

end Chen39NormalizedNearWitness
