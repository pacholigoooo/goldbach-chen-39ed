import Chen39TrueSquareBudget
import Chen39AffinePairTest

namespace Chen39SharedFiveGeometry

open Chen39RoughWitnessCount Finset

/-- The actual B progression with comparable summands, in either orientation. -/
structure BalancedB (p q u v : ℕ) : Prop where
  p_prime : p.Prime
  q_prime : q.Prime
  shifted_prime : (q+6).Prime
  u_prime : u.Prime
  v_prime : v.Prime
  q_companion : q+2=5*u
  p_companion : p+2=5*v
  q_six : q%6=5
  p_six : p%6=5
  p_large : 40≤p
  q_large : 40≤q
  p_upper : p≤2*q
  q_upper : q≤2*p

private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (large : 5<p) :
    p%6=1 ∨ p%6=5 := by
  have h2 : ¬2 ∣ p := fun h => by have := hp.eq_one_or_self_of_dvd 2 h; omega
  have h3 : ¬3 ∣ p := fun h => by have := hp.eq_one_or_self_of_dvd 3 h; omega
  omega

theorem of_original_window {n X p q : ℕ} (hX : 100≤X) (hn : n%30=16)
    (hi : X+X/2<n) (hj : n≤2*X) (hr : 5*X/6<q) (hs : q≤7*X/8)
    (hsum : p+q=n) (hb : q%5=3) (hp : chen p) (hq : chen q) (ht : chen (q+6)) :
    ∃ u v, BalancedB p q u v := by
  obtain ⟨u,hu⟩ : 5 ∣ q+2 := by omega
  obtain ⟨v,hv⟩ : 5 ∣ p+2 := by omega
  have hU : u.Prime := ((Chen39AffinePairTest.two_factors_iff
    (by decide : 2≤5) (by omega : 2≤u)).mp (hu ▸ hq.2)).2
  have hV : v.Prime := ((Chen39AffinePairTest.two_factors_iff
    (by decide : 2≤5) (by omega : 2≤v)).mp (hv ▸ hp.2)).2
  have h1 := prime_mod_six hp.1 (by omega)
  have h2 := prime_mod_six hq.1 (by omega)
  exact ⟨u,v,hp.1,hq.1,ht.1,hU,hV,hu,hv,by omega,by omega,
    by omega,by omega,by omega,by omega⟩

/-- The first positive quotient in the 5 mod 6 class not divisible by five is 11. -/
theorem no_small_quotient {r c : ℕ} (hr : r%6=5) (hc : c%6=1)
    (h5 : ¬5∣c) (hsize : c<11*r) : ¬r∣c := by
  rintro ⟨k, hk⟩
  have hk11 : k<11 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left r h
    omega
  have hm : 5*(k%6)%6=1 := by
    simpa only [hk,Nat.mul_mod r k 6,hr] using hc
  have hk5 : k=5 := by omega
  exact h5 ⟨r, by rw [hk,hk5,Nat.mul_comm]⟩

def core (p q u v : ℕ) : ℕ := p*v*q*u*(q+6)

theorem core_coprime {p q u v : ℕ} (h : BalancedB p q u v) :
    (core p q u v).Coprime (q+8) := by
  rcases h with ⟨hp,hq,ht,hu,hv,hqu,hpv,hq6,hp6,hpL,hqL,hpU,hqU⟩
  have aux (r : ℕ) (hpr : r.Prime) (h6 : r%6=5) (hsize : q+8<11*r) : r.Coprime (q+8) :=
    hpr.coprime_iff_not_dvd.mpr (no_small_quotient h6 (by omega) (by omega) hsize)
  simp only [core, Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨aux p hp hp6 (by omega), aux v hv (by omega) (by omega)⟩,
    aux q hq hq6 (by omega)⟩, aux u hu (by omega) (by omega)⟩, aux _ ht (by omega) (by omega)⟩

theorem core_squarefree {p q u v : ℕ} (h : BalancedB p q u v) (hne : p≠q) :
    Squarefree (core p q u v) := by
  rcases h with ⟨hp,hq,ht,hu,hv,hqu,hpv,hq6,hp6,hpL,hqL,hpU,hqU⟩
  have different {x y : ℕ} (hx : x.Prime) (hy : y.Prime) (he : x≠y) : x.Coprime y :=
    (Nat.coprime_primes hx hy).mpr he
  simp only [core, Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left]
  repeat' apply And.intro
  all_goals
    first
    | exact hp.squarefree
    | exact hq.squarefree
    | exact ht.squarefree
    | exact hu.squarefree
    | exact hv.squarefree
    | apply different <;> first | assumption | omega

theorem off_diagonal_iff {p q u v : ℕ} (h : BalancedB p q u v) (hne : p≠q) :
    Squarefree (core p q u v*(q+8)) ↔ Squarefree (q+8) := by
  rw [Nat.squarefree_mul (core_coprime h), and_iff_right (core_squarefree h hne)]

theorem both_orientations_fail {p q u v : ℕ} (h : BalancedB p q u v) (k : BalancedB q p v u)
    (hp2 : (p+8).primeFactorsList.length≤2) (hq2 : (q+8).primeFactorsList.length≤2)
    (hne : p≠q) (h1 : ¬Squarefree (core p q u v*(q+8)))
    (h2 : ¬Squarefree (core q p v u*(p+8))) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a≠b ∧ p+8=a^2 ∧ q+8=b^2 ∧ p+q+16=a^2+b^2 := by
  obtain ⟨a,ha,he⟩ := Chen39TrueSquareBudget.prime_square_of_P2 (by omega : 1<p+8) hp2
    (fun hs => h2 ((off_diagonal_iff k (Ne.symm hne)).mpr hs))
  obtain ⟨b,hb,hf⟩ := Chen39TrueSquareBudget.prime_square_of_P2 (by omega : 1<q+8) hq2
    (fun hs => h1 ((off_diagonal_iff h hne).mpr hs))
  exact ⟨a,b,ha,hb,fun hx => by subst b; omega,he,hf,by omega⟩

/-- Positive vectors of the same norm with the same projective residue coincide. -/
theorem circle_slope_injective {a b c d N : ℕ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hab : a^2+b^2=N) (hcd : c^2+d^2=N) (h : a*d ≡ c*b [MOD N]) : a=c ∧ b=d := by
  have cross {x y : ℕ} (hx : x^2<N) (hy : y^2<N) : x*y<N := by
    rcases le_total x y with ht | ht
    · exact (Nat.mul_le_mul_right y ht).trans_lt (by simpa only [pow_two] using hy)
    · exact (Nat.mul_le_mul_left x ht).trans_lt (by simpa only [pow_two] using hx)
  have e := h.eq_of_lt_of_lt (cross (by nlinarith) (by nlinarith))
    (cross (by nlinarith) (by nlinarith))
  have he : a^2*N=c^2*N := by
    calc
      _ = a^2*(c^2+d^2) := by rw [hcd]
      _ = c^2*(a^2+b^2) := by nlinarith only [congrArg (fun x : ℕ => x^2) e]
      _ = _ := by rw [hab]
  have ea : a^2=c^2 := Nat.eq_of_mul_eq_mul_right (by nlinarith : 0<N) he
  exact ⟨Nat.pow_left_injective (by decide : 2≠0) ea,
    Nat.pow_left_injective (by decide : 2≠0) (by omega : b^2=d^2)⟩

def nearSquareTargets (r U H : ℕ) : Finset ℕ :=
  ((Icc r U) ×ˢ range (H/(2*r)+1)).image fun z => z.1^2+(z.1+z.2)^2-16

private theorem square_root_gap_le {a b r H : ℕ} (hr : 0<r) (ha : r≤a) (hab : a≤b)
    (hgap : b^2≤a^2+H) : b-a ≤ H/(2*r) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0<2*r)).mpr
  have hl := Nat.mul_le_mul_left (b-a) (show 2*r≤a+b by omega)
  have hh : (b-a)*(a+b)+a^2=b^2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    simp only [Nat.add_sub_cancel_left]
    ring
  omega

theorem near_square_cover {a b n r U H : ℕ} (hr : 0<r) (ha : r≤a) (hab : a≤b)
    (hU : a≤U) (hn : n+16=a^2+b^2) (hgap : b^2≤a^2+H) :
    n∈nearSquareTargets r U H := by
  have he : a+(b-a)=b := by omega
  apply mem_image.mpr
  refine ⟨(a,b-a), mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hU⟩, mem_range.mpr ?_⟩, ?_⟩
  · exact Nat.lt_succ_of_le (square_root_gap_le hr ha hab hgap)
  · dsimp only
    rw [he]
    omega

theorem near_square_count (r U H : ℕ) :
    (nearSquareTargets r U H).card ≤ (U+1-r)*(H/(2*r)+1) := by
  simpa only [nearSquareTargets,card_product,Nat.card_Icc,card_range] using
    (card_image_le (f := fun z : ℕ×ℕ => z.1^2+(z.1+z.2)^2-16)
      (s := (Icc r U) ×ˢ range (H/(2*r)+1)))

/-- Strictly positive differences omit the diagonal, which the Chen condition allows. -/
def distinctSquareTargets (r U H : ℕ) : Finset ℕ :=
  ((Icc r U) ×ˢ Icc 1 (H/(2*r))).image fun z => z.1^2+(z.1+z.2)^2-16

theorem distinct_square_cover {a b n r U H : ℕ} (hr : 0<r) (ha : r≤a) (hab : a<b)
    (hU : a≤U) (hn : n+16=a^2+b^2) (hgap : b^2≤a^2+H) :
    n∈distinctSquareTargets r U H := by
  apply mem_image.mpr
  refine ⟨(a,b-a),mem_product.mpr ⟨mem_Icc.mpr ⟨ha,hU⟩,
    mem_Icc.mpr ⟨by omega,square_root_gap_le hr ha hab.le hgap⟩⟩,?_⟩
  dsimp only
  rw [show a+(b-a)=b by omega]
  omega

theorem distinct_square_count (r U H : ℕ) :
    (distinctSquareTargets r U H).card ≤ (U+1-r)*(H/(2*r)) := by
  simpa only [distinctSquareTargets,card_product,Nat.card_Icc,Nat.add_sub_cancel]
    using (card_image_le (f := fun z : ℕ×ℕ => z.1^2+(z.1+z.2)^2-16)
      (s := (Icc r U) ×ˢ Icc 1 (H/(2*r))))

/-- On the other hard progression only the two free P2 companions can share a prime. -/
theorem A_free_companions {p q u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ht : (q+6).Prime) (hu : u.Prime) (he : q+8=5*u)
    (hq6 : q%6=5) (hp6 : p%6=5) (hp5 : p%5=4)
    (hpL : 40≤p) (hqL : 40≤q) (h1 : p≤2*q) (h2 : q≤2*p) :
    Squarefree ((5*p*q*(q+6)*u)*((p+2)*(q+2))) ↔
      Squarefree (p+2) ∧ Squarefree (q+2) ∧ (p+2).Coprime (q+2) := by
  have h5 : Nat.Prime 5 := by decide
  have different {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a≠b) : a.Coprime b :=
    (Nat.coprime_primes ha hb).mpr hne
  have hfree : Squarefree (5*p*q*(q+6)*u) := by
    simp only [Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left]
    repeat' apply And.intro
    all_goals
      first
      | exact h5.squarefree
      | exact hp.squarefree
      | exact hq.squarefree
      | exact ht.squarefree
      | exact hu.squarefree
      | apply different <;> first | assumption | omega
  have aux {r c : ℕ} (hr : r.Prime) (h6 : r%6=5) (hc : c%6=1)
      (hc5 : ¬5∣c) (hsize : c<11*r) : r.Coprime c :=
    hr.coprime_iff_not_dvd.mpr (no_small_quotient h6 hc hc5 hsize)
  have hco : (5*p*q*(q+6)*u).Coprime ((p+2)*(q+2)) := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    repeat' apply And.intro
    all_goals
      first
      | apply h5.coprime_iff_not_dvd.mpr; omega
      | apply aux <;> first | assumption | omega
  rw [Nat.squarefree_mul hco, and_iff_right hfree, Nat.squarefree_mul_iff]
  tauto

theorem common_factor_of_two_P2 {a b : ℕ} (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (hal : a.primeFactorsList.length≤2) (hbl : b.primeFactorsList.length≤2) :
    a.gcd b=1 ∨ (a.gcd b).Prime := by
  have split {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (hl : m.primeFactorsList.length ≤ 2)
      (hdiv : d∣m) : m=d ∨ d.Prime := by
    obtain ⟨k,rfl⟩ := hdiv
    rcases k with _|_|k
    · simp at hm
    · exact Or.inl (Nat.mul_one _)
    · exact Or.inr (((Chen39AffinePairTest.two_factors_iff hd (by omega)).mp hl).1)
  by_cases hg : a.gcd b=1
  · exact Or.inl hg
  have hpos := Nat.gcd_pos_of_pos_left b ha
  have hge : 2≤a.gcd b := by omega
  rcases split hge ha hal (Nat.gcd_dvd_left a b) with he | h
  · exact Or.inr ((split hge hb hbl (Nat.gcd_dvd_right a b)).resolve_left
      (fun hf => hne (he.trans hf.symm)))
  · exact Or.inr h

#print axioms of_original_window
#print axioms no_small_quotient
#print axioms core_coprime
#print axioms core_squarefree
#print axioms off_diagonal_iff
#print axioms both_orientations_fail
#print axioms circle_slope_injective
#print axioms near_square_cover
#print axioms near_square_count
#print axioms distinct_square_cover
#print axioms distinct_square_count
#print axioms A_free_companions
#print axioms common_factor_of_two_P2

end Chen39SharedFiveGeometry
