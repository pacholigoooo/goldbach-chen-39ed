import Chen39CubicSwitching

/-! Exact Buchstab layers on the physical window. Repeated prime factors
are counted with their multiplicity throughout. -/
namespace Chen39ExactCubicLayers

open Finset Chen39OfficialSwitching Chen39CubicSwitching
open scoped Classical
noncomputable section
open private Chen39CubicSwitching.len_mul Chen39CubicSwitching.shape
  Chen39CubicSwitching.not_triple from Chen39CubicSwitching

def rough (y m : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ∣ m → y ≤ r

def firstLayer (y t : ℕ) : Prop :=
  rough y t ∨ ∃ a b : ℕ, a.Prime ∧ a < y ∧ rough y b ∧ t = a * b

private theorem prime_rough {p y : ℕ} (hp : p.Prime) (hy : y ≤ p) : rough y p := by
  intro r hr hd
  rwa [(Nat.prime_dvd_prime_iff_eq hr hp).mp hd]

private theorem mul_rough {a b y : ℕ} (ha : rough y a) (hb : rough y b) :
    rough y (a*b) := by
  intro r hr hd
  exact (hr.dvd_mul.mp hd).elim (ha r hr) (hb r hr)

private theorem rough_at_most_two {y m : ℕ} (hm : 0<m) (hub : m<y^3) (hr : rough y m) :
    m.primeFactorsList.length ≤ 2 := by
  have prod := Nat.prod_primeFactorsList hm.ne'
  match h : m.primeFactorsList with
  | [] | [_] | [_,_] => simp
  | a :: b :: c :: tail =>
    have bound (r : ℕ) (hr' : r∈m.primeFactorsList) : y≤r :=
      hr r (Nat.prime_of_mem_primeFactorsList hr') (Nat.dvd_of_mem_primeFactorsList hr')
    have ha := bound a (by simp [h])
    have hb := bound b (by simp [h])
    have hc := bound c (by simp [h])
    have habc : a*b*c ∣ m := ⟨tail.prod,by rw [←prod,h]; simp [mul_assoc]⟩
    have hlow := (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (Nat.le_of_dvd hm habc)
    rw [pow_succ,pow_two] at hub
    omega

private theorem layer_of_two {y t : ℕ} (hy : 2≤y) (hlb : y^2≤t)
    (hlen : t.primeFactorsList.length≤2) : firstLayer y t := by
  have hyy : y≤y^2 := by nlinarith
  rcases Chen39CubicSwitching.shape (show 1<t by omega) hlen with ht|⟨a,b,ha,hb,rfl⟩
  · exact Or.inl (prime_rough ht (hyy.trans hlb))
  · by_cases hay : a<y
    · have hyb : y≤b := by
        by_contra! h
        have hlt : a*b<y*y := by gcongr
        rw [pow_two] at hlb
        omega
      exact Or.inr ⟨a,b,ha,hay,prime_rough hb hyb,rfl⟩
    · by_cases hby : b<y
      · exact Or.inr ⟨b,a,hb,hby,prime_rough ha (by omega),Nat.mul_comm ..⟩
      · exact Or.inl (mul_rough (prime_rough ha (by omega)) (prime_rough hb (by omega)))

private theorem layer_of_triple {y t : ℕ} (ht : threeFactors 2 y t) : firstLayer y t := by
  obtain ⟨a,b,c,ha,hb,hc,_,hay,hyb,hbc,rfl⟩ := ht
  exact Or.inr ⟨a,b*c,ha,hay,mul_rough (prime_rough hb hyb) (prime_rough hc (hyb.trans hbc)),
    Nat.mul_assoc ..⟩

private theorem triple_of_bad_layer {y t : ℕ} (ht : 0<t) (hub : t<y^3)
    (hr : firstLayer y t) (hlen : 2<t.primeFactorsList.length) : threeFactors 2 y t := by
  rcases hr with h|⟨a,b,ha,hay,hb,rfl⟩
  · exact False.elim ((not_le.mpr hlen) (rough_at_most_two ht hub h))
  · have hbpos : 0<b := Nat.pos_of_mul_pos_left ht
    have hbLe : b≤a*b := Nat.le_mul_of_pos_left _ ha.pos
    have hbl := rough_at_most_two hbpos (hbLe.trans_lt hub) hb
    rw [Chen39CubicSwitching.len_mul ha.ne_zero hbpos.ne',Nat.primeFactorsList_prime ha] at hlen
    simp only [List.length_cons,List.length_nil] at hlen
    have hb' : 1<b := by
      by_contra! hsmall
      have he : b=1 := by omega
      simp [he] at hlen
    rcases Chen39CubicSwitching.shape hb' hbl with hprime|⟨c,d,hc,hd,hcd⟩
    · simp [Nat.primeFactorsList_prime hprime] at hlen
    · have hyc := hb c hc (by rw [hcd]; exact dvd_mul_right c d)
      have hyd := hb d hd (by rw [hcd]; exact dvd_mul_left d c)
      rcases le_total c d with h|h
      · exact ⟨a,c,d,ha,hc,hd,ha.two_le,hay,hyc,h,by rw [hcd,Nat.mul_assoc]⟩
      · exact ⟨a,d,c,ha,hd,hc,ha.two_le,hay,hyd,h,by rw [hcd]; ac_rfl⟩

/-- A single signed difference, with no squarefree restriction or positive-part operation. -/
theorem indicator_eq_layer_sub_triple {y t : ℕ} (hy : 2≤y) (hlb : y^2≤t) (hub : t<y^3) :
    (if t.primeFactorsList.length≤2 then (1:ℤ) else 0) =
      (if firstLayer y t then 1 else 0) - (if threeFactors 2 y t then 1 else 0) := by
  by_cases hp : t.primeFactorsList.length≤2
  · simp [hp,layer_of_two hy hlb hp,Chen39CubicSwitching.not_triple hp]
  · have ht : 0<t := (pow_pos (show 0<y by omega) 2).trans_le hlb
    by_cases hr : firstLayer y t
    · simp [hp,hr,triple_of_bad_layer ht hub hr (lt_of_not_ge hp)]
    · have htr : ¬threeFactors 2 y t := fun h => hr (layer_of_triple h)
      simp [hp,hr,htr]

/-- The selected small prime is unique, even when the input contains a square. -/
theorem unique_first_prime {y t a a' b b' : ℕ}
    (ha : a.Prime) (ha' : a'.Prime) (hay : a<y)
    (hb' : rough y b') (ht : t=a*b) (ht' : t=a'*b') : a=a' := by
  have hd : a ∣ a'*b' := by rw [← ht',ht]; exact dvd_mul_right .. 
  rcases ha.dvd_mul.mp hd with h|h
  · exact (Nat.prime_dvd_prime_iff_eq ha ha').mp h
  · exact False.elim ((not_le.mpr hay) (hb' a ha h))

def candidates (y n : ℕ) (R : Finset ℕ) : Finset ℕ := R.filter fun p =>
  p.Prime ∧ (n-p).Prime ∧ (n-p+6).Prime ∧
    firstLayer y (p+2) ∧ firstLayer y (n-p+2) ∧ firstLayer y (n-p+8)

def losses (y n : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (candidates y n R).filter fun p =>
    threeFactors 2 y (p+2) ∨ threeFactors 2 y (n-p+2) ∨ threeFactors 2 y (n-p+8)

/-- An exact integer subtraction on any physical subwindow. A point bad at two
or three companions is charged once; the same finite set occurs in both terms. -/
theorem exact_card {y n : ℕ} (hy : 2≤y) (R : Finset ℕ)
    (hR : ∀ p∈R, p≤n ∧ ∀ t∈({p+2,n-p+2,n-p+8}:Finset ℕ), y^2≤t ∧ t<y^3) :
    ((R.filter (·∈representations n)).card:ℤ) =
      ((candidates y n R).card:ℤ) - ((losses y n R).card:ℤ) := by
  let bad : ℕ → Prop := fun p =>
    threeFactors 2 y (p+2) ∨ threeFactors 2 y (n-p+2) ∨ threeFactors 2 y (n-p+8)
  have sets : R.filter (·∈representations n) = (candidates y n R).filter (fun p => ¬bad p) := by
    ext p
    simp only [candidates,mem_filter,mem_representations,chen,bad]
    have hadd : n-p+6+2=n-p+8 := by omega
    rw [hadd]
    constructor
    · rintro ⟨hr,_,⟨hp,h₁⟩,⟨hq,h₂⟩,hs,h₃⟩
      obtain ⟨_,hh⟩ := hR p hr
      refine ⟨⟨hr,hp,hq,hs,layer_of_two hy (hh _ (by simp)).1 h₁,
        layer_of_two hy (hh _ (by simp)).1 h₂,layer_of_two hy (hh _ (by simp)).1 h₃⟩,?_⟩
      exact fun h => h.elim (Chen39CubicSwitching.not_triple h₁)
        (fun h' => h'.elim (Chen39CubicSwitching.not_triple h₂) (Chen39CubicSwitching.not_triple h₃))
    · rintro ⟨⟨hr,hp,hq,hs,h₁,h₂,h₃⟩,hn⟩
      obtain ⟨hpbound,hh⟩ := hR p hr
      have good {t : ℕ} (hm : t∈({p+2,n-p+2,n-p+8}:Finset ℕ)) (h : firstLayer y t)
          (hnt : ¬threeFactors 2 y t) : t.primeFactorsList.length≤2 := by
        have hb := hh t hm
        have hl := indicator_eq_layer_sub_triple hy hb.1 hb.2
        by_contra! hc
        simp [h,hnt,not_le.mpr hc] at hl
      exact ⟨hr,hpbound,⟨hp,good (by simp) h₁ (fun h => hn (Or.inl h))⟩,
        ⟨hq,good (by simp) h₂ (fun h => hn (Or.inr (Or.inl h)))⟩,
        hs,good (by simp) h₃ (fun h => hn (Or.inr (Or.inr h)))⟩
  rw [sets]
  have hc := Finset.card_filter_add_card_filter_not (s:=candidates y n R) (p:=bad)
  change (((candidates y n R).filter (fun p => ¬ bad p)).card:ℤ) =
    ((candidates y n R).card:ℤ) - (((candidates y n R).filter bad).card:ℤ)
  omega

#print axioms indicator_eq_layer_sub_triple
#print axioms unique_first_prime
#print axioms exact_card

end
end Chen39ExactCubicLayers
