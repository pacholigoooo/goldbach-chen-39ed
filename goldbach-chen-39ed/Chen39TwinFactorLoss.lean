import Chen39GapSixMoebius

namespace Chen39TwinFactorLoss

open Finset Chen39RoughWitnessCount Chen39GapSixStock Chen39GapSixMoebius
open scoped Classical

def narrow (m : ℕ) : Prop :=
  closeFactors m ∧ m / m.minFac - m.minFac ≤ 2

def twinProduct (m : ℕ) : Prop :=
  ∃ r : ℕ, 5 ≤ r ∧ r.Prime ∧ (r+2).Prime ∧ m = r*(r+2)

theorem twinProduct_not_prime {m : ℕ} (hm : twinProduct m) : ¬m.Prime := by
  obtain ⟨r,_,hr,hs,rfl⟩ := hm
  exact Nat.not_prime_mul hr.ne_one hs.ne_one

private theorem least_pair {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hlt : r < s) :
    (r*s).minFac = r := by
  have h := Nat.minFac_prime (show r*s ≠ 1 by nlinarith [hr.two_le,hs.two_le])
  have hle := Nat.minFac_le_of_dvd hr.two_le (show r ∣ r*s from ⟨s,rfl⟩)
  rcases h.dvd_mul.mp (Nat.minFac_dvd (r*s)) with h₁|h₂
  · exact (Nat.prime_dvd_prime_iff_eq h hr).mp h₁
  · have he := (Nat.prime_dvd_prime_iff_eq h hs).mp h₂
    omega

theorem narrow_iff {m : ℕ} (ho : Odd m) : narrow m ↔ m.Prime ∨ twinProduct m := by
  constructor
  · rintro ⟨hc,hd⟩
    by_cases hp : m.Prime
    · exact Or.inl hp
    obtain ⟨r,s,hr,hs,hlt,hgap,he⟩ := composite_factors hc hp
    have hmin : m.minFac = r := he ▸ least_pair hr hs hlt
    have hquot : m / m.minFac = s := by rw [hmin,he,Nat.mul_div_cancel_left _ hr.pos]
    rw [hquot,hmin] at hd
    have hr2 : r ≠ 2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := ho
      omega
    obtain ⟨a,ha⟩ := hr.odd_of_ne_two hr2
    obtain ⟨b,hb⟩ := hs.odd_of_ne_two (by have := hr.two_le; omega)
    have hd2 : s-r=2 := by omega
    rw [hd2] at hgap
    norm_num at hgap
    have hsr : s=r+2 := by omega
    exact Or.inr ⟨r,by omega,hr,hsr ▸ hs,hsr ▸ he⟩
  · rintro (hp|⟨r,hr5,hr,hs,rfl⟩)
    · exact ⟨prime_passes hp,by rw [hp.minFac_eq,Nat.div_self hp.pos]; omega⟩
    · have hm := least_pair hr hs (by omega)
      have hd : r*(r+2)/r = r+2 := Nat.mul_div_cancel_left _ hr.pos
      simp only [narrow,closeFactors,hm,hd,show r+2-r=2 by omega]
      exact ⟨⟨by nlinarith,by omega,by norm_num; omega⟩,by decide⟩

theorem twinProduct_square {m : ℕ} (h : twinProduct m) :
    ∃ a : ℕ, 6 ≤ a ∧ Even a ∧ (a-1).Prime ∧ (a+1).Prime ∧ m+1=a^2 := by
  obtain ⟨r,hr5,hr,hs,rfl⟩ := h
  obtain ⟨k,hk⟩ := hr.odd_of_ne_two (by omega)
  exact ⟨r+1,by omega,⟨k+1,by omega⟩,by simpa using hr,
    by simpa [Nat.add_assoc] using hs,by ring⟩

theorem narrow_iff_prime_of_nonsquare {m : ℕ} (ho : Odd m)
    (h : ¬∃ a : ℕ, m+1=a^2) : narrow m ↔ m.Prime := by
  rw [narrow_iff ho]
  refine or_iff_left (fun ht => h ?_)
  obtain ⟨a,_,_,_,_,ha⟩ := twinProduct_square ht
  exact ⟨a,ha⟩

theorem nonsquare_of_residue {m ℓ : ℕ} (hℓ : 0 < ℓ)
    (h : ∀ a < ℓ, a^2 % ℓ ≠ (m+1) % ℓ) : ¬∃ a : ℕ, m+1=a^2 := by
  rintro ⟨a,ha⟩
  apply h (a%ℓ) (Nat.mod_lt _ hℓ)
  rw [ha,←Nat.pow_mod]

def chosenEleven (n : ℕ) : ℕ :=
  if n % 11 = 1 ∨ n % 11 = 10 then 6 else 1

theorem eleven_compatible (n : ℕ) :
    let a := chosenEleven n
    (a=1 ∨ a=6) ∧ a ≠ n%11 ∧ a ≠ (n+2)%11 ∧
    a%11≠0 ∧ (a+2)%11≠0 ∧ (a+6)%11≠0 ∧ (a+8)%11≠0 := by
  dsimp only
  by_cases h : n%11=1 ∨ n%11=10 <;> simp [chosenEleven,h] <;> omega

def refinedWheel (n : ℕ) : ℕ :=
  let b := wheel n
  b + 1050*((9*(chosenEleven n+11-b%11))%11)

private theorem wheel_options (n : ℕ) :
    wheel n=347 ∨ wheel n=647 ∨ wheel n=353 ∨ wheel n=653 := by
  unfold wheel
  split <;> split <;> norm_num

theorem refinedWheel_spec (n : ℕ) : refinedWheel n < 11550 ∧
    refinedWheel n % 1050 = wheel n ∧ refinedWheel n % 11 = chosenEleven n := by
  rcases wheel_options n with hb|hb|hb|hb <;> rcases (eleven_compatible n).1 with ha|ha <;>
    norm_num [refinedWheel,hb,ha]

theorem eleven_exact {n q : ℕ} (ho : Odd q) (hr : q%11=chosenEleven n) :
    (narrow q ∧ narrow (q+6)) ↔ q.Prime ∧ (q+6).Prime := by
  have hq := (eleven_compatible n).1
  have h6 : Odd (q+6) := by obtain ⟨k,hk⟩ := ho; exact ⟨k+3,by omega⟩
  have noSquare (m : ℕ) (hm : (m+1)%11=2 ∨ (m+1)%11=7 ∨ (m+1)%11=8) :
      ¬∃ a : ℕ, m+1=a^2 := by
    apply nonsquare_of_residue (by decide : 0<11)
    intro a ha
    interval_cases a <;> norm_num at * <;> omega
  have h₁ := noSquare q (by omega)
  have h₂ := noSquare (q+6) (by omega)
  rw [narrow_iff_prime_of_nonsquare ho h₁,narrow_iff_prime_of_nonsquare h6 h₂]

theorem five_exact {u : ℕ} (ho : Odd u) (hu : u%5=1) : narrow u ↔ u.Prime := by
  apply narrow_iff_prime_of_nonsquare ho
  apply nonsquare_of_residue (by decide : 0<5)
  have h : (u+1)%5=2 := by omega
  intro a ha
  interval_cases a <;> norm_num [h]

theorem outer_witness {n p q u w b : ℕ} (hn : p+q=n) (hp : chen p) (hb : chen b)
    (hu : 2 ≤ u) (hw : w+2=5*u) (hcase : (q=b ∧ q+6=w) ∨ (q=w ∧ q+6=b)) :
    p ∈ representations n ↔ u.Prime ∧ w.Prime := by
  have hcore : chen w ↔ w.Prime ∧ u.Prime := by
    unfold chen
    rw [hw,Chen39AffinePairTest.two_factors_iff (by decide : 2 ≤ 5) hu]
    norm_num
  have he : n-p=q := by omega
  have hm : p ∈ representations n ↔ chen q ∧ chen (q+6) := by
    simp [representations,he,hp,show p < n+1 by omega]
  rw [hm]
  rcases hcase with ⟨hq,ht⟩|⟨hq,ht⟩ <;> rw [ht,hq,hcore] <;> tauto

def bothPrime (q : ℕ) : Prop := q.Prime ∧ (q+6).Prime
def lowerLoss (q : ℕ) : Prop := twinProduct q ∧ (q+6).Prime
def upperLoss (q : ℕ) : Prop := q.Prime ∧ twinProduct (q+6)

private theorem indicator_partition {q : ℕ} (ho : Odd q) :
    (@ite ℕ (narrow q ∧ narrow (q+6)) (Classical.propDecidable _) 1 0) =
      (if bothPrime q then 1 else 0) + (if lowerLoss q then 1 else 0) +
      (if upperLoss q then 1 else 0) := by
  have ho6 : Odd (q+6) := by obtain ⟨k,hk⟩ := ho; exact ⟨k+3,by omega⟩
  have hn := narrow_iff ho
  have ht := narrow_iff ho6
  have hmix : ¬(twinProduct q ∧ twinProduct (q+6)) := by
    rintro ⟨hq,hu⟩
    have hor := one_prime ho (hn.mpr (Or.inr hq)).1 (ht.mpr (Or.inr hu)).1
    exact hor.elim (twinProduct_not_prime hq) (twinProduct_not_prime hu)
  by_cases hp : q.Prime <;> by_cases h6 : (q+6).Prime <;>
    by_cases f : twinProduct q <;> by_cases g : twinProduct (q+6) <;>
    simp_all [bothPrime,lowerLoss,upperLoss,twinProduct_not_prime]

noncomputable def countOn (n : ℕ) (P : ℕ → Prop) : ℕ :=
  ((sideSupport n).filter P).card

theorem count_partition (n : ℕ) :
    countOn n (fun q => narrow q ∧ narrow (q+6)) =
      countOn n bothPrime + countOn n lowerLoss + countOn n upperLoss := by
  classical
  simp only [countOn,card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  exact indicator_partition (mem_filter.mp hq).2.1

theorem original_iff_surplus (n : ℕ) : originalHit n ↔
    countOn n lowerLoss + countOn n upperLoss <
    countOn n (fun q => narrow q ∧ narrow (q+6)) := by
  rw [original_iff_score,count_partition]
  constructor
  · rintro ⟨q,hq,hs⟩
    have hor : Odd q := (mem_filter.mp hq).2.1
    by_cases h : bothPrime q
    · have hmem : q ∈ (sideSupport n).filter bothPrime := mem_filter.mpr ⟨hq,h⟩
      have hp : 0 < countOn n bothPrime := card_pos.mpr ⟨q,hmem⟩
      omega
    · unfold bothPrime at h
      simp [score_eq hor,h] at hs
  · intro h
    have hp : 0 < countOn n bothPrime := by omega
    obtain ⟨q,hq⟩ := card_pos.mp hp
    obtain ⟨hS,hb⟩ := mem_filter.mp hq
    exact ⟨q,hS,by simp [score_eq (mem_filter.mp hS).2.1,show q.Prime ∧ (q+6).Prime from hb]⟩

private theorem companion_of_factors {m a b : ℕ} (ha : a.Prime) (hb : b=1 ∨ b.Prime)
    (he : m=a*b) : m.primeFactorsList.length ≤ 2 := by
  rcases hb with rfl|hb
  · simp [he,Nat.primeFactorsList_prime ha]
  · rw [he,Chen39AffinePairTest.two_factors_iff ha.two_le hb.two_le]
    exact ⟨ha,hb⟩

private theorem actual_right (q a b c d : ℕ) (hq : q.Prime) (ht : (q+6).Prime)
    (ha : a.Prime) (hb : b=1 ∨ b.Prime) (hc : c.Prime) (hd : d=1 ∨ d.Prime)
    (hv : q+2=a*b) (hw : q+6+2=c*d) : chen q ∧ chen (q+6) :=
  ⟨⟨hq,companion_of_factors ha hb hv⟩,ht,companion_of_factors hc hd hw⟩

theorem true_seed (n : ℕ) : ∃ q ≤ 492047,
    q%11550=refinedWheel n ∧ chen q ∧ chen (q+6) := by
  rcases wheel_options n with hb|hb|hb|hb <;> rcases (eleven_compatible n).1 with h|h
  · refine ⟨357347,by decide,?_,?_⟩
    · norm_num [refinedWheel,hb,h]
    · apply actual_right 357347 357349 1 5 71471 <;> norm_num
  · refine ⟨347,by decide,?_,?_⟩
    · norm_num [refinedWheel,hb,h]
    · apply actual_right 347 349 1 5 71 <;> norm_num
  · refine ⟨5897,by decide,?_,?_⟩
    · norm_num [refinedWheel,hb,h]
    · apply actual_right 5897 17 347 5 1181 <;> norm_num
  · refine ⟨492047,by decide,?_,?_⟩
    · norm_num [refinedWheel,hb,h]
    · apply actual_right 492047 43 11443 5 98411 <;> norm_num
  · refine ⟨353,by decide,?_,?_⟩
    · norm_num [refinedWheel,hb,h]
    · apply actual_right 353 5 71 19 19 <;> norm_num
  · refine ⟨12953,by decide,?_,?_⟩
    · norm_num [refinedWheel,hb,h]
    · apply actual_right 12953 5 2591 13 997 <;> norm_num
  · refine ⟨422753,by decide,?_,?_⟩
    · norm_num [refinedWheel,hb,h]
    · apply actual_right 422753 5 84551 422761 1 <;> norm_num
  · refine ⟨19553,by decide,?_,?_⟩
    · norm_num [refinedWheel,hb,h]
    · apply actual_right 19553 5 3911 31 631 <;> norm_num

theorem hit_of_true_seed {n q : ℕ} (hle : q ≤ n) (hp : chen (n-q))
    (hq : chen q) (ht : chen (q+6)) : originalHit n := by
  have he : n-(n-q)=q := by omega
  exact ⟨n-q,mem_range.mpr (by omega),hp,he.symm ▸ (show chen q ∧ chen (q+6) from ⟨hq,ht⟩)⟩

theorem frozen_iff_positive_surplus :
    powerSaving (fun X => failures X originalHit) ↔
    powerSaving (fun X => failures X (fun n => countOn n lowerLoss + countOn n upperLoss <
      countOn n (fun q => narrow q ∧ narrow (q+6)))) := by
  have h : originalHit = (fun n => countOn n lowerLoss + countOn n upperLoss <
      countOn n (fun q => narrow q ∧ narrow (q+6))) :=
    funext fun n => propext (original_iff_surplus n)
  rw [h]

theorem least_cut_of_gap {m D U : ℕ} (hm : 2 ≤ m) (hD : D < m) (hU : m < (U+1)^2)
    (hgap : ∀ d : ℕ, d ∣ m → D < d → d ≤ U → False) : D < m.minFac ↔ m.Prime := by
  constructor
  · intro h
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < m) hn
    have hle : m.minFac ≤ U := by
      by_contra! hgt
      have hh := Nat.pow_le_pow_left (show U+1 ≤ m.minFac by omega) 2
      omega
    exact hgap _ (Nat.minFac_dvd m) h hle
  · intro hp
    simpa [hp.minFac_eq] using hD

private theorem small_wheel_nonsquare (m : ℕ)
    (h : (m+1)%4=2 ∨ (m+1)%5=3 ∨ (m+1)%25=10) : ¬∃ a : ℕ, m+1=a^2 := by
  rcases h with h|h|h
  · apply nonsquare_of_residue (by decide : 0<4)
    intro a ha
    interval_cases a <;> norm_num [h]
  · apply nonsquare_of_residue (by decide : 0<5)
    intro a ha
    interval_cases a <;> norm_num [h]
  · apply nonsquare_of_residue (by decide : 0<25)
    intro a ha
    interval_cases a <;> norm_num [h]

theorem small_wheel_exact {n q : ℕ} (h : q%2100=wheel n) :
    (narrow q ↔ q.Prime) ∧ (narrow (q+6) ↔ (q+6).Prime) := by
  have hw := wheel_options n
  rw [←h] at hw
  have ho : Odd q := ⟨q/2,by omega⟩
  have ho₆ : Odd (q+6) := ⟨q/2+3,by omega⟩
  exact ⟨narrow_iff_prime_of_nonsquare ho (small_wheel_nonsquare _ (by omega)),
    narrow_iff_prime_of_nonsquare ho₆ (small_wheel_nonsquare _ (by omega))⟩

theorem wheel_pair_chen (n : ℕ) : chen (wheel n) ∧ chen (wheel n+6) := by
  rcases wheel_options n with hb|hb|hb|hb <;> rw [hb]
  · apply actual_right 347 349 1 5 71 <;> norm_num
  · apply actual_right 647 11 59 5 131 <;> norm_num
  · apply actual_right 353 5 71 19 19 <;> norm_num
  · apply actual_right 653 5 131 661 1 <;> norm_num

theorem prime_square_exception {p a : ℕ} (hp : p.Prime) (h : p+1=a^2) : p=3 := by
  cases a with
  | zero => simp at h
  | succ a =>
    have he : p=a*(a+2) := by nlinarith
    by_cases h₁ : a=1
    · simpa [h₁] using he
    · exact False.elim (Nat.not_prime_mul h₁ (by omega : a+2 ≠ 1) (he ▸ hp))

def prunedNarrow (m : ℕ) : Prop :=
  narrow m ∧ (m=3 ∨ ¬∃ a : ℕ, m+1=a^2)

theorem pruned_iff_prime {m : ℕ} (ho : Odd m) : prunedNarrow m ↔ m.Prime := by
  constructor
  · rintro ⟨hm,h|h⟩
    · rw [h]
      decide
    · exact (narrow_iff_prime_of_nonsquare ho h).mp hm
  · intro hp
    refine ⟨(narrow_iff ho).mpr (Or.inl hp),?_⟩
    by_cases h : m=3
    · exact Or.inl h
    · exact Or.inr (fun ⟨a,ha⟩ => h (prime_square_exception hp ha))

theorem pruned_count (n : ℕ) :
    countOn n (fun q => prunedNarrow q ∧ prunedNarrow (q+6)) = countOn n bothPrime := by
  classical
  unfold countOn
  apply congrArg Finset.card
  ext q
  by_cases hq : q ∈ sideSupport n
  · have ho : Odd q := (mem_filter.mp hq).2.1
    have ho₆ : Odd (q+6) := by obtain ⟨k,hk⟩ := ho; exact ⟨k+3,by omega⟩
    simp [hq,bothPrime,pruned_iff_prime ho,pruned_iff_prime ho₆]
  · simp [hq]

theorem square_exclusions_le (B j : ℕ) :
    ((range (B+1)).filter fun q => ∃ a : ℕ, q+j=a^2).card ≤ (B+j).sqrt+1 := by
  classical
  let roots := range ((B+j).sqrt+1)
  have hsub : ((range (B+1)).filter fun q => ∃ a : ℕ, q+j=a^2) ⊆
      roots.image (fun a => a^2-j) := by
    intro q hq
    obtain ⟨hq,⟨a,ha⟩⟩ := mem_filter.mp hq
    have hB := mem_range.mp hq
    have hroot := Nat.le_sqrt'.mpr (show a^2 ≤ B+j by omega)
    exact mem_image.mpr ⟨a,mem_range.mpr (by omega),by omega⟩
  simpa [roots] using (card_le_card hsub).trans card_image_le

private theorem opposite_mem {n q : ℕ} (hle : q ≤ n) :
    q ∈ (sideSupport n).filter bothPrime ↔ n-q ∈ representations n := by
  have he : n-(n-q)=q := by omega
  constructor
  · intro h
    obtain ⟨hs,hb⟩ := mem_filter.mp h
    obtain ⟨_,_,hp,hv,hw⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,he.symm ▸
      (show chen q ∧ chen (q+6) from ⟨⟨hb.1,hv⟩,hb.2,hw⟩)⟩
  · intro h
    obtain ⟨_,hp,hq,ht⟩ := mem_filter.mp h
    rw [he] at hq ht
    have ho := hq.1.odd_of_ne_two (by
      intro hh
      have h₆ : (q+6).Prime := ht.1
      rw [hh] at h₆
      norm_num at h₆)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),ho,hp,hq.2,ht.2⟩,hq.1,ht.1⟩

theorem count_original_representations (n : ℕ) :
    countOn n bothPrime = (representations n).card := by
  classical
  have qle {q : ℕ} (hq : q ∈ (sideSupport n).filter bothPrime) : q ≤ n := by
    have := mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1
    omega
  have ple {p : ℕ} (hp : p ∈ representations n) : p ≤ n := by
    have := mem_range.mp (mem_filter.mp hp).1
    omega
  unfold countOn
  refine card_nbij' (fun q : ℕ => n-q) (fun p : ℕ => n-p) ?_ ?_ ?_ ?_
  · intro q hq
    exact (opposite_mem (qle hq)).mp hq
  · intro p hp
    have he : n-(n-p)=p := by have := ple hp; omega
    exact (opposite_mem (Nat.sub_le n p)).mpr (he.symm ▸ hp)
  · intro q hq
    change n-(n-q)=q
    have := qle hq
    omega
  · intro p hp
    change n-(n-p)=p
    have := ple hp
    omega

end Chen39TwinFactorLoss
