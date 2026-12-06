import Chen39AffineFareyRoots
import Chen39HardUnion

/-! The exact physical alphabet of the forced-five B branch. -/

namespace Chen39AffineFareyBGeometry

open Finset Chen39AffineFareyRoots
open scoped BigOperators Classical
open private Chen39HardUnion.two_factors_of_prime_product from Chen39HardUnion

noncomputable section

def hardTargets (X : ℕ) : Finset ℕ :=
  (Ioc (X+X/2) (2*X)).filter fun n => n%30=16

def target (n : ℕ) : ℕ := (n+4)/5

def dim (X : ℕ) : ℕ := target (2*X)+1

def rightWindow (X : ℕ) : Finset ℕ :=
  Ioc ((5*X/6+2)/5) ((7*X/8+2)/5)

def rightTrue (u : ℕ) : Prop :=
  u.Prime ∧ (linear u).Prime ∧ (5*u+4).Prime ∧ (5*u+6).primeFactorsList.length≤2

def leftTrue (v : ℕ) : Prop := v.Prime ∧ (linear v).Prime

def rightStock (X : ℕ) : Finset ℕ := (rightWindow X).filter rightTrue

def rightStockCut (X c : ℕ) : Finset ℕ := (rightStock X).filter fun u => u%5≠c

theorem target_restore {n : ℕ} (hn : n%30=16) : n+4=5*target n ∧ target n%6=4 := by
  unfold target
  omega

theorem target_injective (X : ℕ) : Set.InjOn target (hardTargets X : Set ℕ) := by
  intro a ha b hb h
  have ha' := (target_restore (mem_filter.mp ha).2).1
  have hb' := (target_restore (mem_filter.mp hb).2).1
  omega

theorem target_lt_dim {X n : ℕ} (hn : n∈hardTargets X) : target n<dim X := by
  have h := (mem_Ioc.mp (mem_filter.mp hn).1).2
  unfold dim target
  omega

theorem window_exact {X u : ℕ} (hu : 0<u) :
    u∈rightWindow X ↔ linear u∈Ioc (5*X/6) (7*X/8) := by
  unfold rightWindow linear
  rw [mem_Ioc,mem_Ioc]
  omega

theorem right_lt_dim {X u : ℕ} (hu : u∈rightStock X) : u<dim X := by
  have h := (mem_Ioc.mp (mem_filter.mp hu).1).2
  unfold dim target
  omega

theorem physical {X n u : ℕ} (hX : 120≤X) (hn : n∈hardTargets X)
    (hu : u∈rightWindow X) :
    let m := target n
    let v := m-u
    u ≤ m ∧ 5 < u ∧ 5 < v ∧ linear u ∈ Ioc (5*X/6) (7*X/8) ∧
      linear v∈Ioc (3*X/5) (2*(3*X/5)) ∧
      linear v+linear u=n ∧ linear v+2=5*v ∧ linear u+2=5*u := by
  obtain ⟨hT,hMod⟩ := mem_filter.mp hn
  obtain ⟨hLo,hHi⟩ := mem_Ioc.mp hT
  have huL : (5*X/6+2)/5 < u := (mem_Ioc.mp hu).1
  have huR : u ≤ (7*X/8+2)/5 := (mem_Ioc.mp hu).2
  have hN := (target_restore hMod).1
  have hu5 : 5 < u := by omega
  dsimp only
  refine ⟨by omega,hu5,by omega,(window_exact (by omega)).mp hu,?_,?_,?_,?_⟩
  · unfold linear
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · unfold linear
    omega
  · unfold linear
    omega
  · unfold linear
    omega

private theorem no_small_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hh : p<q) :
    ¬p∣q := fun h => hh.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

theorem right_class {u : ℕ} (hu : 5<u) (h : rightTrue u) : u%6=5 ∧ u%5≠0 := by
  have h₂ := no_small_prime (by decide : Nat.Prime 2) h.1 (by omega)
  have h₃ := no_small_prime (by decide : Nat.Prime 3) h.1 (by omega)
  have h₃' := no_small_prime (by decide : Nat.Prime 3) h.2.1 (by unfold linear; omega)
  have h₅ := no_small_prime (by decide : Nat.Prime 5) h.1 hu
  have hOdd : u%2=1 := by omega
  have hM3 : u%3=2 := by
    have ha : u%3≠0 := fun h => h₃ (Nat.dvd_of_mod_eq_zero h)
    have hb : u%3≠1 := fun h => h₃' (Nat.dvd_of_mod_eq_zero (by unfold linear; omega))
    omega
  have h₂' : (u%6)%2=1 := (Nat.mod_mod_of_dvd u (by decide : 2∣6)).trans hOdd
  have h₃'' : (u%6)%3=2 := (Nat.mod_mod_of_dvd u (by decide : 3∣6)).trans hM3
  exact ⟨by have hU := Nat.mod_lt u (by decide : 0<6); omega,
    fun h => h₅ (Nat.dvd_of_mod_eq_zero h)⟩

theorem stock_zero_class {X : ℕ} (hX : 120≤X) : rightStockCut X 0=rightStock X := by
  apply filter_true_of_mem
  intro u hu
  have h : (5*X/6+2)/5 < u := (mem_Ioc.mp (mem_filter.mp hu).1).1
  exact (right_class (by omega) (mem_filter.mp hu).2).2

theorem clean_wheel {X n u : ℕ} (hX : 120≤X) (hn : n∈hardTargets X)
    (hu : u∈rightStockCut X (target n%5)) :
    (poly (target n-u)).Coprime 30 := by
  obtain ⟨hStock,hMod⟩ := mem_filter.mp hu
  obtain ⟨hWin,hB⟩ := mem_filter.mp hStock
  obtain ⟨huLe,hu₅,hv₅,_,_,_,_,_⟩ := physical hX hn hWin
  let v := target n-u
  have h6 := (target_restore (mem_filter.mp hn).2).2
  have hU6 := (right_class hu₅ hB).1
  have hv6 : v%6=5 := by unfold v; omega
  have hv5 : v%5≠0 := by unfold v; omega
  have h2 : (poly v).Coprime 2 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (fun h => by
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 2)).mp h with h | h
      · omega
      · unfold linear at h; omega)).symm
  have h3 : (poly v).Coprime 3 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (fun h => by
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h with h | h
      · omega
      · unfold linear at h; omega)).symm
  have h5 : (poly v).Coprime 5 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr (fun h => by
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h with h | h
      · omega
      · unfold linear at h; omega)).symm
  exact (h2.mul_right h3).mul_right h5

/-- At most one of the five target rows can discard more than half of the
actual common right stock. -/
theorem cannot_two_small_cuts (X c d : ℕ) (hcd : c≠d)
    (hc : 2*(rightStockCut X c).card < (rightStock X).card)
    (hd : 2*(rightStockCut X d).card < (rightStock X).card) : False := by
  let A := (rightStock X).filter (fun u => u%5=c)
  let B := (rightStock X).filter (fun u => u%5=d)
  have hp : Disjoint A B := Finset.disjoint_left.mpr fun u hu hv =>
    hcd ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  have hSub : A∪B⊆rightStock X := union_subset (filter_subset ..) (filter_subset ..)
  have hCard := (card_union_of_disjoint hp).symm.trans_le (card_le_card hSub)
  have hA : A.card+(rightStockCut X c).card=(rightStock X).card :=
    card_filter_add_card_filter_not ..
  have hB : B.card+(rightStockCut X d).card=(rightStock X).card :=
    card_filter_add_card_filter_not ..
  omega

/-- Both directions preserve the original right window, Chen multiplicities,
and the same original integers. -/
theorem physical_B_iff {X n : ℕ} (hX : 120≤X) (hn : n∈hardTargets X) :
    (∃ p q : ℕ, Chen39HardUnion.rawWitness X n p q ∧ q%5=3) ↔
    ∃ u ∈ rightStockCut X (target n%5), leftTrue (target n-u) := by
  constructor
  · rintro ⟨p,q,hWitness,hB⟩
    obtain ⟨_,_,hqI,hpI,hEq,hp,hq,ht,hP2,hQ2,hT2⟩ := hWitness
    have hp5 : 5<p := by have h := (mem_Ioc.mp hpI).1; omega
    have hq5 : 5<q := by have h := (mem_Ioc.mp hqI).1; omega
    obtain ⟨u,hu,huEq⟩ := Chen39HardUnion.forced_B_anchor hq5 hB hQ2
    have hn5 : n%5=1 := by have h := (mem_filter.mp hn).2; omega
    obtain ⟨v,hv,hVP,_,hN⟩ := Chen39HardUnion.B_left_partner hn5 hEq huEq hp5 hp hP2
    have hu₀ : 0<u := hu.pos
    have hqEq : linear u=q := by unfold linear; omega
    have hV : v=target n-u := by unfold target; omega
    have hUwin : u∈rightWindow X := (window_exact hu₀).mpr (hqEq.symm ▸ hqI)
    have hRt : rightTrue u := ⟨hu,hqEq.symm ▸ hq,
      by rwa [show 5*u+4=q+6 by omega],by rwa [show 5*u+6=q+8 by omega]⟩
    have hh := physical hX hn hUwin
    have hV5 : 5<v := by rw [hV]; exact hh.2.2.1
    have hNo : ¬5∣v := no_small_prime (by decide) hv hV5
    have he : u%5≠target n%5 := by unfold target; omega
    refine ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨hUwin,hRt⟩,he⟩,?_⟩
    exact hV ▸ ⟨hv,hVP⟩
  · rintro ⟨u,hu,hL⟩
    obtain ⟨hS,_⟩ := mem_filter.mp hu
    obtain ⟨hWin,hR⟩ := mem_filter.mp hS
    obtain ⟨_,hu₅,hv₅,hqi,hpi,he,hpe,hqe⟩ := physical hX hn hWin
    let v := target n-u
    have hp2 : (linear v+2).primeFactorsList.length≤2 := by
      rw [hpe]
      exact Chen39HardUnion.two_factors_of_prime_product (by decide) hL.1
    have hq2 : (linear u+2).primeFactorsList.length≤2 := by
      rw [hqe]
      exact Chen39HardUnion.two_factors_of_prime_product (by decide) hR.1
    have ht : (linear u+6).Prime := by
      simpa only [show linear u+6=5*u+4 by unfold linear; omega] using hR.2.2.1
    have ht2 : (linear u+8).primeFactorsList.length≤2 := by
      simpa only [show linear u+8=5*u+6 by unfold linear; omega] using hR.2.2.2
    have h5 : (linear u)%5=3 := by unfold linear; omega
    have hn6 : n%6=4 := by have h := (mem_filter.mp hn).2; omega
    exact ⟨linear v,linear u,⟨(mem_filter.mp hn).1,hn6,hqi,hpi,he,hL.2,hR.2.1,ht,hp2,hq2,ht2⟩,h5⟩

#print axioms target_injective
#print axioms physical
#print axioms clean_wheel
#print axioms cannot_two_small_cuts
#print axioms physical_B_iff

end

end Chen39AffineFareyBGeometry

