import Chen39HardInventoryGrowth
import Chen39FastBPrimeOverlap

/-! Exact second moment on the B branch in the target class 16 modulo 30. -/
namespace Chen39HardBInventory

open Finset Filter ChenSquareSample Chen39NextPositive Sol39ChenObstruction
open Chen39RightInventoryGrowth Chen39HardInventoryGrowth Chen39MovingShiftUnion
open scoped Classical Pointwise Topology
noncomputable section
open private Sol39ChenObstruction.prime_of_five_mul_P2 from RightWindowHits

def band (N : ℕ) := Ioc (N+N/2) (7*N/4)

def lefts (N : ℕ) : Finset ℕ := (band N).filter fun p =>
  p%30=23 ∧ p.Prime ∧ ((p+2)/5).Prime

def rights (N : ℕ) : Finset ℕ := (band N).filter fun q =>
  q%30=23 ∧ IsChen q ∧ IsChen (q+6)

def fourPrimes (N δ : ℕ) : Finset ℕ := (Ioc N (2*N)).filter fun b =>
  b%30=23 ∧ b.Prime ∧ ((b+2)/5).Prime ∧ (b+δ).Prime ∧ ((b+δ+2)/5).Prime

theorem left_true {N p : ℕ} (hp : p∈lefts N) : IsChen p := by
  obtain ⟨_,hmod,hp,hv⟩ := mem_filter.mp hp
  let v := (p+2)/5
  have hfive : 5*v=p+2 := by dsimp [v]; omega
  have hlen := (Nat.perm_primeFactorsList_mul (by decide : (5:ℕ)≠0) hv.ne_zero).length_eq
  refine ⟨hp,?_⟩
  rw [←hfive]
  simpa [v,Nat.primeFactorsList_prime (by decide : Nat.Prime 5),Nat.primeFactorsList_prime hv]
    using le_of_eq hlen

theorem rights_subset_lefts (N : ℕ) : rights N ⊆ lefts N := by
  intro p hp
  obtain ⟨hb,hm,hC,_⟩ := mem_filter.mp hp
  have he : 5*((p+2)/5)=p+2 := by omega
  refine mem_filter.mpr ⟨hb,hm,hC.1,Sol39ChenObstruction.prime_of_five_mul_P2 (by omega) ?_⟩
  rw [he]
  exact hC.2

theorem sum_witness {X N p q : ℕ} {F : Finset ℕ} (hN : N=(X+1)/2)
    (hp : p∈lefts N) (hq : q∈F) (hF : F⊆rights N) : p+q∈witnessed X 30 16 F := by
  have hC := left_true hp
  obtain ⟨hpI,hpm,_,_⟩ := mem_filter.mp hp
  obtain ⟨hqI,hqm,hqC,hq6C⟩ := mem_filter.mp (hF hq)
  obtain ⟨hpLo,hpHi⟩ := mem_Ioc.mp hpI
  obtain ⟨hqLo,hqHi⟩ := mem_Ioc.mp hqI
  have hgood : p+q∈RightWindowHits X := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega,p,mem_range.mpr (by omega),hC,?_⟩
    simpa only [Nat.add_sub_cancel_left] using And.intro hqC hq6C
  exact mem_filter.mpr ⟨hgood,by omega,q,hq,by omega,by simpa only [Nat.add_sub_cancel] using hC,hqC,hq6C⟩

/-- Each true B right endpoint is a left endpoint as well. In particular,
a nonempty family of m such endpoints alone witnesses at least 2m−1 targets. -/
theorem sumset_lower {X N : ℕ} (hN : N=(X+1)/2) {F : Finset ℕ}
    (hne : F.Nonempty) (hF : F⊆rights N) :
    (lefts N).card+F.card-1 ≤ (witnessed X 30 16 F).card := by
  have hleft := hne.mono (hF.trans (rights_subset_lefts N))
  apply (cauchy_davenport_add_of_linearOrder_isCancelAdd hleft hne).trans
  apply card_le_card
  intro n hn
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_add.mp hn
  exact sum_witness hN hp hq hF

theorem pair_bound {N q r : ℕ} (hqr : q<r) :
    ((translates (fun _ => lefts N) q ∩ translates (fun _ => lefts N) r).card) ≤
      (fourPrimes N (r-q)).card := by
  apply card_le_card_of_injOn (fun n : ℕ => n-r)
  · intro n hn
    obtain ⟨hq,hr⟩ := mem_inter.mp hn
    obtain ⟨p,hp,heq⟩ := mem_image.mp hq
    obtain ⟨b,hb,her⟩ := mem_image.mp hr
    change p+q=n at heq
    change b+r=n at her
    obtain ⟨_,_,hP,hV⟩ := mem_filter.mp hp
    obtain ⟨hI,hm,hB,hU⟩ := mem_filter.mp hb
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hI
    change n-r∈fourPrimes N (r-q)
    rw [show n-r=b by omega]
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hm,hB,hU,?_⟩
    rw [show b+(r-q)=p by omega]
    exact ⟨hP,hV⟩
  · intro n hn m hm he
    obtain ⟨b,_,hbn⟩ := mem_image.mp (mem_inter.mp hn).2
    obtain ⟨a,_,ham⟩ := mem_image.mp (mem_inter.mp hm).2
    change b+r=n at hbn
    change a+r=m at ham
    change n-r=m-r at he
    omega

/-- Every target counted here is witnessed by a member of the supplied B family.
The sizes of both the left and the right prime stocks are explicit. -/
theorem target_count {X N : ℕ} (hN : N=(X+1)/2) (F : Finset ℕ)
    (hF : F ⊆ rights N) {B : ℝ} (hB : 0≤B)
    (hcoll : ∀ δ : ℕ, 0<δ → 30∣δ → δ≤3*N → ((fourPrimes N δ).card:ℝ)≤B) :
    (F.card:ℝ)*((lefts N).card:ℝ)^2 ≤
      ((witnessed X 30 16 F).card:ℝ)*(((lefts N).card:ℝ)+(F.card:ℝ)*B) := by
  let S := translates (fun _ => lefts N)
  have hsize (q : ℕ) : (S q).card=(lefts N).card :=
    card_image_of_injOn (fun _ _ _ _ h => Nat.add_right_cancel h)
  have hpair {q r : ℕ} (hq : q∈F) (hr : r∈F) (hqr : q<r) : ((S q∩S r).card:ℝ)≤B := by
    obtain ⟨hqI,hqm,_,_⟩ := mem_filter.mp (hF hq)
    obtain ⟨hrI,hrm,_,_⟩ := mem_filter.mp (hF hr)
    obtain ⟨_,hhi⟩ := mem_Ioc.mp hrI
    have hd : 30∣r-q := Nat.dvd_of_mod_eq_zero (by omega)
    exact (Nat.cast_le.mpr (pair_bound (N:=N) hqr)).trans (hcoll (r-q) (by omega) hd (by omega))
  have hU : F.biUnion S ⊆ witnessed X 30 16 F := by
    intro n hn
    obtain ⟨q,hq,hnq⟩ := mem_biUnion.mp hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hnq
    exact sum_witness hN hp hq hF
  have hu := finite_family_bound F S (A:=((lefts N).card:ℝ)) (B:=B) (by positivity) hB
    (fun q _ => by rw [hsize]) (by
      intro q hq r hr hne
      rcases lt_or_gt_of_ne hne with h|h
      · exact hpair hq hr h
      · simpa only [inter_comm] using hpair hr hq h)
  exact hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hU)) (by positivity))

theorem fourPrimes_subset {N δ : ℕ} (hδ : 30∣δ) :
    fourPrimes N δ ⊆ Chen39FastBPrimeOverlap.primeOverlap N δ := by
  obtain ⟨j,rfl⟩ := hδ
  intro b hb
  obtain ⟨hi,hm,hb,hv,hb',hv'⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hi,⟨hb,(b+2)/5,hv,by omega⟩,⟨hb',(b+30*j+2)/5,hv',by omega⟩⟩

/-- The common-core and B stocks are the only prime counts on the left.
The four-prime overlap is controlled uniformly for all distinct right pairs. -/
theorem true_stock_bound :
    ∃ K : ℝ, 0<K ∧ ∃ N₀ : ℕ, ∀ X N : ℕ, N=(X+1)/2 → N₀≤N →
      ∀ F⊆rights N, (F.card:ℝ)*((lefts N).card:ℝ)^2 ≤
        ((witnessed X 30 16 F).card:ℝ)*(((lefts N).card:ℝ)+(F.card:ℝ)*
          (K*(N:ℝ)*Chen39UniformShiftOverlap.logLogScale N^2/Real.log (N:ℝ)^4)) := by
  obtain ⟨K,hK,hBound⟩ := Chen39FastBPrimeOverlap.eventually_card_primeOverlap_le_log_four
  obtain ⟨T,h⟩ := eventually_atTop.mp hBound
  refine ⟨K,hK,T,?_⟩
  intro X N hN hT F hF
  apply target_count hN F hF (by positivity)
  intro δ hd h30 hsize
  exact (Nat.cast_le.mpr (card_le_card (fourPrimes_subset h30))).trans (h N hT δ hd h30 hsize)

#print axioms left_true
#print axioms sumset_lower
#print axioms pair_bound
#print axioms target_count
#print axioms true_stock_bound

end
end Chen39HardBInventory
