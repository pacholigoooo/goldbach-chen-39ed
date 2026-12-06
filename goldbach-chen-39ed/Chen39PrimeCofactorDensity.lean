import Chen39CofactorPrimeSieve
import QuantRowsToJoint39FourMoment

/-! Exact common local factors for the Chen sieve and the prime cofactor sieve. -/

namespace Chen39PrimeCofactorDensity

open Finset ChenSquareSample ChenSquareSample.BrunCut ChenSquareSample.WindowModel ChenSquareSample.RoughModel
open Chen39CofactorPrimeSieve QuantRowsToJoint39FourMoment
open scoped Classical
noncomputable section

def forbiddenCount (n ℓ : ℕ) : ℕ :=
  if h : ℓ.Prime then
    haveI : Fact ℓ.Prime := ⟨h⟩
    (forbiddenUnits n ℓ).card
  else 0

private theorem translated_roots (n ℓ : ℕ) :
    (ChenSixRoughWindow.rawRoots n ℓ).image (fun q => q+8) =
      insert 0 (companionRoots n ℓ) := by
  have h₂ : (-(2:ZMod ℓ))+8=6 := by ring
  have h₆ : (-(6:ZMod ℓ))+8=2 := by ring
  have hn : ((n:ZMod ℓ)+2)+8=n+10 := by ring
  ext x
  simp only [ChenSixRoughWindow.rawRoots,companionRoots,image_insert,image_singleton,
    zero_add,h₂,h₆,neg_add_cancel,hn,mem_insert,mem_singleton]
  tauto

theorem six_card_eq_one_add {n ℓ : ℕ} (hp : ℓ.Prime) (hℓ : 7 < ℓ) :
    (rightRoots n ℓ).card = 1 + forbiddenCount n ℓ := by
  have : Fact ℓ.Prime := ⟨hp⟩
  have h5 : (5 : ZMod ℓ) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 5 < ℓ) ((ZMod.natCast_eq_zero_iff 5 ℓ).mp h)
  let S := companionRoots n ℓ
  have hIm : (forbiddenUnits n ℓ).image (fun a => (5:ZMod ℓ)*a) = S.erase 0 := by
    ext b
    refine ⟨?_,?_⟩
    · rintro hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp ha).2
      exact mem_erase.mpr ⟨mul_ne_zero h5 h₁,h₂⟩
    · intro hb
      obtain ⟨hb₀,hbS⟩ := mem_erase.mp hb
      have he : (5:ZMod ℓ)*(b/5)=b := by field_simp
      exact mem_image.mpr ⟨b/5,mem_filter.mpr ⟨mem_univ _,div_ne_zero hb₀ h5,by rwa [he]⟩,he⟩
  have hforb : (S.erase 0).card = (forbiddenUnits n ℓ).card := by
    rw [← hIm,card_image_of_injective _ (fun a b h => mul_left_cancel₀ h5 h)]
  have hSame : insert 0 S = insert 0 (S.erase 0) := by
    ext x
    by_cases hx : x=0 <;> simp [hx]
  have hRC : (ChenSixRoughWindow.rawRoots n ℓ).card = (insert 0 S).card := by
    rw [← translated_roots,card_image_of_injective _ (fun a b h => add_right_cancel h)]
  have hz : (0:ZMod ℓ) ∉ S.erase 0 := by simp
  rw [rightRoots,ite_eq_left hℓ,hRC,hSame,card_insert_of_notMem hz,hforb]
  simp [forbiddenCount,hp,Nat.add_comm]

/-- Colliding companion roots are counted once even at primes dividing a
target-dependent difference of forms. -/
theorem local_factor {n ℓ : ℕ} (hp : ℓ.Prime) (hℓ : 7 < ℓ) :
    (1-1/(ℓ:ℝ)) * (1 - (forbiddenCount n ℓ : ℝ)/((ℓ:ℝ)-1)) =
      1 - localMass (rightRoots n) ℓ := by
  rw [localMass,six_card_eq_one_add hp hℓ,Nat.cast_add,Nat.cast_one]
  have h₀ : (ℓ:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hℓ' : (7:ℝ) < ℓ := by exact_mod_cast hℓ
  have h₁ : (ℓ:ℝ)-1 ≠ 0 := by linarith only [hℓ']
  field_simp [h₀,h₁]
  ring

def largePrimes (w : ℕ) := w.primesLE.filter fun ℓ => 7<ℓ

theorem finite_euler (n w : ℕ) :
    (∏ ℓ ∈ largePrimes w, (1-1/(ℓ:ℝ))) *
      (∏ ℓ ∈ largePrimes w, (1 - (forbiddenCount n ℓ : ℝ)/((ℓ:ℝ)-1))) =
      density (rightRoots n) w := by
  rw [← prod_mul_distrib]
  calc
    _ = ∏ ℓ ∈ largePrimes w, (1 - localMass (rightRoots n) ℓ) := by
      apply prod_congr rfl
      intro ℓ hℓ
      exact local_factor (Nat.prime_of_mem_primesLE (mem_filter.mp hℓ).1) (mem_filter.mp hℓ).2
    _ = _ := by
      unfold density
      apply prod_subset (filter_subset ..)
      intro ℓ hp hs
      have hle : ¬7<ℓ := fun hl => hs (mem_filter.mpr ⟨hp,hl⟩)
      simp [localMass,rightRoots,hle]

#print axioms six_card_eq_one_add
#print axioms local_factor
#print axioms finite_euler

end
end Chen39PrimeCofactorDensity
