import Chen39PrimeQReverseActual
import Chen39SemiprimePhysicalLimit

/-! The sorted two-prime stock on the identical q+6 line. -/

namespace Chen39PrimeQReverseBand

open Finset Filter Chen39SemiprimePhysical
open Chen39PrimeQTwoCompanions (primeWindow)
open scoped Topology Classical
noncomputable section

open private Chen39SemiprimePhysical.sorted_unique from Chen39SemiprimePhysical

def projected (X : ℕ) (a b : ℝ) : Finset ℕ :=
  (sorted X a b).image (fun p => p.1*p.2-6)

/-- The actual physical q-value has multiplicity one in the sorted stock. -/
theorem card_projected (X : ℕ) (a b : ℝ) :
    (projected X a b).card = (sorted X a b).card := by
  unfold projected
  apply card_image_of_injOn
  rintro ⟨r,s⟩ h₁ ⟨u,v⟩ h₂ he
  obtain ⟨hBox₁,hOrder₁,_,_,hLow₁,_⟩ := mem_filter.mp h₁
  obtain ⟨hBox₂,hOrder₂,_,_,hLow₂,_⟩ := mem_filter.mp h₂
  obtain ⟨hr,hs⟩ := mem_product.mp hBox₁
  obtain ⟨hu,hv⟩ := mem_product.mp hBox₂
  have hEq : r*s=u*v := by
    change r*s-6=u*v-6 at he
    change 5*X/6+6 < r*s at hLow₁
    change 5*X/6+6 < u*v at hLow₂
    omega
  exact Chen39SemiprimePhysical.sorted_unique
    (Nat.mem_primesLE.mp hr).2 (Nat.mem_primesLE.mp hs).2
    (Nat.mem_primesLE.mp hu).2 (Nat.mem_primesLE.mp hv).2 hOrder₁ hOrder₂ hEq

theorem mem_projected {X q : ℕ} {a b : ℝ} :
    q ∈ projected X a b ↔ q ∈ primeWindow X ∧
      ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r ≤ s ∧ r ≤ X ∧ s ≤ X ∧
        (X:ℝ)^a ≤ r ∧ (r:ℝ) ≤ (X:ℝ)^b ∧ r*s=q+6 := by
  constructor
  · intro h
    obtain ⟨⟨r,s⟩,hP,hq⟩ := mem_image.mp h
    obtain ⟨hBox,hOrder,hA,hB,hLow,hHi⟩ := mem_filter.mp hP
    obtain ⟨hr,hs⟩ := mem_product.mp hBox
    obtain ⟨hrX,hrP⟩ := Nat.mem_primesLE.mp hr
    obtain ⟨hsX,hsP⟩ := Nat.mem_primesLE.mp hs
    change r*s-6=q at hq
    change 5*X/6+6 < r*s at hLow
    change r*s ≤ 7*X/8+6 at hHi
    have he : r*s=q+6 := by omega
    refine ⟨mem_Ioc.mpr ⟨?_,?_⟩, r,s,hrP,hsP,hOrder,hrX,hsX,hA,hB,he⟩
    · omega
    · change q≤7*(5*X)/40
      omega
  · rintro ⟨hW,r,s,hr,hs,hOrder,hrX,hsX,hA,hB,hprod⟩
    obtain ⟨hLow,hHi⟩ := mem_Ioc.mp hW
    refine mem_image.mpr ⟨(r,s),mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hrX,hr⟩,Nat.mem_primesLE.mpr ⟨hsX,hs⟩⟩,
      hOrder,hA,hB,?_,?_⟩,?_⟩
    · change 5*X/6+6 < r*s
      omega
    · change r*s≤7*X/8+6
      omega
    · change r*s-6=q
      omega

theorem projected_band_limit {a b : ℝ} (ha : 0<a) (hab : a<b) (hb : b≤1/2) :
    Tendsto (fun X : ℕ => ((projected X a b).card:ℝ)*Real.log X/X) atTop
      (𝓝 ((Real.log (b/a)+Real.log ((1-a)/(1-b)))/24)) := by
  simpa only [card_projected] using Chen39SemiprimePhysicalLimit.sorted_band_limit ha hab hb

#print axioms mem_projected
#print axioms projected_band_limit

end
end Chen39PrimeQReverseBand
