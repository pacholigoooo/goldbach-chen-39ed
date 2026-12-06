import Chen39FivePrimeCoverCore
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Chen39FivePrimeCover
open scoped Classical


private def smallPrimes : List ℕ := [11,13,17,19,23,29,31]
private def wheel : ℕ := 2*3*5*7*11*13*17*19*23*29*31

private def wheelPart (i : ℕ) : List ℕ :=
  (List.range' (128*i) 128).filter fun p => decide (31<p ∧ p<1348 ∧ p.Coprime wheel)

private theorem small_prime_mem {p : ℕ} (h11 : 11≤p) (h32 : p<32)
    (hp : p.Prime) : p∈smallPrimes := by
  interval_cases p <;> norm_num at hp <;> norm_num [smallPrimes]

private theorem medium_small_subset :
    smallPrimes.all (fun p => decide (p∈mediumPrimes))=true := by rfl

private theorem medium_wheel_0 : (wheelPart 0).all (fun p => decide (p∈mediumPrimes))=true := by rfl
private theorem medium_wheel_1 : (wheelPart 1).all (fun p => decide (p∈mediumPrimes))=true := by rfl
private theorem medium_wheel_2 : (wheelPart 2).all (fun p => decide (p∈mediumPrimes))=true := by rfl
private theorem medium_wheel_3 : (wheelPart 3).all (fun p => decide (p∈mediumPrimes))=true := by rfl
private theorem medium_wheel_4 : (wheelPart 4).all (fun p => decide (p∈mediumPrimes))=true := by rfl
private theorem medium_wheel_5 : (wheelPart 5).all (fun p => decide (p∈mediumPrimes))=true := by rfl
private theorem medium_wheel_6 : (wheelPart 6).all (fun p => decide (p∈mediumPrimes))=true := by rfl
private theorem medium_wheel_7 : (wheelPart 7).all (fun p => decide (p∈mediumPrimes))=true := by rfl
private theorem medium_wheel_8 : (wheelPart 8).all (fun p => decide (p∈mediumPrimes))=true := by rfl
private theorem medium_wheel_9 : (wheelPart 9).all (fun p => decide (p∈mediumPrimes))=true := by rfl
private theorem medium_wheel_10 : (wheelPart 10).all (fun p => decide (p∈mediumPrimes))=true := by rfl
 
private theorem medium_wheels (i : Fin 11) :
    (wheelPart i.val).all (fun p => decide (p∈mediumPrimes))=true := by
  fin_cases i
  · exact medium_wheel_0
  · exact medium_wheel_1
  · exact medium_wheel_2
  · exact medium_wheel_3
  · exact medium_wheel_4
  · exact medium_wheel_5
  · exact medium_wheel_6
  · exact medium_wheel_7
  · exact medium_wheel_8
  · exact medium_wheel_9
  · exact medium_wheel_10
 
private theorem coprime_wheel {p : ℕ} (hp : p.Prime) (hpSize : 31<p) : p.Coprime wheel := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  simp only [wheel,hp.dvd_mul,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  all_goals
    have := Nat.le_of_dvd (by decide) h
    omega

theorem medium_prime_mem :
    ∀ p : Fin 1348, 11≤p.val → p.val.Prime → p.val∈mediumPrimes := by
  intro p h11 hp
  by_cases hSmall : p.val<32
  · have hMem : p.val∈smallPrimes := small_prime_mem h11 hSmall hp
    exact of_decide_eq_true (List.all_eq_true.mp medium_small_subset p.val hMem)
  · have hi : p.val/128<11 := by have := p.isLt; omega
    have hc : p.val.Coprime wheel := coprime_wheel hp (by omega)
    let i : Fin 11 := ⟨p.val/128,hi⟩
    have hMem : p.val∈wheelPart i.val := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range'_1.mpr ?_,decide_eq_true ⟨by omega,p.isLt,hc⟩⟩
      dsimp [i]
      omega
    exact of_decide_eq_true (List.all_eq_true.mp (medium_wheels i) p.val hMem)

private theorem light_parts_cover :
    (List.range 23).flatMap lightPart = lightPrimes := by rfl

private theorem light_part_valid_0 : (lightPart 0).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_1 : (lightPart 1).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_2 : (lightPart 2).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_3 : (lightPart 3).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_4 : (lightPart 4).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_5 : (lightPart 5).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_6 : (lightPart 6).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_7 : (lightPart 7).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_8 : (lightPart 8).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_9 : (lightPart 9).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_10 : (lightPart 10).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_11 : (lightPart 11).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_12 : (lightPart 12).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_13 : (lightPart 13).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_14 : (lightPart 14).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_15 : (lightPart 15).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_16 : (lightPart 16).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_17 : (lightPart 17).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_18 : (lightPart 18).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_19 : (lightPart 19).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_20 : (lightPart 20).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_21 : (lightPart 21).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl
private theorem light_part_valid_22 : (lightPart 22).all (fun p => histogramOK 4 11 (residues p pointList))=true := by rfl

private theorem light_part_valid (i : Fin 23) : (lightPart i.val).all (fun p => histogramOK 4 11 (residues p pointList))=true := by
  fin_cases i
  · exact light_part_valid_0
  · exact light_part_valid_1
  · exact light_part_valid_2
  · exact light_part_valid_3
  · exact light_part_valid_4
  · exact light_part_valid_5
  · exact light_part_valid_6
  · exact light_part_valid_7
  · exact light_part_valid_8
  · exact light_part_valid_9
  · exact light_part_valid_10
  · exact light_part_valid_11
  · exact light_part_valid_12
  · exact light_part_valid_13
  · exact light_part_valid_14
  · exact light_part_valid_15
  · exact light_part_valid_16
  · exact light_part_valid_17
  · exact light_part_valid_18
  · exact light_part_valid_19
  · exact light_part_valid_20
  · exact light_part_valid_21
  · exact light_part_valid_22

theorem outside_heavy_certificate :
    lightPrimes.all (fun p => histogramOK 4 11 (residues p pointList))=true := by
  apply List.all_eq_true.mpr
  intro p hp
  rw [←light_parts_cover] at hp
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hp
  exact List.all_eq_true.mp (light_part_valid ⟨i,List.mem_range.mp hi⟩) p hm


end Chen39FivePrimeCover
