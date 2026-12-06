import Chen39FivePrimeCoverCore

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Chen39FivePrimeCover
open scoped Classical


private theorem row_valid_0_0 : rowsOK none none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_0_1 : rowsOK none (some 0) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_0_2 : rowsOK none (some 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_0_3 : rowsOK none (some 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_0_4 : rowsOK none (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_0_5 : rowsOK none (some 4) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_0_6 : rowsOK none (some 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_0_7 : rowsOK none (some 6) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_1_0 : rowsOK (some 0) none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_1_1 : rowsOK (some 0) (some 0) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_1_2 : rowsOK (some 0) (some 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_1_3 : rowsOK (some 0) (some 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_1_4 : rowsOK (some 0) (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_1_5 : rowsOK (some 0) (some 4) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_1_6 : rowsOK (some 0) (some 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_1_7 : rowsOK (some 0) (some 6) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_2_0 : rowsOK (some 1) none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_2_1 : rowsOK (some 1) (some 0) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_2_2 : rowsOK (some 1) (some 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_2_3 : rowsOK (some 1) (some 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_2_4 : rowsOK (some 1) (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_2_5 : rowsOK (some 1) (some 4) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_2_6 : rowsOK (some 1) (some 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_2_7 : rowsOK (some 1) (some 6) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_3_0 : rowsOK (some 2) none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_3_1 : rowsOK (some 2) (some 0) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_3_2 : rowsOK (some 2) (some 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_3_3 : rowsOK (some 2) (some 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_3_4 : rowsOK (some 2) (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_3_5 : rowsOK (some 2) (some 4) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_3_6 : rowsOK (some 2) (some 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_3_7 : rowsOK (some 2) (some 6) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_4_0 : rowsOK (some 3) none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_4_1 : rowsOK (some 3) (some 0) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_4_2 : rowsOK (some 3) (some 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_4_3 : rowsOK (some 3) (some 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_4_4 : rowsOK (some 3) (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_4_5 : rowsOK (some 3) (some 4) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_4_6 : rowsOK (some 3) (some 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_4_7 : rowsOK (some 3) (some 6) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_5_0 : rowsOK (some 4) none := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_5_1 : rowsOK (some 4) (some 0) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_5_2 : rowsOK (some 4) (some 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_5_3 : rowsOK (some 4) (some 2) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_5_4 : rowsOK (some 4) (some 3) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_5_5 : rowsOK (some 4) (some 4) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_5_6 : rowsOK (some 4) (some 5) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl
private theorem row_valid_5_7 : rowsOK (some 4) (some 6) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rfl

private theorem row_valid_0 (b : Option (Fin 7)) : rowsOK none b := by
  cases b with
  | none => exact row_valid_0_0
  | some b =>
    fin_cases b
    · exact row_valid_0_1
    · exact row_valid_0_2
    · exact row_valid_0_3
    · exact row_valid_0_4
    · exact row_valid_0_5
    · exact row_valid_0_6
    · exact row_valid_0_7

private theorem row_valid_1 (b : Option (Fin 7)) : rowsOK (some 0) b := by
  cases b with
  | none => exact row_valid_1_0
  | some b =>
    fin_cases b
    · exact row_valid_1_1
    · exact row_valid_1_2
    · exact row_valid_1_3
    · exact row_valid_1_4
    · exact row_valid_1_5
    · exact row_valid_1_6
    · exact row_valid_1_7

private theorem row_valid_2 (b : Option (Fin 7)) : rowsOK (some 1) b := by
  cases b with
  | none => exact row_valid_2_0
  | some b =>
    fin_cases b
    · exact row_valid_2_1
    · exact row_valid_2_2
    · exact row_valid_2_3
    · exact row_valid_2_4
    · exact row_valid_2_5
    · exact row_valid_2_6
    · exact row_valid_2_7

private theorem row_valid_3 (b : Option (Fin 7)) : rowsOK (some 2) b := by
  cases b with
  | none => exact row_valid_3_0
  | some b =>
    fin_cases b
    · exact row_valid_3_1
    · exact row_valid_3_2
    · exact row_valid_3_3
    · exact row_valid_3_4
    · exact row_valid_3_5
    · exact row_valid_3_6
    · exact row_valid_3_7

private theorem row_valid_4 (b : Option (Fin 7)) : rowsOK (some 3) b := by
  cases b with
  | none => exact row_valid_4_0
  | some b =>
    fin_cases b
    · exact row_valid_4_1
    · exact row_valid_4_2
    · exact row_valid_4_3
    · exact row_valid_4_4
    · exact row_valid_4_5
    · exact row_valid_4_6
    · exact row_valid_4_7

private theorem row_valid_5 (b : Option (Fin 7)) : rowsOK (some 4) b := by
  cases b with
  | none => exact row_valid_5_0
  | some b =>
    fin_cases b
    · exact row_valid_5_1
    · exact row_valid_5_2
    · exact row_valid_5_3
    · exact row_valid_5_4
    · exact row_valid_5_5
    · exact row_valid_5_6
    · exact row_valid_5_7

theorem row_cert (a : Option (Fin 5)) (b : Option (Fin 7)) : rowsOK a b := by
  cases a with
  | none => exact row_valid_0 b
  | some a =>
    fin_cases a
    · exact row_valid_1 b
    · exact row_valid_2 b
    · exact row_valid_3 b
    · exact row_valid_4 b
    · exact row_valid_5 b


end Chen39FivePrimeCover
