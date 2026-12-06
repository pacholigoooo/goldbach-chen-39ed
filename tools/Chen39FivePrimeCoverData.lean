import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Lean.Elab.Tactic.Omega

/-! True five-prime residue coverage. A binary histogram certificate
bounds each modulus in the 48 actual rows. All finite arithmetic is
checked by kernel reduction and the transfer uses the literal original window.
-/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Chen39FivePrimeCover

open Finset
open scoped Classical

abbrev P2 (n : ℕ) : Prop := n.primeFactorsList.length ≤ 2

abbrev RightEndpoint (q : ℕ) : Prop :=
  (q.Prime ∧ P2 (q + 2)) ∧ (q + 6).Prime ∧ P2 (q + 6 + 2)

/-- Both left affine forms must avoid the prime modulus. -/
def Avoids (n ell q : ℕ) : Prop :=
  q % ell ≠ n % ell ∧ q % ell ≠ (n + 2) % ell

instance (n ell q : ℕ) : Decidable (Avoids n ell q) :=
  inferInstanceAs (Decidable (_ ∧ _))

private structure FactorRow where
  q : ℕ
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq

private def factorRows : List FactorRow := [
  ⟨5,1,7,1,13⟩,
  ⟨11,1,13,1,19⟩,
  ⟨17,1,19,5,5⟩,
  ⟨23,5,5,1,31⟩,
  ⟨41,1,43,7,7⟩,
  ⟨47,7,7,5,11⟩,
  ⟨53,5,11,1,61⟩,
  ⟨83,5,17,7,13⟩,
  ⟨101,1,103,1,109⟩,
  ⟨107,1,109,5,23⟩,
  ⟨131,7,19,1,139⟩,
  ⟨191,1,193,1,199⟩,
  ⟨227,1,229,5,47⟩,
  ⟨233,5,47,1,241⟩,
  ⟨251,11,23,7,37⟩,
  ⟨257,7,37,5,53⟩,
  ⟨263,5,53,1,271⟩,
  ⟨311,1,313,11,29⟩,
  ⟨347,1,349,5,71⟩,
  ⟨353,5,71,19,19⟩,
  ⟨443,5,89,11,41⟩,
  ⟨461,1,463,7,67⟩,
  ⟨503,5,101,7,73⟩,
  ⟨557,13,43,5,113⟩,
  ⟨563,5,113,1,571⟩,
  ⟨641,1,643,11,59⟩,
  ⟨647,11,59,5,131⟩,
  ⟨653,5,131,1,661⟩,
  ⟨677,7,97,5,137⟩,
  ⟨821,1,823,1,829⟩,
  ⟨857,1,859,5,173⟩,
  ⟨881,1,883,7,127⟩,
  ⟨941,23,41,13,73⟩,
  ⟨947,13,73,5,191⟩,
  ⟨971,7,139,11,89⟩,
  ⟨977,11,89,5,197⟩,
  ⟨1091,1,1093,7,157⟩,
  ⟨1187,29,41,5,239⟩,
  ⟨1277,1,1279,5,257⟩,
  ⟨1283,5,257,1,1291⟩,
  ⟨1361,29,47,37,37⟩,
  ⟨1481,1,1483,1,1489⟩,
  ⟨1553,5,311,7,223⟩,
  ⟨1601,7,229,1,1609⟩,
  ⟨1871,1,1873,1,1879⟩,
  ⟨1901,11,173,23,83⟩,
  ⟨1907,23,83,5,383⟩,
  ⟨1997,1,1999,5,401⟩,
  ⟨2081,1,2083,1,2089⟩,
  ⟨2207,47,47,5,443⟩,
  ⟨2237,1,2239,5,449⟩,
  ⟨2333,5,467,1,2341⟩,
  ⟨2351,13,181,7,337⟩,
  ⟨2411,19,127,41,59⟩,
  ⟨2441,7,349,31,79⟩,
  ⟨2543,5,509,1,2551⟩,
  ⟨2837,17,167,5,569⟩,
  ⟨2957,11,269,5,593⟩,
  ⟨2963,5,593,1,2971⟩,
  ⟨3083,5,617,11,281⟩,
  ⟨3251,1,3253,1,3259⟩,
  ⟨3407,7,487,5,683⟩,
  ⟨3461,1,3463,1,3469⟩,
  ⟨3671,1,3673,13,283⟩,
  ⟨3761,53,71,1,3769⟩,
  ⟨3797,29,131,5,761⟩,
  ⟨4001,1,4003,19,211⟩,
  ⟨4127,1,4129,5,827⟩,
  ⟨4133,5,827,41,101⟩,
  ⟨4211,11,383,1,4219⟩,
  ⟨4283,5,857,7,613⟩,
  ⟨4391,23,191,53,83⟩,
  ⟨4637,1,4639,5,929⟩,
  ⟨4643,5,929,1,4651⟩,
  ⟨4931,1,4933,11,449⟩,
  ⟨5147,19,271,5,1031⟩,
  ⟨5297,7,757,5,1061⟩,
  ⟨5303,5,1061,47,113⟩,
  ⟨5381,7,769,17,317⟩,
  ⟨5471,13,421,1,5479⟩,
  ⟨5477,1,5479,5,1097⟩,
  ⟨5501,1,5503,7,787⟩,
  ⟨5651,1,5653,1,5659⟩,
  ⟨5801,7,829,37,157⟩,
  ⟨5807,37,157,5,1163⟩,
  ⟨5897,17,347,5,1181⟩,
  ⟨5981,31,193,53,113⟩,
  ⟨6311,59,107,71,89⟩,
  ⟨6827,1,6829,5,1367⟩,
  ⟨6863,5,1373,1,6871⟩,
  ⟨6971,19,367,7,997⟩,
  ⟨7121,17,419,1,7129⟩,
  ⟨7247,11,659,5,1451⟩,
  ⟨7451,29,257,1,7459⟩,
  ⟨7481,7,1069,1,7489⟩,
  ⟨7541,19,397,1,7549⟩,
  ⟨7901,7,1129,11,719⟩,
  ⟨8081,59,137,1,8089⟩,
  ⟨8087,1,8089,5,1619⟩
]

private def ValidFactorRow (c : FactorRow) : Prop :=
  5≤c.q ∧ c.q≤8087 ∧ c.q%6=5 ∧ c.q.Prime ∧ (c.q+6).Prime ∧
    (c.x=1 ∨ c.x.Prime) ∧ c.y.Prime ∧ c.q+2=c.x*c.y ∧
    (c.u=1 ∨ c.u.Prime) ∧ c.v.Prime ∧ c.q+8=c.u*c.v

private theorem factor_valid_0 : ValidFactorRow ⟨5,1,7,1,13⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_1 : ValidFactorRow ⟨11,1,13,1,19⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_2 : ValidFactorRow ⟨17,1,19,5,5⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_3 : ValidFactorRow ⟨23,5,5,1,31⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_4 : ValidFactorRow ⟨41,1,43,7,7⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_5 : ValidFactorRow ⟨47,7,7,5,11⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_6 : ValidFactorRow ⟨53,5,11,1,61⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_7 : ValidFactorRow ⟨83,5,17,7,13⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_8 : ValidFactorRow ⟨101,1,103,1,109⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_9 : ValidFactorRow ⟨107,1,109,5,23⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_10 : ValidFactorRow ⟨131,7,19,1,139⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_11 : ValidFactorRow ⟨191,1,193,1,199⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_12 : ValidFactorRow ⟨227,1,229,5,47⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_13 : ValidFactorRow ⟨233,5,47,1,241⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_14 : ValidFactorRow ⟨251,11,23,7,37⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_15 : ValidFactorRow ⟨257,7,37,5,53⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_16 : ValidFactorRow ⟨263,5,53,1,271⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_17 : ValidFactorRow ⟨311,1,313,11,29⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_18 : ValidFactorRow ⟨347,1,349,5,71⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_19 : ValidFactorRow ⟨353,5,71,19,19⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_20 : ValidFactorRow ⟨443,5,89,11,41⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_21 : ValidFactorRow ⟨461,1,463,7,67⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_22 : ValidFactorRow ⟨503,5,101,7,73⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_23 : ValidFactorRow ⟨557,13,43,5,113⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_24 : ValidFactorRow ⟨563,5,113,1,571⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_25 : ValidFactorRow ⟨641,1,643,11,59⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_26 : ValidFactorRow ⟨647,11,59,5,131⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_27 : ValidFactorRow ⟨653,5,131,1,661⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_28 : ValidFactorRow ⟨677,7,97,5,137⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_29 : ValidFactorRow ⟨821,1,823,1,829⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_30 : ValidFactorRow ⟨857,1,859,5,173⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_31 : ValidFactorRow ⟨881,1,883,7,127⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_32 : ValidFactorRow ⟨941,23,41,13,73⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_33 : ValidFactorRow ⟨947,13,73,5,191⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_34 : ValidFactorRow ⟨971,7,139,11,89⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_35 : ValidFactorRow ⟨977,11,89,5,197⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_36 : ValidFactorRow ⟨1091,1,1093,7,157⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_37 : ValidFactorRow ⟨1187,29,41,5,239⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_38 : ValidFactorRow ⟨1277,1,1279,5,257⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_39 : ValidFactorRow ⟨1283,5,257,1,1291⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_40 : ValidFactorRow ⟨1361,29,47,37,37⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_41 : ValidFactorRow ⟨1481,1,1483,1,1489⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_42 : ValidFactorRow ⟨1553,5,311,7,223⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_43 : ValidFactorRow ⟨1601,7,229,1,1609⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_44 : ValidFactorRow ⟨1871,1,1873,1,1879⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_45 : ValidFactorRow ⟨1901,11,173,23,83⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_46 : ValidFactorRow ⟨1907,23,83,5,383⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_47 : ValidFactorRow ⟨1997,1,1999,5,401⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_48 : ValidFactorRow ⟨2081,1,2083,1,2089⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_49 : ValidFactorRow ⟨2207,47,47,5,443⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_50 : ValidFactorRow ⟨2237,1,2239,5,449⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_51 : ValidFactorRow ⟨2333,5,467,1,2341⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_52 : ValidFactorRow ⟨2351,13,181,7,337⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_53 : ValidFactorRow ⟨2411,19,127,41,59⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_54 : ValidFactorRow ⟨2441,7,349,31,79⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_55 : ValidFactorRow ⟨2543,5,509,1,2551⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_56 : ValidFactorRow ⟨2837,17,167,5,569⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_57 : ValidFactorRow ⟨2957,11,269,5,593⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_58 : ValidFactorRow ⟨2963,5,593,1,2971⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_59 : ValidFactorRow ⟨3083,5,617,11,281⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_60 : ValidFactorRow ⟨3251,1,3253,1,3259⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_61 : ValidFactorRow ⟨3407,7,487,5,683⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_62 : ValidFactorRow ⟨3461,1,3463,1,3469⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_63 : ValidFactorRow ⟨3671,1,3673,13,283⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_64 : ValidFactorRow ⟨3761,53,71,1,3769⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_65 : ValidFactorRow ⟨3797,29,131,5,761⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_66 : ValidFactorRow ⟨4001,1,4003,19,211⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_67 : ValidFactorRow ⟨4127,1,4129,5,827⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_68 : ValidFactorRow ⟨4133,5,827,41,101⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_69 : ValidFactorRow ⟨4211,11,383,1,4219⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_70 : ValidFactorRow ⟨4283,5,857,7,613⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_71 : ValidFactorRow ⟨4391,23,191,53,83⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_72 : ValidFactorRow ⟨4637,1,4639,5,929⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_73 : ValidFactorRow ⟨4643,5,929,1,4651⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_74 : ValidFactorRow ⟨4931,1,4933,11,449⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_75 : ValidFactorRow ⟨5147,19,271,5,1031⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_76 : ValidFactorRow ⟨5297,7,757,5,1061⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_77 : ValidFactorRow ⟨5303,5,1061,47,113⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_78 : ValidFactorRow ⟨5381,7,769,17,317⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_79 : ValidFactorRow ⟨5471,13,421,1,5479⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_80 : ValidFactorRow ⟨5477,1,5479,5,1097⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_81 : ValidFactorRow ⟨5501,1,5503,7,787⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_82 : ValidFactorRow ⟨5651,1,5653,1,5659⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_83 : ValidFactorRow ⟨5801,7,829,37,157⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_84 : ValidFactorRow ⟨5807,37,157,5,1163⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_85 : ValidFactorRow ⟨5897,17,347,5,1181⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_86 : ValidFactorRow ⟨5981,31,193,53,113⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_87 : ValidFactorRow ⟨6311,59,107,71,89⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_88 : ValidFactorRow ⟨6827,1,6829,5,1367⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_89 : ValidFactorRow ⟨6863,5,1373,1,6871⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_90 : ValidFactorRow ⟨6971,19,367,7,997⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_91 : ValidFactorRow ⟨7121,17,419,1,7129⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_92 : ValidFactorRow ⟨7247,11,659,5,1451⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_93 : ValidFactorRow ⟨7451,29,257,1,7459⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_94 : ValidFactorRow ⟨7481,7,1069,1,7489⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_95 : ValidFactorRow ⟨7541,19,397,1,7549⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_96 : ValidFactorRow ⟨7901,7,1129,11,719⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_97 : ValidFactorRow ⟨8081,59,137,1,8089⟩ := by norm_num [ValidFactorRow]
private theorem factor_valid_98 : ValidFactorRow ⟨8087,1,8089,5,1619⟩ := by norm_num [ValidFactorRow]
 
private theorem factorRows_valid :
    ∀ c ∈ factorRows.toFinset, ValidFactorRow c := by
  intro c hc
  have he : c∈factorRows := List.mem_toFinset.mp hc
  simp only [factorRows,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact factor_valid_0
  · exact factor_valid_1
  · exact factor_valid_2
  · exact factor_valid_3
  · exact factor_valid_4
  · exact factor_valid_5
  · exact factor_valid_6
  · exact factor_valid_7
  · exact factor_valid_8
  · exact factor_valid_9
  · exact factor_valid_10
  · exact factor_valid_11
  · exact factor_valid_12
  · exact factor_valid_13
  · exact factor_valid_14
  · exact factor_valid_15
  · exact factor_valid_16
  · exact factor_valid_17
  · exact factor_valid_18
  · exact factor_valid_19
  · exact factor_valid_20
  · exact factor_valid_21
  · exact factor_valid_22
  · exact factor_valid_23
  · exact factor_valid_24
  · exact factor_valid_25
  · exact factor_valid_26
  · exact factor_valid_27
  · exact factor_valid_28
  · exact factor_valid_29
  · exact factor_valid_30
  · exact factor_valid_31
  · exact factor_valid_32
  · exact factor_valid_33
  · exact factor_valid_34
  · exact factor_valid_35
  · exact factor_valid_36
  · exact factor_valid_37
  · exact factor_valid_38
  · exact factor_valid_39
  · exact factor_valid_40
  · exact factor_valid_41
  · exact factor_valid_42
  · exact factor_valid_43
  · exact factor_valid_44
  · exact factor_valid_45
  · exact factor_valid_46
  · exact factor_valid_47
  · exact factor_valid_48
  · exact factor_valid_49
  · exact factor_valid_50
  · exact factor_valid_51
  · exact factor_valid_52
  · exact factor_valid_53
  · exact factor_valid_54
  · exact factor_valid_55
  · exact factor_valid_56
  · exact factor_valid_57
  · exact factor_valid_58
  · exact factor_valid_59
  · exact factor_valid_60
  · exact factor_valid_61
  · exact factor_valid_62
  · exact factor_valid_63
  · exact factor_valid_64
  · exact factor_valid_65
  · exact factor_valid_66
  · exact factor_valid_67
  · exact factor_valid_68
  · exact factor_valid_69
  · exact factor_valid_70
  · exact factor_valid_71
  · exact factor_valid_72
  · exact factor_valid_73
  · exact factor_valid_74
  · exact factor_valid_75
  · exact factor_valid_76
  · exact factor_valid_77
  · exact factor_valid_78
  · exact factor_valid_79
  · exact factor_valid_80
  · exact factor_valid_81
  · exact factor_valid_82
  · exact factor_valid_83
  · exact factor_valid_84
  · exact factor_valid_85
  · exact factor_valid_86
  · exact factor_valid_87
  · exact factor_valid_88
  · exact factor_valid_89
  · exact factor_valid_90
  · exact factor_valid_91
  · exact factor_valid_92
  · exact factor_valid_93
  · exact factor_valid_94
  · exact factor_valid_95
  · exact factor_valid_96
  · exact factor_valid_97
  · exact factor_valid_98

def pointList : List ℕ := factorRows.map FactorRow.q

theorem pointList_nodup : pointList.Nodup := by decide +kernel

def endpoints : Finset ℕ := pointList.toFinset

private theorem prime_has_P2 {p : ℕ} (hp : p.Prime) : P2 p := by
  change p.primeFactorsList.length ≤ 2
  rw [Nat.primeFactorsList_prime hp]
  simp

private theorem two_primes_have_P2 {p r : ℕ} (hp : p.Prime) (hr : r.Prime) : P2 (p * r) := by
  have h := (Nat.perm_primeFactorsList_mul hp.ne_zero hr.ne_zero).length_eq
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hr] at h
  exact h.le

private theorem product_p2 {a b : ℕ} (ha : a=1 ∨ a.Prime) (hb : b.Prime) : P2 (a*b) := by
  rcases ha with rfl|ha
  · simpa only [one_mul] using prime_has_P2 hb
  · exact two_primes_have_P2 ha hb

theorem endpoints_verified {q : ℕ} (hq : q∈endpoints) :
    5≤q ∧ q≤8087 ∧ RightEndpoint q ∧ q%6=5 := by
  obtain ⟨c,hc,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  obtain ⟨hc₅,hcHi,hc₆,hP,ht,hx,hy,hv,hu,hwb,hw⟩ :=
    factorRows_valid c (List.mem_toFinset.mpr hc)
  subst q
  exact ⟨hc₅,hcHi,⟨⟨hP,hv.symm ▸ product_p2 hx hy⟩,ht,hw.symm ▸ product_p2 hu hwb⟩,hc₆⟩

theorem endpoints_bound {q : ℕ} (hq : q∈endpoints) : q≤8087 :=
  (endpoints_verified hq).2.1

theorem endpoints_card : endpoints.card = 99 := by
  rw [endpoints,List.toFinset_card_of_nodup pointList_nodup]
  rfl

def killed (S : Finset ℕ) (n p : ℕ) : Finset ℕ :=
  S.filter fun q => ¬Avoids n p q

theorem avoids_congr {p n m q : ℕ} (h : n ≡ m [MOD p]) :
    Avoids n p q ↔ Avoids m p q := by
  have h₀ : n%p=m%p := h
  have h₂ : (n+2)%p=(m+2)%p := h.add_right 2
  simp only [Avoids,h₀,h₂]

theorem killed_le_two {S : Finset ℕ} {p n : ℕ}
    (hInj : Set.InjOn (fun q : ℕ => q%p) (S : Set ℕ)) :
    (killed S n p).card≤2 := by
  refine (card_le_card_of_injOn (fun q : ℕ => q%p) (t:={n%p,(n+2)%p}) ?_ ?_).trans card_le_two
  · intro q hq
    have h := (mem_filter.mp (mem_coe.mp hq)).2
    simpa only [mem_coe,mem_insert,mem_singleton,Avoids,not_and_or,not_not] using h
  · intro q hq r hr he
    exact hInj (mem_filter.mp (mem_coe.mp hq)).1 (mem_filter.mp (mem_coe.mp hr)).1 he

theorem large_prime {p : ℕ} (hp : p.Prime) (h5 : 5≤p) (hnot5 : p≠5) (hnot7 : p≠7) : 11≤p := by
  have h6 : p≠6 := fun h => (by decide : ¬(6:ℕ).Prime) (h ▸ hp)
  have h8 : p≠8 := fun h => (by decide : ¬(8:ℕ).Prime) (h ▸ hp)
  have h9 : p≠9 := fun h => (by decide : ¬(9:ℕ).Prime) (h ▸ hp)
  have h10 : p≠10 := fun h => (by decide : ¬(10:ℕ).Prime) (h ▸ hp)
  omega

/-- Four distinct large prime constraints are covered by one genuine right endpoint. -/
theorem not_dvd_left_product {n q ell : ℕ} (hq : q ≤ n) (hp : ell.Prime)
    (hAvoid : Avoids n ell q) : ¬ ell ∣ (n - q) * (n - q + 2) := by
  intro h
  rcases hp.dvd_mul.mp h with h | h
  · apply hAvoid.1
    simpa only [Nat.sub_add_cancel hq, zero_add, Nat.ModEq] using ((Nat.modEq_zero_iff_dvd.mpr h).add_right q).symm
  · apply hAvoid.2
    have hSum : n - q + 2 + q = n + 2 := by omega
    simpa only [hSum, zero_add, Nat.ModEq] using ((Nat.modEq_zero_iff_dvd.mpr h).add_right q).symm


#print axioms endpoints_verified
#print axioms endpoints_card
end Chen39FivePrimeCover
