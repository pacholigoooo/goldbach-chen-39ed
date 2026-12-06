import Mathlib

namespace Chen39ChenGapLocal

def avoidsFour (ell h b : ℕ) : Bool :=
  [b, b + 2, b + h, b + h + 2].all (fun a => a % ell != 0)

def admissibleTarget (ell h n : ℕ) : Bool :=
  (List.range ell).any fun b =>
    avoidsFour ell h b && (List.range ell).any fun c =>
      avoidsFour ell h c && (b + c + h) % ell == n % ell

theorem fixedSixModFive :
    (List.range 5).filter (admissibleTarget 5 6) = [3] := by decide

theorem fixedSixModSeven :
    (List.range 7).filter (admissibleTarget 7 6) = [0, 3, 4, 5, 6] := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem survivingWheelRows :
    ((List.range 1050).filter (fun n =>
      n % 6 == 4 && n % 5 == 3 && [0, 3, 4, 5, 6].contains (n % 7))).length = 25 := by
  decide

theorem modFiveForcesFixedSix {u : ℕ} (hu : Nat.Prime u)
    (hmod : (u + 1) % 5 = 1) : u + 1 = 6 := by
  have hdiv : 5 ∣ u := by omega
  rcases (Nat.dvd_prime hu).mp hdiv with h | h
  · omega
  · omega

end Chen39ChenGapLocal
