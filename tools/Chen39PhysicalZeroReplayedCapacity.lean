import Mathlib
import Lean.Replay
import Chen39PhysicalZeroCapacityDef

/-! Kernel replay of the established capacity theorem into an environment with
no analytic Goldbach imports. The source module is opened in a separate
environment and only the dependency closure of the certificate is checked here. -/

namespace Chen39PhysicalZeroReplayedCapacity

open Lean Elab Command

private partial def missingConstants (source target : Kernel.Environment)
    (pending : List Name) (result : Std.HashMap Name ConstantInfo) :
    IO (Std.HashMap Name ConstantInfo) := do
  match pending with
  | [] => return result
  | name :: rest =>
    if (target.find? name).isSome || result.contains name then
      return ← missingConstants source target rest result
    let some info := source.find? name
      | throw (IO.userError s!"Missing source declaration {name}")
    if info.isUnsafe || info.isPartial then
      throw (IO.userError s!"Cannot replay unsafe or partial declaration {name}")
    if let .axiomInfo _ := info then
      throw (IO.userError s!"New axiom in the capacity dependency closure: {name}")
    let related := match info with
      | .inductInfo value => value.all
      | _ => []
    missingConstants source target
      (info.getUsedConstantsAsSet.toList ++ related ++ rest) (result.insert name info)

run_cmd do
  let source ← liftIO (importModules #[{ module := `Chen39PhysicalZeroCapacity }] {})
  let target ← getEnv
  let needed ← liftIO (missingConstants source.toKernelEnv target.toKernelEnv
    [`Chen39PhysicalZeroCapacity.gap_six_certificate] {})
  let replayed ← liftIO (target.toKernelEnv.replay needed)
  setEnv (Environment.ofKernelEnv replayed)
  logInfo m!"Rechecked {needed.size} declarations for the gap-six capacity certificate."

theorem certificate : Chen39PhysicalZeroCapacity.Bound :=
  Chen39PhysicalZeroCapacity.gap_six_certificate

#print axioms certificate

end Chen39PhysicalZeroReplayedCapacity
