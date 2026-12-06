import Chen39PhysicalZeroUpper
import Chen39PhysicalZeroReplayedCapacity

/-! Local kernel audit combining the compatible portable certificate with the
physical Fourier application. The ordinary mathematical sources are
Chen39PhysicalZeroUpper and Chen39PhysicalZeroCapacity. -/

namespace Chen39PhysicalZeroLocalReplayAudit

theorem physical_zero_signed_budget : Chen39PhysicalZeroUpper.SignedBudget :=
  Chen39PhysicalZeroUpper.eventually_signed_minor_budget
    Chen39PhysicalZeroReplayedCapacity.certificate

#print axioms physical_zero_signed_budget

end Chen39PhysicalZeroLocalReplayAudit
