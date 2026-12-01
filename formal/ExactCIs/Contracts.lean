import Mathlib

/-! Shared names used by the ExactCIs formal contract inventory. -/

namespace ExactCIs

/-- The honest proof status of one mathematical contract. -/
inductive ContractStatus where
  | proved
  | specified
  | implementationTested
  | deferred
  | outOfScope
  deriving DecidableEq, Repr

/-- A stable name for emitting contract status in external inventory records. -/
def ContractStatus.code : ContractStatus → String
  | .proved => "PROVED"
  | .specified => "SPECIFIED"
  | .implementationTested => "IMPLEMENTATION_TESTED"
  | .deferred => "DEFERRED"
  | .outOfScope => "OUT_OF_SCOPE"

/-- The proof-to-runtime fields which every formal contract must carry. -/
structure Contract where
  identifier : String
  statementVersion : String
  status : ContractStatus
  pythonSourceLocus : List String
  leanModuleTheorem : String
  hypotheses : List String
  runtimeChecks : List String
  claimCeiling : String
  invalidatingChanges : List String
  deriving Repr

end ExactCIs
