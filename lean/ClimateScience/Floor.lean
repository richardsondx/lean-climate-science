import Init

/-!
# Climate science, floor

This file states the first definitions for this field.
A claim in this field can be stated in Lean only after these definitions exist.
This file uses Lean core only. Every proof in this file is complete.
-/

namespace ClimateScience.Floor

inductive FeedbackSign where
  | amplifying | damping
  deriving DecidableEq, Repr

/-- The sign factor of a feedback: amplifying adds, damping subtracts. -/
def FeedbackSign.factor : FeedbackSign -> Int
  | .amplifying => 1
  | .damping => -1

/-- A carbon stock, stored as a whole number of units. -/
structure CarbonStock where
  units : Nat
  deriving DecidableEq, Repr

/-- Adding a flow amount to a stock. -/
def CarbonStock.addFlow (s : CarbonStock) (flow : Nat) : CarbonStock :=
  { units := s.units + flow }

theorem addFlow_zero (s : CarbonStock) : s.addFlow 0 = s := by
  cases s
  rfl

end ClimateScience.Floor
