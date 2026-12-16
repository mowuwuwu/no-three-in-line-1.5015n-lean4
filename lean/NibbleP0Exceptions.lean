import NibbleQlongJumpBounds
import NibbleP0MassBridge

/-! The four exceptions required for the fixed target rectangle at time t+1.
    Event 2 is not used in the total-sampling-mass variation argument. -/

open RawNibbleProcess NibbleQlongBitExposure NibbleQlongExceptions NibbleQlongJumpBounds

namespace NibbleP0Assembly

def p0Exceptions (n t : ℕ) (s : State) : Prop :=
  qlongExG2 n t (t+1) (t+1) s ∨ qlongExLine n t (t+1) (t+1) s ∨
    qlongExAct n t (t+1) (t+1) s ∨ qlongEx3 n t (t+1) (t+1) s

end NibbleP0Assembly
