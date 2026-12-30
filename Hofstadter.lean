import Hofstadter.Power
import Hofstadter.Witnesses
import Hofstadter.Periodic
import Hofstadter.Gaps
import Hofstadter.Escape

open Filter Asymptotics
namespace Erdos423

/-- Statement comparison only. The results imported above leave this proposition unresolved. -/
def DensityTarget : Prop :=
    ∀ a : ℕ → ℕ, IsHofstadterSeq a →
    (fun n : ℕ => (a n : ℝ) - n) =o[atTop] (fun n : ℕ => (n : ℝ))

end Erdos423
