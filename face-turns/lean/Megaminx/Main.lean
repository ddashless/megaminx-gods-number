import Megaminx.Solve
import Megaminx.Runs.Twelve0
import Megaminx.Runs.Twelve1
import Megaminx.Runs.Twelve2
import Megaminx.Runs.Twelve3
import Megaminx.Runs.Eight0
import Megaminx.Runs.Eight1
import Megaminx.Runs.Six0
import Megaminx.Runs.Four0
import Megaminx.Runs.Two0
/-! # Every Megaminx position can be solved in 102 face turns -/
namespace Megaminx

theorem twelve : ∀ k, k < 4 → search (mkStage 12 9) (plain (mkStage 9 8)) 15 10 3 4 k = true
  | 0, _ => twelve0 | 1, _ => twelve1 | 2, _ => twelve2 | 3, _ => twelve3
theorem eight : ∀ k, k < 2 → search (mkStage 8 7) (plain (mkStage 7 6)) 19 14 6 2 k = true
  | 0, _ => eight0 | 1, _ => eight1
theorem six : ∀ k, k < 1 → search (mkStage 6 5) (plain (mkStage 5 4)) 18 13 5 1 k = true
  | 0, _ => six0
theorem four : ∀ k, k < 1 → search (mkStage 4 3) flipSpace 26 17 12 1 k = true
  | 0, _ => four0

/-- Every position of the Megaminx can be solved in at most 102 turns, where one turn turns one face by any amount. -/
theorem at_most_102 : SolvableWithin all all 102 :=
  bound (by decide) (by decide) (by decide) (by decide) twelve eight six four (Two.two_faces two0)
end Megaminx

#print axioms Megaminx.at_most_102
