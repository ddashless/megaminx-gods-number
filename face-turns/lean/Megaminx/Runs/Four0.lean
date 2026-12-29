import Megaminx.Engine
/-! # Search: 4 to 2 faces and all flips, 26 turns, part 1 of 1 -/
namespace Megaminx
theorem four0 : search (mkStage 4 3) flipSpace 26 17 12 1 0 = true := by native_decide
end Megaminx
