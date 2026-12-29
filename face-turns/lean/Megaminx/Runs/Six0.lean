import Megaminx.Engine
/-! # Search: 6 to 4 faces, 18 turns, part 1 of 1 -/
namespace Megaminx
theorem six0 : search (mkStage 6 5) (plain (mkStage 5 4)) 18 13 5 1 0 = true := by native_decide
end Megaminx
