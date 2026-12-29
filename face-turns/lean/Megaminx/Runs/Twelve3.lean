import Megaminx.Engine
/-! # Search: 12 to 8 faces, 15 turns, part 4 of 4 -/
namespace Megaminx
theorem twelve3 : search (mkStage 12 9) (plain (mkStage 9 8)) 15 10 3 4 3 = true := by native_decide
end Megaminx
