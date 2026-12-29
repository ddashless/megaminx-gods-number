import Megaminx.Engine
/-! # Search: 8 to 6 faces, 19 turns, part 2 of 2 -/
namespace Megaminx
theorem eight1 : search (mkStage 8 7) (plain (mkStage 7 6)) 19 14 6 2 1 = true := by native_decide
end Megaminx
