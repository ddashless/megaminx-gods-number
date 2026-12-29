import Megaminx.Engine
/-! # Search: 8 to 6 faces, 19 turns, part 1 of 2 -/
namespace Megaminx
theorem eight0 : search (mkStage 8 7) (plain (mkStage 7 6)) 19 14 6 2 0 = true := by native_decide
end Megaminx
