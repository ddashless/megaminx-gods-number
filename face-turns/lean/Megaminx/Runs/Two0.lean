import Megaminx.Words
/-! # Search: the last two faces, 24 turns -/
namespace Megaminx
theorem two0 : Two.twoFaces (Two.mkHard ()) = true := by native_decide
end Megaminx
