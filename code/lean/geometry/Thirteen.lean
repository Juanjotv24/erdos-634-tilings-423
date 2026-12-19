import FromTiling
import Geo4
import Geo8
import Geo12
import Geo19
import Geo23
import Geo27
import Geo34
import Geo38
import Geo42
import Geo49
import Geo53
import Geo57
import Geo61

namespace Trace423

theorem all_excluded {u : Nat} (h : u ∈ Block.trapezoids) : Excluded u := by
  simp only [Block.trapezoids, List.mem_cons, List.not_mem_nil] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact U4.excluded
  · exact U8.excluded
  · exact U12.excluded
  · exact U19.excluded
  · exact U23.excluded
  · exact U27.excluded
  · exact U34.excluded
  · exact U38.excluded
  · exact U42.excluded
  · exact U49.excluded
  · exact U53.excluded
  · exact U57.excluded
  · exact U61.excluded
  · contradiction

end Trace423
