import GridBridge
import GridGeo12
import GridGeo27
import GridGeo42
import GridGeo57

namespace Trace423

theorem left_four {u : Nat} (h : u ∈ Block.leftEnd) : gridExcluded u := by
  simp only [Block.leftEnd,List.mem_cons,List.not_mem_nil] at h
  rcases h with rfl|rfl|rfl|rfl|h
  · exact G12.excluded
  · exact G27.excluded
  · exact G42.excluded
  · exact G57.excluded
  · contradiction

end Trace423
