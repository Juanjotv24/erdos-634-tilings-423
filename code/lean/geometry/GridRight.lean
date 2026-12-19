import GridBridge
import GridGeo20
import GridGeo35
import GridGeo50

namespace Trace423

theorem right_three {u : Nat} (h : u ∈ Block.rightEnd) : gridExcluded u := by
  simp only [Block.rightEnd,List.mem_cons,List.not_mem_nil] at h
  rcases h with rfl|rfl|rfl|h
  · exact G20.excluded
  · exact G35.excluded
  · exact G50.excluded
  · contradiction

end Trace423
