import GridBridge
import GridGeo4
import GridGeo8
import GridGeo19
import GridGeo23
import GridGeo24
import GridGeo28
import GridGeo34
import GridGeo38
import GridGeo39
import GridGeo43
import GridGeo49
import GridGeo53
import GridGeo54
import GridGeo58

namespace Trace423

theorem initial_fourteen {u : Nat} (h : u ∈ Block.initial) : gridExcluded u := by
  simp only [Block.initial,List.mem_cons,List.not_mem_nil] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact G4.excluded
  · exact G8.excluded
  · exact G19.excluded
  · exact G23.excluded
  · exact G24.excluded
  · exact G28.excluded
  · exact G34.excluded
  · exact G38.excluded
  · exact G39.excluded
  · exact G43.excluded
  · exact G49.excluded
  · exact G53.excluded
  · exact G54.excluded
  · exact G58.excluded
  · contradiction

end Trace423
