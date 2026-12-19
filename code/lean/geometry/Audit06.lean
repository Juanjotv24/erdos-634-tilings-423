import Audit05
import EightOffsets

#print axioms Trace423.gridListed_sound
#print axioms Trace423.gridRule_sound
#print axioms Trace423.gridJustified_sound
#print axioms Trace423.gridSweep_sound
#print axioms Trace423.gridExclude
#print axioms Trace423.four_breaks
#print axioms Trace423.four_base_cuts
#print axioms Trace423.four_base_break
#print axioms Trace423.four_legal_point
#print axioms Trace423.four_edge_tests
#print axioms Trace423.four_read_edges
#print axioms Trace423.four_boundary_cuts
#print axioms Trace423.grid_seeds
#print axioms Trace423.grid_opposite
#print axioms Trace423.grid_model
#print axioms Trace423.exclude_grid
#print axioms Trace423.initial_fourteen
#print axioms Trace423.left_four
#print axioms Trace423.right_three
#print axioms Trace423.all_grid_excluded
#print axioms Trace423.reject_grid
#print axioms Trace423.eight_offsets
#print axioms Trace423.eight_selected
#print axioms Trace423.G4.unsat
#print axioms Trace423.G4.excluded
#print axioms Trace423.G8.unsat
#print axioms Trace423.G8.excluded
#print axioms Trace423.G19.unsat
#print axioms Trace423.G19.excluded
#print axioms Trace423.G23.unsat
#print axioms Trace423.G23.excluded
#print axioms Trace423.G24.unsat
#print axioms Trace423.G24.excluded
#print axioms Trace423.G28.unsat
#print axioms Trace423.G28.excluded
#print axioms Trace423.G34.unsat
#print axioms Trace423.G34.excluded
#print axioms Trace423.G38.unsat
#print axioms Trace423.G38.excluded
#print axioms Trace423.G39.unsat
#print axioms Trace423.G39.excluded
#print axioms Trace423.G43.unsat
#print axioms Trace423.G43.excluded
#print axioms Trace423.G49.unsat
#print axioms Trace423.G49.excluded
#print axioms Trace423.G53.unsat
#print axioms Trace423.G53.excluded
#print axioms Trace423.G54.unsat
#print axioms Trace423.G54.excluded
#print axioms Trace423.G58.unsat
#print axioms Trace423.G58.excluded
#print axioms Trace423.G12.unsat
#print axioms Trace423.G12.excluded
#print axioms Trace423.G27.unsat
#print axioms Trace423.G27.excluded
#print axioms Trace423.G42.unsat
#print axioms Trace423.G42.excluded
#print axioms Trace423.G57.unsat
#print axioms Trace423.G57.excluded
#print axioms Trace423.G20.unsat
#print axioms Trace423.G20.excluded
#print axioms Trace423.G35.unsat
#print axioms Trace423.G35.excluded
#print axioms Trace423.G50.unsat
#print axioms Trace423.G50.excluded

namespace Trace423

/-- Two negative controls per offset. An invalid first proof reference and
    a table that forgets every actual placement must both be rejected. -/
example : check G4.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 4 (fun _ => outer) G4.clauses G4.hints = false := by decide +kernel
example : check G8.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 8 (fun _ => outer) G8.clauses G8.hints = false := by decide +kernel
example : check G19.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 19 (fun _ => outer) G19.clauses G19.hints = false := by decide +kernel
example : check G23.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 23 (fun _ => outer) G23.clauses G23.hints = false := by decide +kernel
example : check G24.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 24 (fun _ => outer) G24.clauses G24.hints = false := by decide +kernel
example : check G28.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 28 (fun _ => outer) G28.clauses G28.hints = false := by decide +kernel
example : check G34.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 34 (fun _ => outer) G34.clauses G34.hints = false := by decide +kernel
example : check G38.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 38 (fun _ => outer) G38.clauses G38.hints = false := by decide +kernel
example : check G39.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 39 (fun _ => outer) G39.clauses G39.hints = false := by decide +kernel
example : check G43.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 43 (fun _ => outer) G43.clauses G43.hints = false := by decide +kernel
example : check G49.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 49 (fun _ => outer) G49.clauses G49.hints = false := by decide +kernel
example : check G53.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 53 (fun _ => outer) G53.clauses G53.hints = false := by decide +kernel
example : check G54.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 54 (fun _ => outer) G54.clauses G54.hints = false := by decide +kernel
example : check G58.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 58 (fun _ => outer) G58.clauses G58.hints = false := by decide +kernel
example : check G12.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 12 (fun _ => outer) G12.clauses G12.hints = false := by decide +kernel
example : check G27.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 27 (fun _ => outer) G27.clauses G27.hints = false := by decide +kernel
example : check G42.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 42 (fun _ => outer) G42.clauses G42.hints = false := by decide +kernel
example : check G57.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 57 (fun _ => outer) G57.clauses G57.hints = false := by decide +kernel
example : check G20.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 20 (fun _ => outer) G20.clauses G20.hints = false := by decide +kernel
example : check G35.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 35 (fun _ => outer) G35.clauses G35.hints = false := by decide +kernel
example : check G50.clauses.reverse [([],[1000000])] = false := by decide +kernel
example : gridSweep 50 (fun _ => outer) G50.clauses G50.hints = false := by decide +kernel

end Trace423
