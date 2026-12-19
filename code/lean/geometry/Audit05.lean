import Audit04
import LocatedBlock

#print axioms Trace423.positive_height
#print axioms Trace423.vertex_break
#print axioms Trace423.ground_start
#print axioms Trace423.measure
#print axioms Trace423.ground_base
#print axioms Trace423.measure_base
#print axioms Trace423.base_ends
#print axioms Trace423.grid_base
#print axioms Trace423.base_cuts
#print axioms Trace423.FrameMap.marked
#print axioms Trace423.FrameMap.shape
#print axioms Trace423.FrameMap.region
#print axioms Trace423.FrameMap.packing
#print axioms Trace423.leg_foot
#print axioms Trace423.flip_foot
#print axioms Trace423.foot_cut
#print axioms Trace423.boundary_cuts
#print axioms Trace423.with_cuts
#print axioms Trace423.hit_line
#print axioms Trace423.perturb
#print axioms Trace423.cancel_mul
#print axioms Trace423.unique_hit
#print axioms Trace423.line_helly
#print axioms Trace423.plane_helly
#print axioms Trace423.strict_entry
#print axioms Trace423.two_way
#print axioms Trace423.face_pos
#print axioms Trace423.read_positive
#print axioms Trace423.read_vertex
#print axioms Trace423.cross_entry
#print axioms Trace423.first_same
#print axioms Trace423.read_unique
#print axioms Trace423.same_first
#print axioms Trace423.named_same
#print axioms Trace423.separated
#print axioms Trace423.h4_response
#print axioms Trace423.back_back
#print axioms Trace423.slope_back
#print axioms Trace423.enter_sector
#print axioms Trace423.limit_sector
#print axioms Trace423.no_diagonal
#print axioms Trace423.single_sector
#print axioms Trace423.sector_partition
#print axioms Trace423.all_corners
#print axioms Trace423.outer_balance
#print axioms Trace423.inner_balance
#print axioms Trace423.tip_faces
#print axioms Trace423.on_ray
#print axioms Trace423.tip_ray
#print axioms Trace423.ray_flat
#print axioms Trace423.ray_tip
#print axioms Trace423.ray_sign
#print axioms Trace423.regular_det
#print axioms Trace423.lengths_layout
#print axioms Trace423.area_one
#print axioms Trace423.projection
#print axioms Trace423.read_exists
#print axioms Trace423.point_unique
#print axioms Trace423.read_back
#print axioms Trace423.unit_read
#print axioms Trace423.read_move
#print axioms Trace423.read_third
#print axioms Trace423.negative_integral
#print axioms Trace423.not_outer
#print axioms Trace423.make_reply
#print axioms Trace423.swap_sizes
#print axioms Trace423.flip_unit
#print axioms Trace423.flip_along
#print axioms Trace423.via_ray
#print axioms Trace423.reply_tip
#print axioms Trace423.shell_partition
#print axioms Trace423.outer_clock
#print axioms Trace423.parallel_test
#print axioms Trace423.cancel_edge
#print axioms Trace423.cancel_flat
#print axioms Trace423.cancelled_tip
#print axioms Trace423.slope_third
#print axioms Trace423.read_edge
#print axioms Trace423.read_source
#print axioms Trace423.respond_outer
#print axioms Trace423.respond_tile
#print axioms Trace423.responds
#print axioms Trace423.geometric_laws
#print axioms Trace423.trapezoid_exclusion
#print axioms Trace423.all_rejections
#print axioms Trace423.forced_h4
#print axioms Trace423.located_h4
#print axioms Trace423.at_one_of_29
#print axioms Trace423.eight_if_grid_exclusions

namespace Trace423
open U4

/-- Regression controls on the small trace. -/
example : check clauses.reverse trace.dropLast = false := by decide +kernel
example : check clauses.reverse (([],[1000000]) :: trace) = false := by decide +kernel
example : sweep 4 lookup clauses (hints.map fun _ => none) = false := by decide +kernel
example : sweep 4 (fun _ => outer) clauses hints = false := by decide +kernel

end Trace423
