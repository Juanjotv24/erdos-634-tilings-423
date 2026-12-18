import Erdos634.Arith
import Erdos634.ShortLengths

/-!
# Axiom audit

`lake build` prints the axioms used by each theorem. A verified result uses at
most `propext`, `Classical.choice` and `Quot.sound`; `sorryAx` would mark a gap.
-/

#print axioms Erdos634.Arith.no_partition_11
#print axioms Erdos634.Arith.base_141
#print axioms Erdos634.Arith.base_141_of_four_16
#print axioms Erdos634.Arith.partition_4j
#print axioms Erdos634.Arith.partition_15j
#print axioms Erdos634.Arith.partition_16j
#print axioms Erdos634.Arith.partition_60
#print axioms Erdos634.Arith.partition_75
#print axioms Erdos634.Arith.side_multiple_64
#print axioms Erdos634.ShortLengths.short_lengths
