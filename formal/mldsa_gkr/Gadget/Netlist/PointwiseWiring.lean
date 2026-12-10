module

public import Gadget.Netlist.PointwiseData

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gadget.Netlist.Pointwise

set_option Elab.async false

theorem wiring_checked : circuit.check graph (pwCert.outputs) = true := by
  decide +kernel

end Gadget.Netlist.Pointwise
