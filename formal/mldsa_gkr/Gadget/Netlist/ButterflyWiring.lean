module

public import Gadget.Netlist.ButterflyData

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Gadget.Netlist.Butterfly

set_option Elab.async false

theorem wiring_checked : circuit.check graph (mCert.outputs ++ tCert.outputs) = true := by
  decide +kernel

end Gadget.Netlist.Butterfly
