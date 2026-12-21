import MldsaGkr.Proof.Protocol.PriceTactics
import MldsaGkr.Proof.Protocol.Indexed.Meter

namespace MldsaGkr.Proof.Protocol.Indexed

-- Use the existing transports and case eliminator for the selected wide column.
alias Meter.optionCases := MldsaGkr.Proof.Protocol.Meter.optionCases
alias Meter.castAcross := MldsaGkr.Proof.Protocol.Meter.castAcross
alias Meter.castForward := MldsaGkr.Proof.Protocol.Meter.castForward

end MldsaGkr.Proof.Protocol.Indexed
