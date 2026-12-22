import InnerProver.Pack.Seed

namespace MldsaGkr.Prover.Pack.Dummy
open Inputs Values Bridge.RejectionPrefix Bridge.BallPrefix MLDSA.Spec MldsaGkr.Lattice

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def roots : Array Nat := #[
  0x74b6d710170e73f1ce1cfe14464ade433aac35e1dd7b406479e1fe2ca5e665adb351e0ed5e694223fc652faa325e888568c5590223d43458240d1ff0776d0b07c0f16f0a112f6316741e780852600347603352d62e16696af66c7fb19a3cf42f4c76c811c14e1ef2061969261a4b5d6739572733333cbd37427e230b70093f4cf558018c2decd42867ba7ab60d51957363e1e374d0bd6dbfd407c0176a9dfa2603bd1e6d3e69568856038e080e6d6de02408f20160d7725ba4ff201fc6671ac75ea06c7361b86330bb1f1d684ae53c3da604628c3778e00d5e061e6be1cc095b766b337526587a7e832c022a0b2dbfcb7faf8013232e28542430c31c454df212eb67230923392db24f58597bc75948c39b246e3965859121762a64d3d5409ba95a68b07c0db309b43449b0e3465d8d28de064bd579662960468298437f31185d9661ab985a6d800f66d50c8d0d7f735d4728af4dc04e5cd5b4437ff8435e8709b7ff0154a8120a232a4e787ef8f564b5fe28983869a8ef574b3c6257c50006d91a9e7b5dbecb628b34459b7e5bf3da0f6e177adf5905528c78de6675e826234a864af67055795d28f18655853614b2a0337caa2ca4f86d285c3b8820097a6c2e534c258ecb6bc4d35bd5326c09d1400c7e35225e5d787a5b63d01b48275884cc31b8594e481703978f1a7e794f16c11e54e64aa582404ce84cff122592ec0296d8773e9e52aca91187ba075d591751023f72886ef1f552589c2ae59b45a6d41d90a21ef2562648b47bb175503ee14eb2ea3fd54c3ac6ef57a930137eb92ee3f11c5b70330e2b1c496e2c83da3b0e6d087f3830b62253aa5f439a1c65ad0562564a3952f649553f7366811ad873341c1d20e6123177f4428cd41f9d154a5f3510b72c0e2bed0603a411b2c33887f72010a250685f49267329d13f30911e36f72a22d8d52af697492bb77611bd1649ee2571df1a28774e9f1d6b7d810a52ee7940344a18a766528a28a3d241e0b44c72946d3dc808819270894a397283207fe428edb0360dd576b1ae4f066b4fe03353df734f062b396569397567495e02000001]


def tw (h : Fin 8) (j : Fin 128) := word roots[0]! (2^h.val+j.val/half h)

theorem tw_eq (h : Fin 8) (j : Fin 128) : zeta h j = tw h j := by
  revert j
  fin_cases h <;> as_aux_lemma => decide +kernel

def Check (w : Array Nat) := ∀ (h : Fin 8) (j : Fin 128),
  let a := (address h j false).val
  let b := (address h j true).val
  let v := butterfly (tw h j) (word w[h.val]! a) (word w[h.val]! b)
  word w[h.val+1]! a = v.plus ∧ word w[h.val+1]! b = v.minus

theorem freq {p : Rq} {w : Array Nat} (hw : Check w)
    (init : ∀ i : Fin 256, (p.get i).val = word w[0]! i.val) (f : Fin 256) :
    (ev p).get f = (word w[8]! f.val : Zq) := by
  suffices ∀ s : Fin 9, ∀ i : Fin 256, (stages p s).get i = word w[s.val]! i.val by
    rw [← frequency_eq]
    exact congrArg Nat.cast (this 8 f)
  intro s
  induction s using Fin.induction with
  | zero => exact fun i => (stage_zero p i).trans (init i)
  | succ h ih =>
    intro f
    conv => lhs; arg 2; rw [← addr_all h f]
    rw [stage_out,atRow,ih,ih,tw_eq]
    have e := hw h (ordinal h f)
    cases side : Schedule.upper h f
    · exact e.1.symm.trans (congrArg (fun i : Fin 256 => word w[h.val+1]! i.val) (by rw [← side,addr_all]))
    · exact e.2.symm.trans (congrArg (fun i : Fin 256 => word w[h.val+1]! i.val) (by rw [← side,addr_all]))

end MldsaGkr.Prover.Pack.Dummy
