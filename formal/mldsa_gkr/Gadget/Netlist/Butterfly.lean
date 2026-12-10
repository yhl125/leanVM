module

public import Gadget.Netlist.ButterflyWiring
public import Gadget.Netlist.PublicTables
import Mathlib.Tactic.Ring

@[expose] public section
namespace Gadget.Netlist.Butterfly

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def windows : List Window := [⟨24, 5, [(.bit 0), (.bit 1), (.prod 119 (.bit 0) (.bit 1)), (.bit 2), (.prod 121 (.bit 0) (.bit 2)), (.prod 122 (.bit 1) (.bit 2)), (.prod 123 (.prod 119 (.bit 0) (.bit 1)) (.bit 2)), (.bit 3), (.prod 124 (.bit 0) (.bit 3)), (.prod 125 (.bit 1) (.bit 3)), (.prod 126 (.prod 119 (.bit 0) (.bit 1)) (.bit 3)), (.prod 120 (.bit 2) (.bit 3)), (.prod 127 (.bit 0) (.prod 120 (.bit 2) (.bit 3))), (.prod 128 (.bit 1) (.prod 120 (.bit 2) (.bit 3))), (.prod 129 (.prod 119 (.bit 0) (.bit 1)) (.prod 120 (.bit 2) (.bit 3))), (.bit 4), (.prod 130 (.bit 0) (.bit 4)), (.prod 131 (.bit 1) (.bit 4)), (.prod 132 (.prod 119 (.bit 0) (.bit 1)) (.bit 4)), (.prod 133 (.bit 2) (.bit 4)), (.prod 134 (.prod 121 (.bit 0) (.bit 2)) (.bit 4)), (.prod 135 (.prod 122 (.bit 1) (.bit 2)) (.bit 4)), (.prod 136 (.prod 123 (.prod 119 (.bit 0) (.bit 1)) (.bit 2)) (.bit 4)), (.prod 137 (.bit 3) (.bit 4)), (.prod 138 (.prod 124 (.bit 0) (.bit 3)) (.bit 4)), (.prod 139 (.prod 125 (.bit 1) (.bit 3)) (.bit 4)), (.prod 140 (.prod 126 (.prod 119 (.bit 0) (.bit 1)) (.bit 3)) (.bit 4)), (.prod 141 (.prod 120 (.bit 2) (.bit 3)) (.bit 4)), (.prod 142 (.prod 127 (.bit 0) (.prod 120 (.bit 2) (.bit 3))) (.bit 4)), (.prod 143 (.prod 128 (.bit 1) (.prod 120 (.bit 2) (.bit 3))) (.bit 4)), (.prod 144 (.prod 129 (.prod 119 (.bit 0) (.bit 1)) (.prod 120 (.bit 2) (.bit 3))) (.bit 4))],
  [145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172]⟩, ⟨29, 5, [(.bit 0), (.bit 1), (.prod 173 (.bit 0) (.bit 1)), (.bit 2), (.prod 175 (.bit 0) (.bit 2)), (.prod 176 (.bit 1) (.bit 2)), (.prod 177 (.prod 173 (.bit 0) (.bit 1)) (.bit 2)), (.bit 3), (.prod 178 (.bit 0) (.bit 3)), (.prod 179 (.bit 1) (.bit 3)), (.prod 180 (.prod 173 (.bit 0) (.bit 1)) (.bit 3)), (.prod 174 (.bit 2) (.bit 3)), (.prod 181 (.bit 0) (.prod 174 (.bit 2) (.bit 3))), (.prod 182 (.bit 1) (.prod 174 (.bit 2) (.bit 3))), (.prod 183 (.prod 173 (.bit 0) (.bit 1)) (.prod 174 (.bit 2) (.bit 3))), (.bit 4), (.prod 184 (.bit 0) (.bit 4)), (.prod 185 (.bit 1) (.bit 4)), (.prod 186 (.prod 173 (.bit 0) (.bit 1)) (.bit 4)), (.prod 187 (.bit 2) (.bit 4)), (.prod 188 (.prod 175 (.bit 0) (.bit 2)) (.bit 4)), (.prod 189 (.prod 176 (.bit 1) (.bit 2)) (.bit 4)), (.prod 190 (.prod 177 (.prod 173 (.bit 0) (.bit 1)) (.bit 2)) (.bit 4)), (.prod 191 (.bit 3) (.bit 4)), (.prod 192 (.prod 178 (.bit 0) (.bit 3)) (.bit 4)), (.prod 193 (.prod 179 (.bit 1) (.bit 3)) (.bit 4)), (.prod 194 (.prod 180 (.prod 173 (.bit 0) (.bit 1)) (.bit 3)) (.bit 4)), (.prod 195 (.prod 174 (.bit 2) (.bit 3)) (.bit 4)), (.prod 196 (.prod 181 (.bit 0) (.prod 174 (.bit 2) (.bit 3))) (.bit 4)), (.prod 197 (.prod 182 (.bit 1) (.prod 174 (.bit 2) (.bit 3))) (.bit 4)), (.prod 198 (.prod 183 (.prod 173 (.bit 0) (.bit 1)) (.prod 174 (.bit 2) (.bit 3))) (.bit 4))],
  [199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226]⟩, ⟨34, 5, [(.bit 0), (.bit 1), (.prod 227 (.bit 0) (.bit 1)), (.bit 2), (.prod 229 (.bit 0) (.bit 2)), (.prod 230 (.bit 1) (.bit 2)), (.prod 231 (.prod 227 (.bit 0) (.bit 1)) (.bit 2)), (.bit 3), (.prod 232 (.bit 0) (.bit 3)), (.prod 233 (.bit 1) (.bit 3)), (.prod 234 (.prod 227 (.bit 0) (.bit 1)) (.bit 3)), (.prod 228 (.bit 2) (.bit 3)), (.prod 235 (.bit 0) (.prod 228 (.bit 2) (.bit 3))), (.prod 236 (.bit 1) (.prod 228 (.bit 2) (.bit 3))), (.prod 237 (.prod 227 (.bit 0) (.bit 1)) (.prod 228 (.bit 2) (.bit 3))), (.bit 4), (.prod 238 (.bit 0) (.bit 4)), (.prod 239 (.bit 1) (.bit 4)), (.prod 240 (.prod 227 (.bit 0) (.bit 1)) (.bit 4)), (.prod 241 (.bit 2) (.bit 4)), (.prod 242 (.prod 229 (.bit 0) (.bit 2)) (.bit 4)), (.prod 243 (.prod 230 (.bit 1) (.bit 2)) (.bit 4)), (.prod 244 (.prod 231 (.prod 227 (.bit 0) (.bit 1)) (.bit 2)) (.bit 4)), (.prod 245 (.bit 3) (.bit 4)), (.prod 246 (.prod 232 (.bit 0) (.bit 3)) (.bit 4)), (.prod 247 (.prod 233 (.bit 1) (.bit 3)) (.bit 4)), (.prod 248 (.prod 234 (.prod 227 (.bit 0) (.bit 1)) (.bit 3)) (.bit 4)), (.prod 249 (.prod 228 (.bit 2) (.bit 3)) (.bit 4)), (.prod 250 (.prod 235 (.bit 0) (.prod 228 (.bit 2) (.bit 3))) (.bit 4)), (.prod 251 (.prod 236 (.bit 1) (.prod 228 (.bit 2) (.bit 3))) (.bit 4)), (.prod 252 (.prod 237 (.prod 227 (.bit 0) (.bit 1)) (.prod 228 (.bit 2) (.bit 3))) (.bit 4))],
  [253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280]⟩, ⟨39, 5, [(.bit 0), (.bit 1), (.prod 281 (.bit 0) (.bit 1)), (.bit 2), (.prod 283 (.bit 0) (.bit 2)), (.prod 284 (.bit 1) (.bit 2)), (.prod 285 (.prod 281 (.bit 0) (.bit 1)) (.bit 2)), (.bit 3), (.prod 286 (.bit 0) (.bit 3)), (.prod 287 (.bit 1) (.bit 3)), (.prod 288 (.prod 281 (.bit 0) (.bit 1)) (.bit 3)), (.prod 282 (.bit 2) (.bit 3)), (.prod 289 (.bit 0) (.prod 282 (.bit 2) (.bit 3))), (.prod 290 (.bit 1) (.prod 282 (.bit 2) (.bit 3))), (.prod 291 (.prod 281 (.bit 0) (.bit 1)) (.prod 282 (.bit 2) (.bit 3))), (.bit 4), (.prod 292 (.bit 0) (.bit 4)), (.prod 293 (.bit 1) (.bit 4)), (.prod 294 (.prod 281 (.bit 0) (.bit 1)) (.bit 4)), (.prod 295 (.bit 2) (.bit 4)), (.prod 296 (.prod 283 (.bit 0) (.bit 2)) (.bit 4)), (.prod 297 (.prod 284 (.bit 1) (.bit 2)) (.bit 4)), (.prod 298 (.prod 285 (.prod 281 (.bit 0) (.bit 1)) (.bit 2)) (.bit 4)), (.prod 299 (.bit 3) (.bit 4)), (.prod 300 (.prod 286 (.bit 0) (.bit 3)) (.bit 4)), (.prod 301 (.prod 287 (.bit 1) (.bit 3)) (.bit 4)), (.prod 302 (.prod 288 (.prod 281 (.bit 0) (.bit 1)) (.bit 3)) (.bit 4)), (.prod 303 (.prod 282 (.bit 2) (.bit 3)) (.bit 4)), (.prod 304 (.prod 289 (.bit 0) (.prod 282 (.bit 2) (.bit 3))) (.bit 4)), (.prod 305 (.prod 290 (.bit 1) (.prod 282 (.bit 2) (.bit 3))) (.bit 4)), (.prod 306 (.prod 291 (.prod 281 (.bit 0) (.bit 1)) (.prod 282 (.bit 2) (.bit 3))) (.bit 4))],
  [307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334]⟩, ⟨44, 3, [(.bit 0), (.bit 1), (.prod 335 (.bit 0) (.bit 1)), (.bit 2), (.prod 336 (.bit 0) (.bit 2)), (.prod 337 (.bit 1) (.bit 2)), (.prod 338 (.prod 335 (.bit 0) (.bit 1)) (.bit 2))],
  [339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364]⟩]



def mSpec : Linear :=
  windowTerms windows ++ wordTerms 1 (inputForms 1 23) ++ wordTerms (-1) (inputForms 47 23) ++
  wordTerms (-(q : ℤ)) (inputForms 93 24) ++ [([0], -1)]

def tSpec : Linear :=
  wordTerms 2 (inputForms 1 23) ++ wordTerms (-1) (inputForms 47 23) ++
  wordTerms (-1) (inputForms 70 23) ++ [([117], -(q : ℤ)), ([118], q), ([0], -1)]

theorem windows_checked : windows.all (fun w => w.check graph) = true := by decide +kernel
theorem m_checked : mCert.check graph 48 mSpec = true := by decide +kernel
theorem t_checked : tCert.check graph 26 tSpec = true := by decide +kernel

def mResidual (z : Fin q) (u : Bits) : ℤ :=
  M.residual (decode u 1 23) (decode u 24 23) z (decode u 47 23) (decode u 93 24)

def tResidual (u : Bits) : ℤ :=
  T.residual (decode u 1 23) (decode u 47 23) (decode u 70 23) (u 117) (u 118)

def eval (inverse : Bool) (slot : Fin 1024) (u : Bits) : List Bool :=
  circuit.eval (publicTwiddle inverse slot).public u

private theorem on_input (p : Public) (u : Bits) {i : Nat} (h : i < 119) :
    graph.value p u i = u i := by
  rw [Graph.value, ite_eq_left (show i < graph.inputs from h)]

private theorem m_total (t : Twiddle) (u : Bits) (hu : u 0 = true) :
    total (graph.value t.public u) mSpec = mResidual t.z u - 1 := by
  have layout : windows.flatMap (fun w => inputForms w.start w.width) = inputForms 24 23 := by decide
  simp only [mSpec, total_append, windows_total t u windows windows_checked, layout, word_total,
    input_value (g := graph) t.public u (s := 24) (n := 23) (by decide : 24+23 ≤ 119),
    input_value (g := graph) t.public u (s := 1) (n := 23) (by decide : 1+23 ≤ 119),
    input_value (g := graph) t.public u (s := 47) (n := 23) (by decide : 47+23 ≤ 119),
    input_value (g := graph) t.public u (s := 93) (n := 24) (by decide : 93+24 ≤ 119)]
  simp [total, value, parity, on_input _ _ (by decide : 0 < 119), hu,
    mResidual, M.residual, Nat.cast_add, Nat.cast_mul]
  ring

private theorem t_total (p : Public) (u : Bits) (hu : u 0 = true) :
    total (graph.value p u) tSpec = tResidual u - 1 := by
  simp only [tSpec, total_append, word_total,
    input_value (g := graph) p u (s := 1) (n := 23) (by decide : 1+23 ≤ 119),
    input_value (g := graph) p u (s := 47) (n := 23) (by decide : 47+23 ≤ 119),
    input_value (g := graph) p u (s := 70) (n := 23) (by decide : 70+23 ≤ 119)]
  simp [total, value, parity, tResidual, T.residual, on_input _ _ (by decide : 0 < 119),
    on_input _ _ (by decide : 117 < 119), on_input _ _ (by decide : 118 < 119), hu]
  ring

theorem accepts_iff (inverse : Bool) (slot : Fin 1024) (u : Bits) (hu : u 0 = true) :
    (eval inverse slot u).all id = true ↔
      mResidual (publicTwiddle inverse slot).z u = 0 ∧ tResidual u = 0 := by
  let t := publicTwiddle inverse slot
  have one : graph.value t.public u 0 = true := (on_input _ _ (by decide)).trans hu
  have hm := ZeroCert.exact_zero (X := mResidual t.z u) m_checked t.public u one
    (by rw [m_total t u hu]; apply offset_mod) (M.no_wrap ..)
  have ht := ZeroCert.exact_zero (X := tResidual u) t_checked t.public u one
    (by rw [t_total t.public u hu]; apply offset_mod) (T.no_wrap ..)
  change (circuit.eval t.public u).all id = true ↔ _
  rw [Circuit.eval_eq wiring_checked, List.map_append, List.all_append, Bool.and_eq_true]
  simpa only [List.all_map, Function.id_comp, t] using and_congr hm ht

end Gadget.Netlist.Butterfly
