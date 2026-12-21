import MldsaGkr.Contraction.Sets.Selector

namespace MldsaGkr.Contraction.Sets

variable {F : Type} [Field F]

def reference (l : Lane) (m : MapId) (v : Args F) : List F :=
  let gs := gates l m
  let a := materialize gs.length (live gs.length v.left)
  let weights := scatter (width l m) (gateOrder gs.zipIdx (read a) v.beta)
  if m.depth == 1 then (List.range (width l m)).map (read weights)
  else
    let next := if m.selector then scatter 227 (signals (read weights) (selectionRef v.slot))
                else weights
    [dot (rightWidth l m) (read next) (live (rightWidth l m) v.right)]

def generated (l : Lane) (m : MapId) (v : Args F) : List F :=
  let gs := gates l m
  let a := splitLive gs.length v.left
  let blocks := ports gs.zipIdx v.beta
  let rows := collect (signals a blocks)
  if m.depth == 1 then (List.range (width l m)).map rows
  else if m.selector then
    [contracted (fun j => if j < width l m then rows j else 0)
      (splitLive 227 v.right) (selectionGen v.slot)]
  else [contracted a (splitLive (width l m) v.right) blocks]

/-- The two boundary maps return vectors. Every other consumer takes a dot product. -/
theorem generator_correct (l : Lane) (m : MapId) (v : Args F) :
    generated l m v = reference l m v := by
  unfold generated reference
  simp only [live_prefix, materialize_live]
  split
  · exact boundary_vector ..
  · rename_i h
    have eq (w : Nat) (gs : List (Gate × Nat)) (a : Table F) (β : F) :
        read (scatter w (gateOrder gs a β)) = read (scatter w (signals a (ports gs β))) := by
      funext j
      rw [scatter_read, scatter_read, gate_order]
    simp only [rightWidth, h, Bool.false_eq_true, ite_false]
    split
    · have rows (w : Nat) (vs : List (Nat × F)) :
          (fun j => if j < w then collect vs j else 0) = read (scatter w vs) :=
        funext fun j => (scatter_read w vs j).symm
      rw [rows, eq, mask_identity, transpose_dot]
      intro j hj
      delta live
      simp [Nat.not_lt.mpr hj]
    · rw [eq, transpose_dot]
      intro j hj
      delta live
      simp [Nat.not_lt.mpr hj]

end MldsaGkr.Contraction.Sets
