import MldsaGkr.Proof.Keccak.SetsLinear.Blocks

namespace MldsaGkr.Proof.Keccak.SetsLinear
open MLDSA.Spec MLDSA.Lemmas.ZEncoding
open MldsaGkr.Bridge
open Bridge.Sets (View raw bitAt position Stack slots streams)
open Bridge.SignatureHash (bit padded fold_bits padded_bit padded_size read_append bits_append firstBytes
  firstBytes_size firstBytes_bits slot)
open Reduction.Sets (shakeBlock zeroState)
open Rows.Parametric (Wide)
open Profiles (Variant)
open Proof.Sets (variant params_variant)

set_option maxRecDepth 16384

open Bridge.Sets (pickSet trCount chCount ballStart leafStart nodeStart terminal state out)
open Verifier.Sets (params base term iw)

variable (p : Params) (hp : Wide p) (n : StatementTree.Shape) (g : Stack (2^n.depth)) (i : Fin (2^n.depth))


open Reduction.Sets (Block Links dest)
open Verifier.Sets (heads starts)
open LeanVM.Protocol.KeccakGkr (ZeroOn)
open Bridge.Sets (routes)
set_option maxHeartbeats 1200000

def Heads : Prop := ∀ i : Fin (2^n.depth), ∀ t ∈ heads (variant p hp), ∀ l : Fin 25,
  readWord n g i (iw (variant p hp) t l) = nativeBlock p hp n g i t l

def TableZero := ZeroOn (Keccak.Sets.delta p hp n g) [] (Verifier.Sets.height (variant p hp) n + 6)

theorem output_at (zero : TableZero p hp n g) (t : Nat) (ht : t < slots p) (l : Fin 25) :
    (out p (position g i) t)[l.val] = nativeOutput p hp n g i t l :=
  (((Keccak.Sets.keccak_table_iff p hp n g).mpr zero).2 i ⟨t,ht⟩ l).trans
    (native_wired p hp n g i t l).symm

theorem matrix_links (h : Heads p hp n g) (zero : TableZero p hp n g)
    (r : Fin p.k) (j : Fin p.l) :
    let s := Bridge.Sets.stream p r j
    Links p (position g i) (fun b => 8*s+b) 6 (Reduction.Sets.squeezeBlock 168
      (Bridge.Sets.seed p (position g i) r j)) (terminal p (position g i) s) := by
  let s := Bridge.Sets.stream p r j
  have hs : s < streams p := Bridge.Sets.stream_lt p r j
  have mem : 8*s ∈ heads (variant p hp) := by
    delta heads
    rw [params_variant]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨s,List.mem_range.mpr hs,rfl⟩)
  refine ⟨fun l => ?_,fun b hb l => ?_,fun l => ?_⟩
  · exact (input_at p hp n g i (8*s) l).symm.trans ((h i _ mem l).trans
      (matrix_block p hp n g i r j 0 (by decide) l))
  · have h5 : b < 5 := by omega
    obtain ⟨bound,_,a,m⟩ := (routes hp).1 s hs b (by omega)
    rw [output_at p hp n g i zero _ bound]
    change nativeOutput p hp n g i (8*s+b) l = (state p (position g i) (8*s+(b+1)) 0)[l.val] ^^^ _
    simp only [nativeOutput,Native.output,Id.run,id_return,params_variant,a,m,show b<6 by omega,h5,
      ite_true,show ¬s ≥ streams p from Nat.not_le.mpr hs,ite_false]
    rw [←Nat.add_assoc,input_at]
    simp [Reduction.Sets.squeezeBlock]
  · obtain ⟨bound,_,a,m⟩ := (routes hp).1 s hs 5 (by decide)
    change (out p (position g i) (8*s+5))[l.val] = (terminal p (position g i) s)[l.val]
    rw [output_at p hp n g i zero _ bound]
    simp only [nativeOutput,Native.output,Id.run,id_return,params_variant,a,m,show 5<6 by decide,
      lt_self_iff_false,ite_true,show ¬s ≥ streams p from Nat.not_le.mpr hs,ite_false,end_at]

def ends := (starts (variant p hp)).tail ++ [nodeStart p+1]

def Route (a c e : Nat) :=
  slot a ∈ heads (variant p hp) ∧ 0 < c ∧ a+c ≤ nodeStart p+1 ∧
    (a+c = ballStart p ↔ e=2) ∧ (ends p hp).idxOf? (a+c) = some e ∧
    ∀ b : Fin c, b.val+1 < c →
      a+b.val+1 ≠ ballStart p ∧ (ends p hp).idxOf? (a+b.val+1) = none

set_option synthInstance.maxSize 4096 in
theorem serial_order :
    Route p hp 0 (trCount p) 0 ∧ Route p hp (trCount p) 1 1 ∧
    Route p hp (trCount p+1) (chCount p) 2 ∧ Route p hp (ballStart p) 2 3 ∧
    Route p hp (leafStart p) (Bridge.Sets.leafCount p) 4 ∧ Route p hp (nodeStart p) 1 5 := by
  unfold Route
  rcases hp with rfl|rfl <;> decide +kernel

theorem serial_output (zero : TableZero p hp n g) (j : Nat) (hj : j ≤ nodeStart p) (l : Fin 25) :
    (out p (position g i) (slot j))[l.val] =
    if j+1 = ballStart p ∧ l.val < p.challengeBytes/8 then
      readWord n g i (base (variant p hp) 15/64+l.val)
    else if let some e := (ends p hp).idxOf? (j+1) then
      readWord n g i (term (variant p hp) (streams p+e) l)
    else readWord n g i (iw (variant p hp) (slot (j+1)) l) ^^^ nativeBlock p hp n g i (slot (j+1)) l := by
  rw [output_at p hp n g i zero _ ((routes hp).2.1 j hj).1]
  simp only [nativeOutput,Native.output,Id.run,id_return,params_variant,slot_hi,ite_false,slot_eq,
    Nat.not_lt.mpr hj,ends]
  cases ((starts (variant p hp)).tail ++ [nodeStart p+1]).idxOf? (j+1) <;> rfl

theorem serial_links (h : Heads p hp n g) (zero : TableZero p hp n g)
    (a c e : Nat) (route : Route p hp a c e) (f : Block)
    (block : ∀ b < c, ∀ l, nativeBlock p hp n g i (slot (a+b)) l = f b l) :
    Links p (position g i) (fun b => slot (a+b)) c f
      (if e=2 then dest p (position g i) else terminal p (position g i) (streams p+e)) := by
  obtain ⟨mem,pos,fit,hit,last,next⟩ := route
  refine ⟨fun l => ?_,fun b hb l => ?_,fun l => ?_⟩
  · exact (input_at p hp n g i (slot a) l).symm.trans ((h i _ mem l).trans (block 0 pos l))
  · obtain ⟨ne,idx⟩ := next ⟨b,by omega⟩ hb
    rw [serial_output p hp n g i zero (a+b) (by omega),ite_eq_right (by exact fun eq => ne eq.1),idx]
    simp only [Nat.add_assoc,input_at,block _ hb]
  · rw [serial_output p hp n g i zero (a+(c-1)) (by omega),show a+(c-1)+1=a+c by omega,last]
    have sz : p.challengeBytes = 8*(p.challengeBytes/8) := ((Bridge.Sets.lengths p (position g i)).2.2.2.2.1.symm.trans (ct_full p hp (position g i)).size)
    by_cases sc : e=2
    · subst e
      simp only [hit.mpr rfl,true_and,ite_true,dest,Vector.getElem_ofFn]
      split <;> rename_i lt
      · rw [ite_eq_left (by omega : 8*l.val < p.challengeBytes),read_at]
        exact ((ct_full p hp (position g i)).pack _ lt).symm
      · rw [ite_eq_right (by omega : ¬8*l.val < p.challengeBytes)]
        exact end_at p hp n g i _ l
    · simp only [mt hit.mp sc,false_and,ite_false,sc]
      exact end_at p hp n g i _ l

end MldsaGkr.Proof.Keccak.SetsLinear
