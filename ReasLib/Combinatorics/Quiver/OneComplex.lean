/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.Quiver.Symmetric
public import Mathlib.Data.Quot

/-!
# One-dimensional complexes and their quivers

A one-dimensional complex consists of vertices, oriented edges with two
endpoint maps, and a fixed-point-free involution reversing each edge. It
determines a quiver whose arrows are the oriented edges with the prescribed
endpoints and whose reversal is induced by the involution.

Geometric edges are the classes of oriented edges modulo reversal. Two
oriented edges represent the same geometric edge exactly when they are equal
or are reverses of one another.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory* (1977),
  Section 3.2.
-/

@[expose] public section

universe u v

/-- A graph, or 1-complex, consists of a vertex type, an oriented edge type, endpoint maps,
and a fixed-point-free involution on edges that reverses orientation. -/
structure OneComplex.Incidence where
  /-- The vertices of the 1-complex. -/
  Vertex : Type u
  /-- The oriented edges of the 1-complex. -/
  Edge : Type v
  /-- The initial vertex of an oriented edge. -/
  initial : Edge → Vertex
  /-- The terminal vertex of an oriented edge. -/
  terminal : Edge → Vertex
  /-- The edge with the opposite orientation. -/
  edgeInv : Edge → Edge
  /-- Reversing orientation twice gives back the original edge. -/
  edgeInv_involutive : Function.Involutive edgeInv
  /-- No edge is equal to its oppositely oriented edge. -/
  edgeInv_ne (e : Edge) : edgeInv e ≠ e
  /-- The inverse edge starts at the terminal vertex of the original edge. -/
  initial_edgeInv (e : Edge) : initial (edgeInv e) = terminal e

/-- The equivalence on oriented edges of a 1-complex whose forward and inverse maps both
reverse orientation. -/
def OneComplex.Incidence.edgeReversalEquiv (C : OneComplex.Incidence.{u, v}) : C.Edge ≃ C.Edge where
  toFun := C.edgeInv
  invFun := C.edgeInv
  left_inv := C.edgeInv_involutive
  right_inv := C.edgeInv_involutive

/-- A 1-complex with explicit vertices, oriented edges, endpoints, and edge reversal. -/
abbrev OneComplex := OneComplex.Incidence

namespace OneComplex

/-- The vertices of the 1-complex. -/
abbrev Vertex (C : OneComplex.{u, v}) : Type u := Incidence.Vertex C

/-- The oriented edges of the 1-complex. -/
abbrev Edge (C : OneComplex.{u, v}) : Type v := Incidence.Edge C

/-- The initial vertex of an oriented edge. -/
abbrev initial (C : OneComplex.{u, v}) : C.Edge → C.Vertex := Incidence.initial C

/-- The terminal vertex of an oriented edge. -/
abbrev terminal (C : OneComplex.{u, v}) : C.Edge → C.Vertex := Incidence.terminal C

/-- The edge with the opposite orientation. -/
abbrev edgeInv (C : OneComplex.{u, v}) : C.Edge → C.Edge := Incidence.edgeInv C

/-- Reversing orientation twice gives back the original edge. -/
abbrev edgeInv_involutive (C : OneComplex.{u, v}) : Function.Involutive C.edgeInv :=
  Incidence.edgeInv_involutive C

/-- No edge is equal to its oppositely oriented edge. -/
abbrev edgeInv_ne (C : OneComplex.{u, v}) (e : C.Edge) : C.edgeInv e ≠ e :=
  Incidence.edgeInv_ne C e

/-- The inverse edge starts at the terminal vertex of the original edge. -/
abbrev initial_edgeInv (C : OneComplex.{u, v}) (e : C.Edge) :
    C.initial (C.edgeInv e) = C.terminal e :=
  Incidence.initial_edgeInv C e

/-- A 1-complex is used through its vertex type. -/
instance coeSort : CoeSort OneComplex.{u, v} (Type u) where
  coe := OneComplex.Vertex

variable (C : OneComplex.{u, v})

/-- The edge type of a 1-complex carries the notation `e⁻¹` for the oppositely oriented edge. -/
instance edgeInvInst : Inv C.Edge := ⟨C.edgeInv⟩

/-- The reverse edge in a 1-complex terminates at the initial vertex of the original edge. -/
theorem terminal_edgeInv (e : C.Edge) : C.terminal e⁻¹ = C.initial e := by
  change C.terminal (C.edgeInv e) = C.initial e
  simpa [C.edgeInv_involutive e] using (C.initial_edgeInv (C.edgeInv e)).symm

/-- A 1-complex determines a quiver on its vertex type by taking arrows to be edges with prescribed
initial and terminal vertices. -/
instance quiver : Quiver C.Vertex where
  Hom v w := { e : C.Edge // C.initial e = v ∧ C.terminal e = w }

/-- The quiver attached to a 1-complex has involutive edge reversal induced by the inverse-edge
operation on oriented edges. -/
instance hasInvolutiveReverse : Quiver.HasInvolutiveReverse C.Vertex where
  reverse' := fun {_ _} e ↦
    ⟨e.1⁻¹, ⟨(C.initial_edgeInv e.1).trans e.2.2, (C.terminal_edgeInv e.1).trans e.2.1⟩⟩
  inv' := fun _ ↦ Subtype.ext (C.edgeInv_involutive _)

/-- The equivalence relation identifying an oriented edge with its reverse. -/
def geometricEdgeSetoid (C : OneComplex.{u, v}) : Setoid C.Edge where
  r e f := e = f ∨ e = f⁻¹
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro e
      exact Or.inl rfl
    · intro e f h
      rcases h with rfl | h
      · exact Or.inl rfl
      · right
        calc
          f = (f⁻¹)⁻¹ := by exact (C.edgeInv_involutive f).symm
          _ = e⁻¹ := by exact (congrArg Inv.inv h).symm
    · intro e f g h₁ h₂
      rcases h₁ with rfl | h₁
      · simpa using h₂
      · rcases h₂ with h₂ | h₂
        · right
          simpa [h₂] using h₁
        · left
          calc
            e = f⁻¹ := h₁
            _ = (g⁻¹)⁻¹ := by rw [h₂]
            _ = g := by exact C.edgeInv_involutive g

/-- The geometric edges of a `1`-complex, i.e. oriented edges modulo reversal. -/
abbrev GeometricEdge (C : OneComplex.{u, v}) :=
  Quotient (geometricEdgeSetoid C)

/-- Two oriented edges represent the same geometric edge exactly when they are equal or one
is the reverse of the other. -/
theorem geometricEdge_mk_eq_iff (e f : C.Edge) :
    (Quotient.mk (C.geometricEdgeSetoid) e : C.GeometricEdge) = ⟦f⟧ ↔
      e = f ∨ e = C.edgeInv f :=
  Quotient.eq_iff_equiv

end OneComplex
