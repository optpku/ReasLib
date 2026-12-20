/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Tree products of groups

A tree-product diagram assigns groups to the vertices and edges of a tree,
with an injective homomorphism from each edge group to each incident vertex
group. A tree-product cocone embeds the vertex groups into a common group so
that their images generate it and the maps agree on each edge group.
The universal property says that every compatible family of vertex-group
homomorphisms factors uniquely through this group.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

universe u v w x

public section

/-- A tree-product diagram consists of vertex groups and edge groups arranged over a tree, with
monomorphism data from each geometric edge group into its incident vertex groups. -/
structure TreeProductDiagram where
  Vertex : Type u
  graph : SimpleGraph Vertex
  isTree : graph.IsTree
  vertexGroup : Vertex → Type v
  edgeGroup : graph.edgeSet → Type w
  vertexGroup_inst (a : Vertex) : Group (vertexGroup a)
  edgeGroup_inst (e : graph.edgeSet) : Group (edgeGroup e)
  edgeToVertex (e : graph.edgeSet) {a : Vertex} (_ : a ∈ (e : Sym2 Vertex)) :
      edgeGroup e →* vertexGroup a
  edgeToVertex_injective (e : graph.edgeSet) {a : Vertex} (ha : a ∈ (e : Sym2 Vertex)) :
      Function.Injective (edgeToVertex e ha)

attribute [instance] TreeProductDiagram.vertexGroup_inst TreeProductDiagram.edgeGroup_inst

namespace TreeProductDiagram

variable (Δ : TreeProductDiagram.{u, v, w}) {N : Type x} [Group N]

/-- Reconstructs a tree-product diagram from its fields, preserving its vertex and edge groups,
tree structure, incident homomorphisms, and injectivity witnesses. -/
def copy : TreeProductDiagram.{u, v, w} where
  Vertex := Δ.Vertex
  graph := Δ.graph
  isTree := Δ.isTree
  vertexGroup := Δ.vertexGroup
  edgeGroup := Δ.edgeGroup
  vertexGroup_inst := Δ.vertexGroup_inst
  edgeGroup_inst := Δ.edgeGroup_inst
  edgeToVertex := Δ.edgeToVertex
  edgeToVertex_injective := Δ.edgeToVertex_injective

/-- The canonical homomorphism from an edge group to the vertex group at an incident vertex. -/
def incidentHom (e : Δ.graph.edgeSet) {a : Δ.Vertex} (ha : a ∈ (e : Sym2 Δ.Vertex)) :
    Δ.edgeGroup e →* Δ.vertexGroup a :=
  Δ.edgeToVertex e ha

/-- The set of elements of `N` lying in the image of some vertex-group map. -/
def vertexImageSet (φ : (a : Δ.Vertex) → Δ.vertexGroup a →* N) : Set N :=
  Set.range fun p : Σ a : Δ.Vertex, Δ.vertexGroup a ↦ φ p.1 p.2

/-- A family of vertex-group homomorphisms is compatible when the two maps induced by every edge
group agree after passing to the target group. -/
def CompatibleFamily (φ : (a : Δ.Vertex) → Δ.vertexGroup a →* N) : Prop :=
  ∀ (e : Δ.graph.edgeSet) {a b : Δ.Vertex} (ha : a ∈ (e : Sym2 Δ.Vertex))
    (hb : b ∈ (e : Sym2 Δ.Vertex)) (z : Δ.edgeGroup e),
      φ a (Δ.edgeToVertex e ha z) = φ b (Δ.edgeToVertex e hb z)

end TreeProductDiagram

/-- A cocone over `Δ` with specified vertex-group embeddings into `N`, together with compatibility
and generation data used in the tree-product universal property. -/
structure TreeProductCocone (Δ : TreeProductDiagram.{u, v, w}) (N : Type x) [Group N] where
  vertexHom : (a : Δ.Vertex) → Δ.vertexGroup a →* N
  vertexHom_injective (a : Δ.Vertex) : Function.Injective (vertexHom a)
  compatible : Δ.CompatibleFamily vertexHom
  generates : Subgroup.closure (Δ.vertexImageSet vertexHom) = ⊤

variable {Δ : TreeProductDiagram.{u, v, w}} {N : Type x} [Group N]

/-- A cocone `T` exhibits `N` as the tree product of `Δ` if every compatible family of vertex
group maps out of `Δ` factors uniquely through `T.vertexHom`. -/
def IsTreeProduct (T : TreeProductCocone Δ N) : Prop :=
  ∀ {Q : Type (max u v w x)} [Group Q] (φ : (a : Δ.Vertex) → Δ.vertexGroup a →* Q),
    Δ.CompatibleFamily φ →
      ∃! ψ : N →* Q, ∀ (a : Δ.Vertex) (x : Δ.vertexGroup a), ψ (T.vertexHom a x) = φ a x

namespace TreeProductDiagram

variable (Δ : TreeProductDiagram.{u, v, w}) (N : Type x) [Group N]

/-- `N` is the tree product of `Δ` when there exists a compatible generating cocone of vertex
embeddings over `Δ` with the tree-product universal property. -/
def IsTreeProductOf : Prop :=
  ∃ T : TreeProductCocone Δ N, IsTreeProduct T

end TreeProductDiagram

end
