/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Topology
public import ReasLib.AlgebraicGeometry.GroupScheme.Topology
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Closure
public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Basic
public import ReasLib.RingTheory.LocalProperty
public import Mathlib.RingTheory.MvPolynomial
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.RationalPoint
public import ReasLib.FieldTheory.IsAlgClosed.Cardinality
public import ReasLib.Topology.Jacobson.Surjective

/-!
# Quasi-compactness of irreducible group schemes

An irreducible group scheme over a field has compact underlying topological space.
-/

@[expose] public section

open CategoryTheory
open MonoidalCategory MonObj CartesianMonoidalCategory

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

/-- Every group scheme over a field has a nonempty affine open subset. -/
theorem exists_nonempty_affineOpen
    (G : AlgebraicGeometry.SchemeOverField k) [GrpObj G] :
    ∃ U : G.left.affineOpens, (U : Set G.left).Nonempty := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    G.left.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (η[G].left (IsLocalRing.closedPoint k))) isOpen_univ
  exact ⟨⟨U, hU⟩, ⟨_, hηU⟩⟩

end AlgebraicGeometry.GroupScheme
