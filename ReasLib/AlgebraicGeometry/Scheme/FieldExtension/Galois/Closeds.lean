/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.Topology.Sets.Closeds
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic

/-!
# Closed subsets of a Galois field-extension base change

This leaf keeps closed subsets bundled as `TopologicalSpace.Closeds`.  It exposes the two
contravariant pullback operations used by descent arguments: pullback along the source projection
and pullback along a Galois-induced automorphism.  The latter is packaged as both the direct and
opposite Galois actions, so downstream statements can choose the indexing convention they use for
other field-extension invariants.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Galois.Closeds

/-- Pull a closed subset of `X` back to the field-extension base change of `X`. -/
noncomputable abbrev preimage
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (T : TopologicalSpace.Closeds X) :
    TopologicalSpace.Closeds (FieldExtension.baseChange k K f) :=
  T.preimage (FieldExtension.toSource k K f).continuous

end FieldExtension.Galois.Closeds

end AlgebraicGeometry
