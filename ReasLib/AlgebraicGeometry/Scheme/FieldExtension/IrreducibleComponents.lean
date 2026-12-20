/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Irreducible
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleComponents

/-!
# Irreducible components after field extension

This module gives the component map induced by the projection from a field
extension base change of an arbitrary scheme morphism to `Spec k`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.Irreducible

/-- If the extension-base spectrum is geometrically irreducible, the source projection of its
field-extension base change induces an equivalence on irreducible components. -/
noncomputable def componentsEquiv_of_geometricallyIrreducible
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (h : GeometricallyIrreducible (FieldExtension.specMap k K)) :
    irreducibleComponents (FieldExtension.baseChange k K f) ≃ irreducibleComponents X :=
  _root_.AlgebraicGeometry.GeometricallyIrreducible.pullbackFstComponentsEquiv_of f
    (FieldExtension.specMap k K) h

end FieldExtension.Irreducible

end AlgebraicGeometry
