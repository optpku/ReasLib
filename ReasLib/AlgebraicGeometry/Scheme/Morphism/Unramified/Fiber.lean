/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FiniteSeparableCoproduct

/-!
# Fibres of unramified morphisms

This file characterizes unramified schemes over a field and describes the
finite-separable fibres and residue-field extensions of unramified morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry

namespace Scheme.Hom

/-- Every fibre of a scheme morphism is a disjoint union of spectra of finite separable
extensions of the corresponding residue field. -/
def FibersAreDisjointUnionOfSpecFiniteSeparable {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ s : S,
    Nonempty
      (SchemeAsDisjointUnionOfSpecFiniteSeparable (S.residueField s)
        (Over.mk (f.fiberToSpecResidueField s)))

end Scheme.Hom

end AlgebraicGeometry
