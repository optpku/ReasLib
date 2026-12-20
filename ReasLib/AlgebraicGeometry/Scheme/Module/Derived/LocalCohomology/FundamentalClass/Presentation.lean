/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Basis.Morphisms
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.LocalCohomology.FundamentalClass.EquationPresentation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Geometric charts for the local cohomology fundamental class

A `Presentation` for a closed immersion is either an affine equation chart with a
fixed number of generators or an open disjoint from the closed support. Its carrier
is the ambient open in either case.

The `PresentationCategory` has inclusions of carriers as morphisms, and
`presentationFunctor` sends each chart to its carrier in the category of opens.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.LocalCohomology

variable {X Z : Scheme.{u}}

/-- A chart for the fundamental class is either an equation chart or an open disjoint from the
closed support. All comparison maps attached to an equation chart are determined internally. -/
inductive Presentation.{v} {X Z : Scheme.{v}} (i : Z ⟶ X) [IsClosedImmersion i]
    (c : ℕ) where
  /-- A chart meeting the support, presented by `c` equations. -/
  | equations (presentation : EquationPresentation i c)
  /-- A chart disjoint from the support. -/
  | away (carrier : X.Opens)
      (disjoint : Disjoint (carrier : Set X) (i.ker.support : Set X))

namespace EquationPresentation

/-- Regard an equation presentation as a chart in the geometric presentation basis. -/
def toPresentation {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ}
    (P : EquationPresentation i c) : Presentation i c :=
  .equations P

end EquationPresentation

namespace Presentation

/-- The ambient open of an equation or off-support chart. -/
def carrier {i : Z ⟶ X} [IsClosedImmersion i] {c : ℕ} :
    Presentation i c → X.Opens
  | .equations P => P.carrier
  | .away U _ => U

end Presentation

/-- The induced category of geometric equation charts and off-support charts. Its morphisms are
actual inclusions of ambient opens, not supplied compatibility witnesses. -/
abbrev PresentationCategory (i : Z ⟶ X) [IsClosedImmersion i] (c : ℕ) :=
  InducedCategory X.Opens (Presentation.carrier (i := i) (c := c))

/-- Forget a geometric chart to its ambient open. -/
def presentationFunctor (i : Z ⟶ X) [IsClosedImmersion i] (c : ℕ) :
    PresentationCategory i c ⥤ X.Opens :=
  inducedFunctor (Presentation.carrier (i := i) (c := c))

end AlgebraicGeometry.Scheme.Hom.LocalCohomology

end
