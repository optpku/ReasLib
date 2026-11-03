/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.MeromorphicSection.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.EmbeddedPoints
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary

/-!
# Restrictions of meromorphic sections to irreducible components

This file packages an explicit restriction of a meromorphic section to the
reduced closure of an irreducible component, together with its regularity.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.MeromorphicSection

variable {X : Scheme.{u}}

namespace RegularComponentRestriction

end RegularComponentRestriction
end AlgebraicGeometry.Scheme.Modules.MeromorphicSection

namespace AlgebraicGeometry.Scheme.Modules.DenominatorProduct

open MeromorphicSection

end AlgebraicGeometry.Scheme.Modules.DenominatorProduct
