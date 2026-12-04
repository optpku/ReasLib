/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Local
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import ReasLib.RingTheory.Etale.Neighborhood.GeometricallyUnibranch

/-!
# Étale morphisms and geometrically unibranch points

This module re-exports étale morphisms, pointwise unramifiedness, and the
stalkwise unibranch condition for schemes. Its imports also cover closed
subschemes associated to irreducible components and local algebra for étale
neighborhoods of geometrically unibranch points.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom.UnramifiedAt

end Scheme.Hom.UnramifiedAt

namespace Scheme.Hom.EtaleAt

end Scheme.Hom.EtaleAt

namespace Scheme.Hom

end Scheme.Hom

end AlgebraicGeometry
