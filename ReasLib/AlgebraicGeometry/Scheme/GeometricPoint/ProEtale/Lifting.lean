/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.WeaklyEtale.Point
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Proetale.Family
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Fiber

/-!
# Geometric fibres and pro-étale covering families

This module re-exports geometric fibres and lifts of geometric points
along scheme morphisms, together with weakly étale morphisms and residue
fields. It also exports the predicate that an indexed family generates a
covering presieve in the pro-étale precoverage.
-/

open AlgebraicGeometry CategoryTheory Scheme

universe u v

@[expose] public section

namespace AlgebraicGeometry.Scheme.GeometricPoint

end AlgebraicGeometry.Scheme.GeometricPoint
