/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative.FlatPointClosure
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension

/-!
# Generic flatness and point closures

This module collects the flat point-closure context for relative associated
points and the imports for integral point closures. It also re-exports
relative dimension for locally finite type morphisms, including pointwise
bounds on fibre dimension and equidimensionality of nonempty fibres of a
prescribed dimension.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.relativeAssassin

end AlgebraicGeometry.Scheme.Modules.relativeAssassin
