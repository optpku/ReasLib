/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Kunneth
public import ReasLib.AlgebraicGeometry.Scheme.Module.DescentLocus.Cohomology
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Sections

/-!
# Imports for the theorem of the cube

This module collects the public imports for the study of invertible modules
on triple products. It brings together geometric integrality, the Künneth
formula for scheme cohomology, cohomological descent for invertible modules,
and the category theory of sections and pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry
namespace Scheme

namespace TripleProduct

end TripleProduct

namespace Modules
namespace Invertible

end Invertible
end Modules
end Scheme
end AlgebraicGeometry
