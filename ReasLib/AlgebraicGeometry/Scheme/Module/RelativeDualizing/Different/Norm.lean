/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.TraceSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Norm.Discriminant

/-!
# Imports for the different and the discriminant

This module re-exports the imports for the different and the trace
section of the relative dualizing sheaf. It also exports the
determinantal norm and discriminant theory used to study the
discriminant ideal on affine opens.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory SheafOfModules
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace RelativeDualizingSheaf

end RelativeDualizingSheaf
end Hom
end Scheme
end AlgebraicGeometry
