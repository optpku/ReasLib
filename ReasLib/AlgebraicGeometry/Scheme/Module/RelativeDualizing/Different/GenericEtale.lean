/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.AssociatedPoints.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay

/-!
# Imports for the different in the generically étale setting

This module brings together the Gorenstein different, the relation between generic points
of irreducible components and associated points of the structure sheaf, and the local
definition of Cohen–Macaulay schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory SheafOfModules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace RelativeDualizingSheaf

end RelativeDualizingSheaf
end Hom
end Scheme
end AlgebraicGeometry
