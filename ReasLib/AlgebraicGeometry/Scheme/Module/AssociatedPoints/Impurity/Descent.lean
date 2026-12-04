/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity

/-!
# Descent of impurity

This module provides the import context for studying descent of impurity. It
re-exports the impurity module, which brings relative associated points of
scheme modules and étale neighborhoods into scope.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace Impurity

variable {X S : Scheme.{u}} {F : X.Modules} {f : X ⟶ S} {s : S}

namespace DescendsAlong

end DescendsAlong

end Impurity
end Modules
end Scheme
end AlgebraicGeometry
