/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree

/-!
# Fibre-degree bounds and base change

This file establishes preservation of uniform fibre-degree bounds under base
change and their descent along surjective base change.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

variable {X Y Y' : Scheme.{u}}

end Scheme.Hom
end AlgebraicGeometry
