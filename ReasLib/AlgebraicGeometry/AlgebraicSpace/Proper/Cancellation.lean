/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed.Cancellation

/-!
# Cancellation laws for properness

If a composite morphism of algebraic spaces is proper and the second factor is
separated, then the first factor is proper.
A separated finite type second factor is proper if the composite is universally
closed and the first factor is surjective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Proper

end Proper

end AlgebraicGeometry.AlgebraicSpace
