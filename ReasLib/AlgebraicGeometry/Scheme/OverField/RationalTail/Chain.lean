/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Combinatorics.Quiver.Path
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalTail

/-!
# Imports for rational tail contraction chains

This module re-exports quiver paths and the attachment and collapse maps
for rational tails. Quiver paths describe finite composable sequences of
arrows, and the collapse map sends a component into the closure of its
complement through the residue field at an attachment point when evaluation
there is bijective.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry
namespace SchemeOverField
namespace RationalTail

namespace Contraction

end Contraction

end RationalTail
end SchemeOverField
end AlgebraicGeometry

namespace AlgebraicGeometry
namespace SchemeOverField
namespace RationalTail

namespace ContractionChain

end ContractionChain

end RationalTail
end SchemeOverField
end AlgebraicGeometry
