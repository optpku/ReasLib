/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan.WeakIdealSystem

/-!
# Remark 87.13.3 (Weak ideals of definition)

Weak ideals, their quotient thickenings, and fundamental systems on McQuillan formal schemes.
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

namespace AlgebraicGeometry.McQuillan.FormalScheme

/- The ideal of a quotient morphism is its actual structure-sheaf kernel. -/

/- Weakness is the affinewise weak-ideal condition. -/

/- Weakness may be checked on an affine open cover. -/

/- Weak ideals classify bounded scheme-source thickenings through their canonical quotients. -/

/- Fundamental systems are affinewise neighbourhood bases of weak ideals. -/

/- A nonempty downward-directed family is fundamental if and only if it is
fundamental on an affine open cover. -/

/- Existence may be checked on an affine open cover without assuming that the
supplied family is directed: finite-intersection refinement is permitted. -/

/- Remark 87.13.3 (Weak ideals of definition)
The functor of points is a directed colimit of bounded schemes along thickenings
if and only if a fundamental system of weak ideals of definition exists. -/

end AlgebraicGeometry.McQuillan.FormalScheme
