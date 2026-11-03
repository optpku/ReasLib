/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Purity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.BaseChange

/-!
# Étale descent of purity on algebraic spaces

Purity descends along an étale morphism covering the relative assassin. Over
an affine local base, purity also yields criteria for covering the relative
assassin by the image of an étale morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

namespace IsPureAlong

end IsPureAlong

namespace IsUniversallyPureAlong

end IsUniversallyPureAlong

namespace relativeAssassin

end relativeAssassin

end AlgebraicGeometry.AlgebraicSpace.Modules
