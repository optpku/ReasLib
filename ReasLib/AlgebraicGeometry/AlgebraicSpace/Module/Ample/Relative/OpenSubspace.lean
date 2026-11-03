/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Ample.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace

/-!
# Characterizing open subspace for relative ampleness

A proper morphism of algebraic spaces and an invertible module on the source
admit an open subspace of the target through which a test morphism factors
if and only if the pulled-back module is relatively ample on the base change.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicSpace CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativelyAmple

end AlgebraicGeometry.AlgebraicSpace.RelativelyAmple
