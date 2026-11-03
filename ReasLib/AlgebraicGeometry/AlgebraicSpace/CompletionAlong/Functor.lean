/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType.IsoOverOpen
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.RigEtaleOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.Complement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.RigEtale

/-!
# Completion of morphisms isomorphic over an open complement

Completion along a closed subset sends locally of finite type morphisms that
are isomorphisms over its complement to rig-étale morphisms of locally
Noetherian formal algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace completionAlong

end completionAlong

end AlgebraicGeometry.AlgebraicSpace
