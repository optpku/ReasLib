/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable.Property

/-!
# Algebraic spaces from étale sheaves with smooth atlases

An étale sheaf with a representable smooth surjective map from an algebraic
space is an algebraic space. A smooth surjective map from a scheme also
suffices when the diagonal is representable by algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
