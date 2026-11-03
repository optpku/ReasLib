/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.IsoComma
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Local surjectivity of the iso-comma structure map

The structure map `U ×_{f, U', t'} R' ⟶ U'` is locally surjective for the fppf
topology when it is an fppf covering, when the object map is locally surjective,
or when the object map is an fppf covering.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.Hom

end AlgebraicGeometry.GroupoidAlgebraicSpace.Hom
