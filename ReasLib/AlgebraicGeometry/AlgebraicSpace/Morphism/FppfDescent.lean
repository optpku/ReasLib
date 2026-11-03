/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth

/-!
# Descent of morphism properties along fppf morphisms and sheaf surjections

If a composite morphism of algebraic spaces is flat, locally of finite type, or
locally of finite presentation, and the first factor is a surjection of sheaves
on `(Sch/S)_fppf`, then the second factor has the same property.

Local finite type, local finite presentation, smoothness, and étaleness descend
under precomposition by a surjective, flat, locally of finite presentation
morphism of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Flat

end Flat

namespace LocallyOfFiniteType

end LocallyOfFiniteType

namespace LocallyOfFinitePresentation

end LocallyOfFinitePresentation

namespace LocallyOfFinitePresentation

end LocallyOfFinitePresentation

namespace LocallyOfFiniteType

end LocallyOfFiniteType

namespace Smooth

end Smooth

namespace Etale

end Etale

end AlgebraicGeometry.AlgebraicSpace
