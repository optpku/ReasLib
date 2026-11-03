/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Elements
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Hull
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Existence
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth.IsoClass
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber

/-!
# Hom-universe lift of fibrewise isomorphism classes

The category `overline F` associated to a cofibered groupoid
`p : F ⥤ ArtinianLocalAlgCat Λ k` is the Hom-universe lift of the category of
elements of `fiberIsoClassCopresheaf p`. The canonical based morphism
`toIsoClassULift p` is the Hom-universe lift of `toIsoClass`, and
`FormalObject.isoClass` is the image of a formal object along that morphism.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type (u + 1)} [Category.{u + 1} F]

noncomputable section

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace CategoryTheory.BasedFunctor

end CategoryTheory.BasedFunctor

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace FormalObject

end FormalObject

namespace FormalObject

end FormalObject

end
