/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.AssociatedMorphism

open CategoryTheory CompleteLocalAlgCat
open CofiberedCategoryOver.Groupoids

universe u

/- The associated morphism of a formal object has its actual restricted coyoneda
as source and the original category cofibered in groupoids as target. -/

/- A formal object's associated morphism determines a kernel-pair groupoid in functors. -/

