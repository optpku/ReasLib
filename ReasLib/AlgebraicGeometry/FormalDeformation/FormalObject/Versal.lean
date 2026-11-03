/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.RestrictedHom
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth

/-!
# Versality and minimal presentations of formal objects

Identity truncations evaluate prorepresentations to formal objects. A minimal
presentation is represented by a minimal versal formal object.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u

noncomputable section

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FormalObject

end FormalObject

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat

namespace FormalObject

variable {F : Type (u + 1)} [Category.{u + 1} F]

end FormalObject

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat

namespace FormalObject

end FormalObject

end
