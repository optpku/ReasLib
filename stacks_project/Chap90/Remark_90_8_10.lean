/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Versal.Lifting

/-!
# Versality via infinitesimal fill-in in the completion

Versality of a formal object is the infinitesimal fill-in property in the
completion along Artinian surjections, equivalently along small extensions, and
is independent of a choice of representing based functor.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat
open scoped BasedFunctor

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FormalObject

variable {F : Type (u + 1)} [Category.{u + 1} F]

/- Remark 90.8.10

A formal object is versal exactly when completion triangles over Artinian
surjections admit commuting lifts. It suffices to test small extensions, and
versality is independent of the choice of representing based functor. -/

end FormalObject
