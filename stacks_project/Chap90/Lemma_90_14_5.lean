/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.MinimalVersal
import StacksCheckRecall

/-!
# Minimal versal formal objects

A predeformation category with a versal formal object admits a minimal versal
formal object, unique up to isomorphism; every versal object is the pushforward
of a minimal versal object along a power series ring extension.
-/

@[expose] public section

open CategoryTheory
open CompleteLocalAlgCat

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type (u + 1)} [Category.{u + 1} F]

/- Lemma 90.14.5 (1): a predeformation category with a versal formal object has
a minimal versal formal object. -/

/- Lemma 90.14.5 (2): minimal versal formal objects are unique up to isomorphism. -/

/- Lemma 90.14.5 (3): every versal formal object is the pushforward of a minimal
versal formal object along a finite-variable power series extension. -/

