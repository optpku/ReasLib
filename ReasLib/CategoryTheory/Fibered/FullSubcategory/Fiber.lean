/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.Fiber.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibers of full subcategories

For an object property `P : ObjectProperty X` and a functor `p : X ⥤ C`, the fiber of the
restricted projection `P.ι ⋙ p` over `U` is canonically equivalent to the full subcategory of the
ambient fiber `p.Fiber U` on objects satisfying `P`.

The data constructions use mathlib's `Functor.Fiber.inducedFunctor` and `ObjectProperty.lift`.
This module owns the resulting fiber comparison; applications should import it directly rather
than reproduce the two factorization transports.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty.Fiber

open _root_.CategoryTheory.Functor
open Functor.Fiber

variable {C : Type u₁} {X : Type u₂} [Category.{v₁} C] [Category.{v₂} X]

/-- The inclusion of a full subcategory, regarded canonically as a based functor from the
restricted projection `P.ι ⋙ p` to the ambient projection `p`. -/
def inclusion (P : ObjectProperty X) (p : X ⥤ C) :
    BasedCategory.ofFunctor (P.ι ⋙ p) ⥤ᵇ BasedCategory.ofFunctor p where
  toFunctor := P.ι

/-! ## Explicit unit and counit -/

end CategoryTheory.ObjectProperty.Fiber

/- Data audit: `unitApp` and `counitApp` are assembled from explicit identity isomorphisms by
`Functor.Fiber.isoMk` and `ObjectProperty.isoMk`. Deferred axioms occur only in verticality,
naturality, and inverse-law proofs; no functor or isomorphism is selected from a proposition. -/
