/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.PUnit
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber
public import Mathlib.CategoryTheory.Elements
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.CategoryTheory.Cofibered.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroFunctor

/-!
# Identity categories and their formal truncation objects

The Hom-universe lift of the identity category has singleton tangent space and
satisfies Schlessinger's conditions. A complete local algebra defines a formal
object through its maximal-adic truncations and a representing based functor.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u

namespace ArtinianLocalAlgCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- Hom-universe lift of `C_Λ`, matching the universe constraint of `FormalObject`. -/
abbrev identityTotal : Type (u + 1) :=
  ULiftHom.{u + 1} (ArtinianLocalAlgCat Λ k)

/-- `identityTotal` is the Hom-universe lift of `ArtinianLocalAlgCat Λ k`. -/
theorem identityTotal_eq :
    identityTotal Λ k = ULiftHom.{u + 1} (ArtinianLocalAlgCat Λ k) :=
  rfl

end ArtinianLocalAlgCat

namespace CategoryTheory.Functor

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

end CategoryTheory.Functor
