/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finite.Defs
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import Mathlib.CategoryTheory.Elements
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Residue
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.RingTheory.Derivation.Action
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.CategoryTheory.Cofibered.Fiber

/-!
# Orbit quotient of restricted coyoneda of dual numbers

The set-valued functor `underline{k[ε]}/G` is the pointwise orbit quotient of
`restrictedCoyoneda (toComplete (dualNumber Λ k))` by a subgroup
`G ≤ Aut (dualNumber Λ k)`. The associated predeformation category is the
Hom-universe lift of its category of elements, matching `identityProjection`.
-/

@[expose] public section

open CategoryTheory IsLocalRing TrivSqZeroExt
open scoped BasedFunctor

universe u v w

noncomputable section

namespace ArtinianLocalAlgCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The dual numbers `k[ε]` as an object of `CompleteLocalAlgCat Λ k`. -/
abbrev dualNumberComplete : CompleteLocalAlgCat Λ k :=
  toComplete (dualNumber Λ k)

/-- `dualNumberComplete` is `toComplete` of the bundled dual-number object. -/
theorem dualNumberComplete_eq :
    dualNumberComplete Λ k = toComplete (dualNumber Λ k) := rfl

variable {Λ k}

end ArtinianLocalAlgCat

end
