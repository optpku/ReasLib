/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.AdicCompletion
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.Localization
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.Henselian.Pair.Category
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.DualNumber
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroFunctor
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.CategoryTheory.Cofibered.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.HenselCompletion
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Local comparison maps of algebra deformation categories

Localization, henselization, and completion induce canonical functors between
families of algebra deformations sharing one Artinian local base.
-/

@[expose] public section

open CategoryTheory Functor IsLocalRing RingPairCat
open scoped BasedFunctor

universe u

noncomputable section

namespace FlatAlgebraCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {P : Type u} [CommRing P] [Algebra k P]
variable {ι : Type u}

/-- The local ring `P_{m i}` at a maximal ideal. -/
abbrev localRing (m : ι → Ideal P) [∀ i, (m i).IsMaximal] (i : ι) : Type u :=
  Localization.AtPrime (m i)

variable [henselianPairInclusion.IsRightAdjoint]

/-- The henselization `P_{m i}^h` of the local ring at `m i`. -/
abbrev henselRing (m : ι → Ideal P) [∀ i, (m i).IsMaximal] (i : ι) : Type u :=
  henselizationRing (pairOfIdeal (maximalIdeal (localRing m i)))

/-- The completion `P_{m i}^∧` of the local ring at `m i`. -/
abbrev completeRing (m : ι → Ideal P) [∀ i, (m i).IsMaximal] (i : ι) : Type u :=
  AdicCompletion (maximalIdeal (localRing m i)) (localRing m i)

end FlatAlgebraCat

end
