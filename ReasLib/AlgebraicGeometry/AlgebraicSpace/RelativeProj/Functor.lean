/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Triple

/-! # Imports for the relative Proj functor

This module re-exports the relative Proj triples and the affine étale site of an
algebraic space. It also makes available graded algebra and graded monoid theory,
including quasi-coherence for graded algebra sheaves and generation of a graded
algebra by a single homogeneous component.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped TensorProduct
open AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Sheaf.InternalModule
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace DegreeOneFunctor

namespace IsAssociatedToTriples

end IsAssociatedToTriples

end DegreeOneFunctor

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
