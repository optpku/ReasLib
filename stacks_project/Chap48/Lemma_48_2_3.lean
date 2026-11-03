/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.AffineComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory.InternalHom
open CategoryTheory.MonoidalClosed
open Functor.PullbackInternalHom.Left
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived
open Scheme
open Scheme.ModuleDerived.InternalHom

noncomputable section

universe u

/- Lemma 48.2.3: over a Noetherian commutative ring, affine tilde carries the derived Hom
of a complex with finite cohomology modules into a complex of finite injective dimension to
the derived internal Hom of the corresponding complexes on the affine spectrum. -/

