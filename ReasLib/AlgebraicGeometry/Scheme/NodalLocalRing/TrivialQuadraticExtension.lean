/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.Nodal.TrivialQuadraticExtension
public import ReasLib.AlgebraicGeometry.Scheme.NodalLocalRing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PointsOver

/-!
# Nodal local rings and trivial quadratic extensions

This module gathers the imports for studying nodal local rings on schemes and the
trivial quadratic extension in the local ring setting. It also re-exports the
point fibers of scheme morphisms and the induced residue-field algebras at points
lying over a fixed base point.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Hom.PointsOver
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
