/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.RingTheory.Regular.GRing
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.AlgebraicGeometry.GroupoidsOver.RimSchlessinger
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormalObject.Effective
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreserving
public import ReasLib.AlgebraicGeometry.GroupoidsOver.OpennessOfVersality
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FiniteDimensionalPredeformations
public import ReasLib.AlgebraicGeometry.GroupoidsOver.SmoothFiniteTypeObject

/-!
# Existence of smooth finite-type charts

If `S` is locally Noetherian, `X` is a category fibred in groupoids over
`(Sch/S)_fppf` whose diagonal is representable by algebraic spaces, and `X`
is limit preserving, has the Rim–Schlessinger property and finite-dimensional
predeformations, has effective formal objects, and satisfies openness of versality,
then every finite-type residue object over a G-ring stalk is
approximated by a smooth finite-type 2-Yoneda 1-morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.Groupoids
open AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver
