/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtalePrecoverage.ChosenSite

/-!
# Chosen big sites of algebraic spaces

The canonical chosen-site API and its étale specialization are available from
the shared mathematical library.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Cardinal

universe u

#check (AlgebraicGeometry.AlgebraicSpace.ChosenBigSite :
  ∀ {S : Scheme.{u}}, Precoverage (AlgebraicSpace S) → Type (u + 2))

#check (AlgebraicGeometry.AlgebraicSpace.ChosenBigSite.ofBound :
  ∀ {S : Scheme.{u}} {P : Precoverage (AlgebraicSpace S)} (κ : Cardinal.{u + 1}),
    (P.restrictCardinalLE κ).IsSite →
    P.coversUpToCombinatorialEquivalence (P.restrictCardinalLE κ) →
    AlgebraicSpace.ChosenBigSite P)

#check (AlgebraicGeometry.AlgebraicSpace.ChosenBigSite.precoverage :
  ∀ {S : Scheme.{u}} {P : Precoverage (AlgebraicSpace S)},
    AlgebraicSpace.ChosenBigSite P → Precoverage (AlgebraicSpace S))

#check (AlgebraicGeometry.AlgebraicSpace.ChosenBigSite.toGrothendieck :
  ∀ {S : Scheme.{u}} {P : Precoverage (AlgebraicSpace S)},
    AlgebraicSpace.ChosenBigSite P → GrothendieckTopology (AlgebraicSpace S))

