/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import Mathlib.AlgebraicGeometry.Sites.Small

/-!
# Affine slices of the syntomic site

This module specializes the topology-independent affine-over restriction API
to the syntomic topology.  Standard finite chart presentations remain in the
separate covering-family module.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

/-- The canonical syntomic Grothendieck topology on the category of schemes
over `S`. -/
abbrev syntomicOverTopology (S : Scheme.{u}) : GrothendieckTopology (Over S) :=
  S.overGrothendieckTopology (@Syntomic)

/-- The canonical syntomic precoverage on affine schemes over `S`, obtained by
restricting the syntomic slice topology. -/
abbrev bigAffineSyntomicPrecoverage (S : Scheme.{u}) : Precoverage S.AffineOver :=
  affineOverPrecoverage S (syntomicOverTopology S)

/-- The canonical syntomic Grothendieck topology on affine schemes over `S`. -/
abbrev bigAffineSyntomicTopology (S : Scheme.{u}) : GrothendieckTopology S.AffineOver :=
  affineOverTopology S (syntomicOverTopology S)

end AlgebraicGeometry.Scheme
