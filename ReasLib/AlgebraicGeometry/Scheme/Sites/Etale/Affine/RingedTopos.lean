/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.DenseSubsite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf

/-!
# The affine comparison for the small étale ringed topos

The dense inclusion of affine étale objects into the small étale site gives a
canonical morphism from the affine ringed topos, carrying the restricted
lifted structure sheaf, to the full small étale ringed topos.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallAffineComparison

/-- The morphism of topoi induced by the dense inclusion of affine étale objects into the
small étale site. -/
noncomputable def morphismOfTopoi (S : Scheme.{u}) :
    MorphismOfTopoiIn.{u + 1, u + 1, u, u, u + 1}
      S.smallEtaleTopology (Scheme.AffineEtale.topology S) :=
  Functor.IsDenseSubsite.morphismOfTopoiIn (Scheme.AffineEtale.Spec S)

end AlgebraicGeometry.Scheme.Etale.SmallAffineComparison
