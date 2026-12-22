/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.SliceEquivalence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientEquivalence
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.CategoryTheory.Fibered.InheritedPrecoverage.Basic
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Sheafification.Sites
public import ReasLib.AlgebraicGeometry.Scheme.Sites.OverPostScheme

/-!
# Étale modules on a category fibred in groupoids

A category fibred in groupoids `X` over `(Sch/S)_fppf` carries the associated étale
ringed site `(X_étale, 𝒪_X)`, obtained by pulling back the big étale structure sheaf
along the projection. Restriction of an étale module to the small étale site of the
scheme underlying an object of `X` is the composite of slice localization, transport
to `(Sch/U)_étale`, and restriction along `U_étale → (Sch/U)_étale`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Etale.Small

end AlgebraicGeometry.Scheme.Etale.Small

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- Abelian-group-valued weak sheafification exists on the associated étale site. -/
instance etaleTopology_hasWeakSheafify (X : GroupoidsOver S) :
    HasWeakSheafify X.etaleTopology AddCommGrpCat.{u} :=
  Sheafification.Etale.stackHasWeakSheafify X

end AlgebraicGeometry.GroupoidsOver

namespace AlgebraicGeometry.GroupoidsOver.LocalizationGeometry
open AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)

/-- The base equivalence uses the proved Cartesian slice equivalence and the
actual iterated-slice functors. -/
def siteEquivalence : Over x ≌ Over (X.p.obj x).left :=
  (CategoryTheory.FiberedSliceEquivalence.equivalence X.p x).trans (X.p.obj x).iteratedSliceEquiv

@[simp]
theorem siteEquivalence_functor : (siteEquivalence X x).functor = overPostScheme X.p x := rfl

end AlgebraicGeometry.GroupoidsOver.LocalizationGeometry

namespace AlgebraicGeometry.GroupoidsOver.LocalizationAdjunction
open AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)

end AlgebraicGeometry.GroupoidsOver.LocalizationAdjunction

namespace AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
