/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.RingTheory.Henselian.StrictHenselian

/-!
# Schemes with strictly henselian stalks

The class `HasStrictlyHenselianStalks S` requires every local ring of the scheme `S`
to be henselian with separably closed residue field. The theorem
`HasStrictlyHenselianStalks.spec` gives this condition at any point of `S`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme

/-- A scheme whose structure-sheaf stalks are all strictly henselian local rings. -/
class HasStrictlyHenselianStalks (S : Scheme.{u}) : Prop where
  stalks : ∀ x : S, StrictHenselianLocalRing (S.presheaf.stalk x)

/-- The defining stalk condition of `HasStrictlyHenselianStalks`. -/
theorem HasStrictlyHenselianStalks.spec (S : Scheme.{u}) [HasStrictlyHenselianStalks S]
    (x : S) : StrictHenselianLocalRing (S.presheaf.stalk x) :=
  HasStrictlyHenselianStalks.stalks x

end AlgebraicGeometry.Scheme
