/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Affine
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.RingTheory.Henselian.StrictHenselian

/-!
# Schemes with strictly henselian stalks

The class `HasStrictlyHenselianStalks S` requires every local ring of the scheme `S`
to be henselian with separably closed residue field. The field
`HasStrictlyHenselianStalks.stalks` gives this condition at each point of `S`.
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

end AlgebraicGeometry.Scheme
