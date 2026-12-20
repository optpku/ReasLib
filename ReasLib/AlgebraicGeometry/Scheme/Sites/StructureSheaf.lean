/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic

/-!
# Structure sheaves on the standard scheme sites

This module constructs the global-sections presheaf for a scheme-valued realization functor
and bundles its standard big, small étale, and small Zariski specializations as ring sheaves
and ringed sites.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Site

variable {C : Type w} [Category.{v} C]

/-- The ring presheaf obtained by taking global sections of a scheme-valued functor. -/
abbrev structurePresheaf (F : C ⥤ Scheme.{u}) : Cᵒᵖ ⥤ RingCat.{u} :=
  F.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat

end AlgebraicGeometry.Scheme.Site

namespace AlgebraicGeometry.StandardTopology.Big

end AlgebraicGeometry.StandardTopology.Big

namespace AlgebraicGeometry.Scheme.Etale.Small

end AlgebraicGeometry.Scheme.Etale.Small

namespace AlgebraicGeometry.Scheme.Zariski.Small

end AlgebraicGeometry.Scheme.Zariski.Small
