/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Big
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import Mathlib.CategoryTheory.Whiskering

/-!
# Ringed morphisms between standard scheme sites

The maps on structure sheaves are induced by the projection from each fibre product.  The
small-to-big constructions use the continuous-and-cocontinuous site presentation of the
existing morphisms of topoi and their explicit inverse-image maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u uC vC uD vD

namespace AlgebraicGeometry.Scheme.Site

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

end AlgebraicGeometry.Scheme.Site

namespace AlgebraicGeometry.StandardTopology.Big

variable {S T : Scheme.{u}}

end AlgebraicGeometry.StandardTopology.Big

namespace AlgebraicGeometry.Scheme.Etale.Small

variable {S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.Small

namespace AlgebraicGeometry.Scheme.Zariski.Small

variable {S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Zariski.Small
