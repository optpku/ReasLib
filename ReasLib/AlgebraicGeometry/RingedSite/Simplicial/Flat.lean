/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Restriction
public import ReasLib.CategoryTheory.Sites.Simplicial.Stage
public import ReasLib.CategoryTheory.Sites.Simplicial.Total

/-!
# Stage inclusions of a ringed simplicial site

The total ringed site `(Sh(C_total), O)`, the degree-`n` ringed site `(Sh(C_n), O_n)`
with `O_n` the continuous inverse image of `O` along `ofStage`, the flat morphism of
ringed topoi `g_n`, and the component `a_n = a ∘ g_n` of an augmentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite

noncomputable section

universe u v w uD vD

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [IsSiteDiagram C J]

variable [UnivLE.{max u v, w}]

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [∀ n, HasSheafify ((J n).toGrothendieck) (Type w)]

end CategoryTheory.SimplicialSites
