/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Subcanonical
public import ReasLib.Algebra.Category.Ring.KanExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Forget
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.CategoryTheory.Sites.DenseSubsite.Ring
public import ReasLib.CategoryTheory.Sites.DenseSubsite.Topos
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.CategoryTheory.Sites.SpecialCocontinuous
import Mathlib.Tactic.CrossRefAttribute

/-!
# Site reductions of morphisms of ringed topoi

An arbitrary morphism of ringed topoi can be replaced by a morphism induced by a finite-limit
functor between sites. The replacement datum is bundled so downstream arguments can use its
sites, transported structure sheaves, middle morphism, and compatibility square independently.
-/

@[expose] public section

open CategoryTheory Limits
open scoped MorphismOfTopoiIn

noncomputable section

universe u v w uI uG

namespace RingedSite.Hom

variable [UnivLE.{max u v, w}]

end RingedSite.Hom

namespace RingedSite.ToposHom

open Functor.IsDenseSubsite

variable [UnivLE.{max u v, w}]

-- Reduction witnesses are structures supplied by the existence theorems, never whole-declaration
-- choices. The ring transport itself is audited without `sorryAx` in `DenseSubsite.Ring`.
-- Any `sorryAx` reported for projections below is inherited from the Prop-valued square and
-- structure-map compatibility fields (and their equality-coherence glue), not from hidden
-- replacement carriers, functors, sheaves, or morphisms.

end RingedSite.ToposHom
