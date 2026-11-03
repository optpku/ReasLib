/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomological dimension of sections on a ringed site

This leaf specializes the generic right-derived-functor predicates to additive module sections
over an object of a ringed site.  In particular, coproduct compatibility is expressed once for
the canonical sections functor instead of being repeated degree by degree in chapter statements.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleCohomology

variable  [UnivLE.{max u v, z}]

end RingedSite.Hom.ModuleCohomology

end
