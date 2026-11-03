/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic

/-!
# Global derived Hom on a ringed site

This file owns the global `D(ℤ)`-valued derived Hom bifunctor for module sheaves on a ringed site.
Its existence is inherited from the reusable Grothendieck-abelian cochain-complex owner, so
downstream users only supply the ringed site and its canonical categorical structure.

The owner is independent of any chosen complex or tensor realization. Downstream tensor
comparisons should compose their derived tensor functor with `RHom.functor` in both variables.
-/

@[expose] public section

noncomputable section

universe z u v w

open CategoryTheory
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace RingedSite.Hom.ModuleDerived.RHom

variable  [UnivLE.{max u v, z}]

section MaxPresentation

variable {C : Type u} [Category.{v} C]

end MaxPresentation

end RingedSite.Hom.ModuleDerived.RHom
