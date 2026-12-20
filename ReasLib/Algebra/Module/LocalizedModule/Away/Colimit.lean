/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Group.Submonoid.Divisibility
public import ReasLib.Algebra.Module.LocalizedModule.Away.Map

/-!
# Principal Localizations Indexed by Divisibility

This leaf records the diagram of principal localizations indexed by the
divisibility preorder on a submonoid and its canonical cocone into the total
localization.

The descent morphism below is concrete; only its well-definedness, linearity, and universal
property laws are deferred as proposition-valued statements.

@stack 00CR
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace LocalizedModule.Away

variable {R : Type u} [CommRing R]

/-- Tag `00CR`: the `ModuleCat R` morphism between principal localizations
induced by a divisibility relation inside a submonoid. -/
@[stacks 00CR "principal localized module divisibility morphism"]
noncomputable def divisibilityMap
    (S : Submonoid R) (M : Type v) [AddCommGroup M] [Module R M]
    {a b : S.Divisibility} (h : a ≤ b) :
    ModuleCat.of R (LocalizedModule.Away (a : R) M) ⟶
      ModuleCat.of R (LocalizedModule.Away (b : R) M) :=
  ModuleCat.ofHom (mapOfDvd (M := M) (a : R) (b : R) h)

namespace divisibilityCoconeDesc

end divisibilityCoconeDesc

end LocalizedModule.Away
