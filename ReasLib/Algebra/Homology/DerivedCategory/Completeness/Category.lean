/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Structure
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
import Mathlib.Tactic.CrossRefAttribute

/-!
# The category of derived-complete modules

@stack 0GLP
@stack 091U

This leaf owns the categorical consequences of the derived-completeness predicate.  The predicate
itself and the derived-completion reflector live in `Completeness`; this file exposes the module
subcategory and its reusable exactness, limit, colimit, and adjunction interfaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedComplete

variable {A : Type u} [CommRing A]

/-! The following abbreviations keep categorical statements at the level of the mathematical
subcategory rather than repeating the full object-property expression. -/

/-- The object property of `A`-modules that are derived complete with respect to `I`. -/
@[stacks 0GLP "derived-complete module property"]
abbrev property (I : Ideal A) : ObjectProperty (ModuleCat A) :=
  ModuleCat.derivedCompleteObjectProperty I

/-- The full subcategory of `A`-modules derived complete with respect to `I`. -/
@[stacks 0GLP "the category of derived-complete modules"]
abbrev category (I : Ideal A) := (property I).FullSubcategory

/-- The inclusion of derived-complete modules into all `A`-modules. -/
@[stacks 0GLP "inclusion of derived-complete modules"]
abbrev inclusion (I : Ideal A) : category I ⥤ ModuleCat A := (property I).ι

/-- Explicit reflector data for the inclusion of derived-complete `A`-modules.  This remains an
ordinary structure argument because a left adjoint is a choice, not canonical instance data. -/
@[stacks 0GLP "reflector onto derived-complete modules"]
abbrev Reflector (I : Ideal A) := ObjectProperty.Reflector (property I)

/-! ### Exact and limit structure -/

-- Proof strategy: apply localization-away derived Hom to a short exact sequence and use
-- the resulting long exact sequence to prove closure under kernels, cokernels, and extensions.

-- Proof strategy: construct limits through the full-subcategory limit API; products and
-- equalizers stay derived complete because the localization-away Hom predicates commute
-- with the corresponding limits.

/- The inclusion is exact as a bundled Mathlib functor property. -/

-- Proof strategy: invoke exactness of the inclusion of a weak Serre full subcategory, using
-- `isWeakSerreClass I` and the ambient abelian structure on `ModuleCat A`.

/- The ambient and subcategory limits are represented at the same universe level, as in `HasLimits`.
-/

-- Proof strategy: use the full-subcategory limit construction from `hasLimits I` and show
-- its cone is the ambient limit cone after applying the inclusion.

/-! ### Finite-generation consequences -/

-- Proof strategy: use the reflector supplied by finite generation; a reflective full
-- subcategory of the cocomplete module category inherits all colimits.

-- Proof strategy: take the finite-generation derived-completion reflector from the canonical
-- completeness owner and identify its fixed objects with `property I`.

-- Proof strategy: apply `ObjectProperty.Reflector.ofIsRightAdjoint` to
-- `inclusion_isRightAdjoint I hI` and package the resulting reflector as a `Nonempty` witness.

namespace chosenReflectionIso

-- Proof strategy: unfold `chosenReflectionIso` and use the unit compatibility theorem for
-- `Adjunction.leftAdjointUniq`, then reassociate whiskering with the inclusion.

end chosenReflectionIso

end ModuleCat.DerivedComplete

namespace DerivedCategory.DerivedComplete

variable {A : Type u} [CommRing A]

/-! The derived-category side of the 091U statement is exposed separately from the module
subcategory.  This keeps the cohomology-in construction reusable for any coefficient property
which later acquires the same comparison theorem. -/

-- Proof strategy: ext a derived object and apply the canonical theorem that derived
-- completeness is equivalent to derived completeness of every cohomology module.

/--
 * The full subcategory of derived-complete objects, presented through the canonical
 * cohomology-in construction.
-/
@[stacks 091U "derived-complete derived-category subcategory"]
abbrev category (I : Ideal A) :=
  (DerivedCategory.derivedCompleteObjectProperty I).FullSubcategory

/--
 * The same full subcategory presented by degreewise cohomology membership.
-/
@[stacks 091U "cohomology-presented derived-complete subcategory"]
abbrev cohomologyCategory (I : Ideal A) :=
  (DerivedCategory.cohomologyIn (ModuleCat.derivedCompleteObjectProperty I)).FullSubcategory

-- Proof strategy: evaluate `property_eq_cohomologyIn I` at `K` and unfold the two object
-- properties only at the final membership step.

end DerivedCategory.DerivedComplete

end
