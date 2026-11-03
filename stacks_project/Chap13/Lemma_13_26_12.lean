/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Filtration.Derived.Injective
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.26.12

The bounded-below filtered-injective model, its equivalence certificate, and the resulting
equivalence are owned by a common namespace in ReasLib. A supplied strict resolution also gives
a concrete comparison with its filtered-injective homotopy object.
-/

namespace CategoryTheory.FilteredObject.FiniteDerived.Plus.FilteredInjective

universe v u

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
  [HasDerivedCategory (GradedObject ℤ C)]

section Resolutions

variable {K : CochainComplex.Plus (FilteredObject.Finite.category C)}

/- The source proof uses the filtered-injective homotopy object carried by a strict resolution. -/

/- The resolution comparison is a right resolution for the filtered-injective inclusion. -/

/- In the derived category, the comparison has its explicit formal inverse. -/

end Resolutions

variable [EnoughInjectives C]

/- Lemma 13.26.12 (`015Q`): bounded-below complexes of finite filtered-injective objects compute
the bounded-below finite filtered derived category. -/

/- The canonical functor whose equivalence is asserted by the lemma. -/

/- The proposition-level equivalence certificate used by downstream derived constructions. -/

/- The bundled equivalence constructed from a supplied model-equivalence certificate. -/

end CategoryTheory.FilteredObject.FiniteDerived.Plus.FilteredInjective
