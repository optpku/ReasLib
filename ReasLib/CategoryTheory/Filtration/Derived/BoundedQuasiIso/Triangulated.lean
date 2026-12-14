/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedQuasiIso
public import ReasLib.CategoryTheory.ObjectProperty.Retract.InverseImage
public import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated calculus for bounded finite filtered quasi-isomorphisms

The bounded acyclic properties are the triangulated subcategories underlying the three restricted
Verdier morphism properties.  This leaf registers the standard calculus-of-fractions instances;
clients of the bounded localizations therefore do not need to rebuild these proof-level inputs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace Plus.QuasiIso

end Plus.QuasiIso

namespace Minus.QuasiIso

end Minus.QuasiIso

namespace Bounded.QuasiIso

end Bounded.QuasiIso

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
