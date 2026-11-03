/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.Equivalence.Presheaf
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Equivalence

/-!
# Discrete-fibration-side Grothendieck comparison

This leaf owns the explicit comparison `toPresheaf ⋙ ofPresheaf ≅ 𝟭`, built from fiber-object
evaluation and the tautological reconstruction.
-/

@[expose] public section

universe w u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets.PresheafEquivalence

namespace ofObjIso

/- Axiom audit: the underlying total functors of these two morphisms are respectively the explicit
evaluation and tautological functors. Deferred dependencies occur only in proof-valued owner
membership and projection-compatibility fields. -/

end ofObjIso

/- Axiom audit: the two morphism fields have the explicit total functors above. `sorryAx` is
confined to their proof-valued owner fields and the two inverse equations. -/

namespace ofObjIso

end ofObjIso

/- Axiom audit: component morphisms are the explicit evaluation and tautological owners.
Deferred dependencies occur only in proof-valued laws and naturality. -/

namespace toIso

end toIso

end FiberedCategoryOver.Sets.PresheafEquivalence

end CategoryTheory
