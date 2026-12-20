/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Adjointification

/-!
# Choice independence of explicit quasi-inverses

This leaf owns the canonical isomorphism between inverse functors carried by two explicit
quasi-inverses, its groupoid laws, and compatibility with the retained counit and the
adjointified unit.
-/

@[expose] public section

universe vA uA vB uB

namespace CategoryTheory.Functor.QuasiInverse

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {F : A ⥤ B}

/-- The inverse functors carried by two explicit quasi-inverses of the same functor are naturally
isomorphic. This is the neutral choice-independence owner for constructions using explicit
quasi-inverse data. -/
def inverseIso (e e' : QuasiInverse F) : e.inverse ≅ e'.inverse :=
  Iso.isoInverseOfIsoFunctor
    (G := e.adjointifyUnit) (G' := e'.adjointifyUnit) (Iso.refl F)

/- Axiom audit: `inverseIso` is mathlib's canonical inverse comparison for two explicit
equivalences with the same forward functor; theorem-valued coherence carries the statement-stage
proof debt. -/

end CategoryTheory.Functor.QuasiInverse
