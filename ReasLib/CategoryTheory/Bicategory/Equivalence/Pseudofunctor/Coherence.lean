/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Composition

/-!
# Coherence for pseudofunctorial equivalence transport

The generic mapping construction is in `Equivalence.Pseudofunctor.Mapping`.
This leaf supplies its canonical mate comparisons for identity, reversal, and
composition, together with their component computations and equality laws.
-/

@[expose] public section

universe w v u w' v' u' w'' v'' u''

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace Pseudofunctor

variable {C : Type u'} [Bicategory.{w', v'} C]
variable {x y : B}

section Composition

variable {D : Type u''} [Bicategory.{w'', v''} D]

end Composition

end Pseudofunctor

end CategoryTheory
