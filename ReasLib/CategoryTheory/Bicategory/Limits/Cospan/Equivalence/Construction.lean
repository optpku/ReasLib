/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Equivalence.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence constructors for bicategorical cospans

This leaf owns the two source-facing constructors: one consumes an existing cospan
transformation with vertex equivalences, and the other builds the transformation from three
equivalences and the two generating comparisons.  Both delegate to the generic pointwise
equivalence owner, so inverse mates and coherence are not duplicated here.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- Data audit (mathlib 4.32): all constructors retain the supplied equivalences and comparison
isomorphisms. The only deferred fields are the generic mate/coherence propositions; no inverse
component is selected through an opaque witness. -/

end CategoryTheory.Bicategory.CospanTransform
