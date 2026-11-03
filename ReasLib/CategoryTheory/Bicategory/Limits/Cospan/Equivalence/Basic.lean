/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic equivalence data for bicategorical cospans

This leaf owns the walking-cospan specialization of generic pointwise-equivalence data.  The
three vertex equivalences and their component comparison isomorphisms are retained explicitly;
the inverse transformation and coherence are supplied by the neutral mate construction.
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

namespace Implementation

end Implementation

/- Data audit (mathlib 4.32): `pointwiseEquivalence` delegates to the generic
`PointwiseEquivalence.ofComponents` and retains all three supplied equivalences and comparison
isomorphisms as explicit non-`Prop` data. Any deferred content is inherited triangle/coherence
proof data; no witness is selected by this cospan specialization. -/

end CategoryTheory.Bicategory.CospanTransform
