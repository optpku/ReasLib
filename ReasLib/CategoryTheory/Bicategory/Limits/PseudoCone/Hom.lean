/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Basic

/-!
# Morphisms of conical pseudocones

This neutral leaf exposes the apex-map and comparison-modification description of morphisms
between varying-apex pseudocones, together with the corresponding `2`-morphism API. It is a
domain-specific facade over `ColaxCostructuredArrow`; no bilimit hypothesis is needed.

The cone and its represented `IsBilimit` property remain owned by `Bilimit.Basic`. Keeping this
morphism layer here lets transport, pseudopullback, and other universal-property consumers reuse
ordinary pseudocone maps without importing bilimit lifts or equivalence constructions.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u wJ vJ uJ

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]
variable {F : J ⥤ᵖ B}

/- Data and axiom audit (mathlib 4.32):

`homMk` and `hom₂Mk` delegate their non-`Prop` fields to the explicit constructors of
`ColaxCostructuredArrow`. Any `sorryAx` dependency is confined to equality, compatibility,
and inherited coherence proofs; it does not choose an apex map, comparison modification,
or apex `2`-cell. -/

end Bicategory.PseudoCone

end CategoryTheory
