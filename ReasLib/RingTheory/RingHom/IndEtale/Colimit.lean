/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Presentation
public import Mathlib.CategoryTheory.Presentable.ColimitPresentation
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.IndEtale.Basic

@[expose] public section

/-!
# Filtered colimits of ind-etale ring maps

This module owns the categorical closure properties of
`RingHom.IndEtale.Raw`. It deliberately exposes only the
presentation and closure interfaces that downstream consumers need, rather
than a particular pair-stage construction of their proofs.

@stack 0BSJ
-/

open CategoryTheory Limits MorphismProperty
open CommRingCat CommRingCat.Hom

universe u v

namespace RingHom

namespace IndEtale.Raw

section

variable {R : Type u} [CommRing R]

end

section

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {J : Type v} [Category.{v} J] [IsFiltered J]

end

section

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]

end

end IndEtale.Raw

namespace IndEtale

section

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {J : Type v} [Category.{v} J] [IsFiltered J]

end

section

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]

end

end IndEtale

end RingHom
