/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Separable.Generated

@[expose] public section

/-!
# Separable Primitive Presentations of Finitely Generated Field Extensions

This module owns the reusable primitive-element presentation of a finitely generated separably
generated field extension.  In the algebraic interface, ``finitely generated'' is represented by
`Algebra.EssFiniteType`: a field of finite transcendence degree with finite algebraic residual
extension need not be finite type as an algebra, but is essentially finite type.  The source-facing
enumeration of a transcendence basis is separated from the intrinsic statement that the residual
finite separable extension has a primitive element.

@stack 030Q
-/

open scoped IntermediateField

universe u v

namespace IntermediateField

variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]

end IntermediateField

namespace IsTranscendenceBasis

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

end IsTranscendenceBasis

namespace Algebra.IsSeparablyGenerated

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

namespace Primitive

end Primitive

end Algebra.IsSeparablyGenerated
