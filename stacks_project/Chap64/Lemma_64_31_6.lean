/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.NumberTheory.Automorphic.CuspForms.Algebraicity
import StacksCheckRecall

universe u v

open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.SchemeOverField.CuspForms
open TopologicalSpace

/- Lemma 64.31.6. Algebraicity of eigenvalues. If `Λ` is a field, the eigenvalues `t_v` for
`f ∈ C(Λ)` are algebraic over the prime subfield `⊥ ⊂ Λ`; the character is
prime-subfield-valued and extended to `Λ`. -/

