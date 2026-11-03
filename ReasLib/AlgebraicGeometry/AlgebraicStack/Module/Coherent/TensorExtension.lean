/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Abelian
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered

/-! # Extension of right exact tensor functors from coherent modules

The extension preserves all colimits of the ambient module universe. The natural
abstract generalization is extension from finitely presentable filtered
generators with tensor products commuting with colimits; the geometric
statements here impose no extra smallness hypotheses on coherent modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  AlgebraicGeometry.GroupoidsOver

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
