/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap79.Remark_79_12_6_Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.CompactSupport
import StacksCheckRecall

/-! # Compactly supported étale two-element sections and the finite-part sheaf -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale Opposite
open AlgebraicGeometry.AlgebraicSpace.FinitePart
universe u

/- Remark 79.12.6 (1): if `V ⟶ Y` is étale and `s` is a section of
`f_! 𝐅₂` over `V`, then `s` is an 𝐅₂-section on `V ×_Y X` with proper
support `Z = Supp(s)` over `V`. Local quasi-finiteness upgrades
`Z ⟶ V` to a finite morphism, and the support of a constant abelian
sheaf is open, so the pair `(V ⟶ Y, Supp(s))` satisfies 79.12.0.1. -/

/- Remark 79.12.6 (2): for a separated locally quasi-finite morphism of
schemes, `f_! 𝐅₂ ≅ (X/Y)_fin` after restriction to `Y_étale`. -/

/- Remark 79.12.6 (3): the comparison identifies 𝐅₂-addition of compactly
supported sections with symmetric difference of finite-part opens, and
identifies 𝐅₂-multiplication with intersection, recovering the 𝐅₂-algebra
structure of Remark 79.12.5. -/

