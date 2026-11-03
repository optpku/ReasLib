/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap66.Definition_66_3_1_Separation
public import stacks_project.Chap66.Lemma_66_13_1_IsScheme
public import stacks_project.Chap68.Lemma_68_4_5_Fibre
public import stacks_project.Chap68.Lemma_68_5_1_PropertyAlpha
public import stacks_project.Chap68.Lemma_68_12_8_Decent
public import stacks_project.Chap68.Lemma_68_17_4_Relative
public import stacks_project.Chap68.Remark_68_17_10_VeryReasonable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conditions
import StacksCheckRecall

/-!
# Implications among bounded-fibre and separation conditions

Conditions (α)–(θ) on an algebraic space form the implication diamond of
Lemma 68.5.1. Condition (ι), being a quasi-separated scheme, is the pair
`IsScheme` and `IsAbsolutelyQuasiSeparated`; the arrows (ι) ⇒ (θ) and
(ι) ⇒ (η) are the corresponding projections and are not restated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.5.1 (1): condition (γ) at every point is equivalent to (α) and
(β) at every point. -/

/- Condition (γ) is the affine étale chart and self-relation finite-fibre test
at every point. -/

/- Lemma 68.5.1 (2): (δ) implies (γ). -/

/- Lemma 68.5.1 (3): (ε) implies (δ). -/

/- Lemma 68.5.1 (4): (ζ) implies (ε). -/

/- Lemma 68.5.1 (5): (η) implies (ζ). -/

/- Lemma 68.5.1 (6): (θ) implies (ζ). -/

end AlgebraicGeometry.AlgebraicSpace
