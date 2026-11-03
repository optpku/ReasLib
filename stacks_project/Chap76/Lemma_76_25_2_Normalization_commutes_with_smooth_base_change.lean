/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.SmoothBaseChange
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

/- Lemma 76.25.2 (Normalization commutes with smooth base change).
Let S be a scheme, and let Y₂ ⟶ Y₁ over X₂ ⟶ X₁ be a fibre square of algebraic
spaces over S, with f : Y₁ ⟶ X₁ quasi-compact and quasi-separated and φ : X₂ ⟶ X₁
smooth. Writing Yᵢ ⟶ Xᵢ' ⟶ Xᵢ for the relative normalization of Xᵢ in Yᵢ, one has
X₂' ≅ X₂ ×_{X₁} X₁'. -/

