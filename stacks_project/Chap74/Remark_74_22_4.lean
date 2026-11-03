/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import stacks_project.Chap74.Definition_74_22_3_DescentData
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits

universe u v

/- Remark 74.22.4 (1): the pairwise comparison maps of algebraic-space descent data
are isomorphisms pr₀* Vᵢ ≅ pr₁* Vⱼ of algebraic spaces over the chosen pairwise
overlaps Xᵢ ×_X Xⱼ. -/

/- Remark 74.22.4 (2): these pairwise comparison isomorphisms satisfy the cocycle
equation pr₀₂* φᵢₖ = pr₁₂* φⱼₖ ∘ pr₀₁* φᵢⱼ after pullback to every chosen triple
overlap, in the same shape as quasi-coherent descent. -/

