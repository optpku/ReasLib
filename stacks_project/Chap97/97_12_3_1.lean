/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap97.Lemma_97_12_1_Map
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory CategoryTheory.TwoFibreProduct

universe u

section
variable {S : Scheme.{u}}

variable  (d : ℕ) (hd : 1 ≤ d)

variable {U : Over S}

/- 97.12.3.1: the displayed 2-fibre product
`(Sch/U)_fppf ×_{ξ, ℋ_d(𝒳/𝒴)} ℋ_d(𝒳'/𝒴)` is
the apex in `GroupoidsOver S` of the concrete finite Hilbert-stack cospan.
The first leg is the Yoneda representative of the fibre object `ξ` over `U`.
The second leg is the canonical morphism `ℋ_d(𝒳'/𝒴) ⟶ ℋ_d(𝒳/𝒴)`
induced by the identity-base square with comparison cell `γ`, for positive
degree `d` and representable étale `G`. -/

end
