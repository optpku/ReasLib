/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.InternalHom.Shift
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open CochainComplex.HomComplex

variable {R : Type u} [CommRing R]

section Complex

variable (M N : CochainComplex (ModuleCat.{v} R) ℤ) (k : ℤ)

/- Remark 22.13.7 (0FQ9) (1): the canonical first-variable shift map is an isomorphism
`Hom^•(M, N)[-k] ≅ Hom^•(M⟦k⟧, N)` of cochain complexes of `R`-modules. -/

end Complex

section OfLeft

variable {A : CochainDGAlgebra.{u, v} R}
  {M N : CochainComplex (ModuleCat.{v} R) ℤ}
variable  (k : ℤ)

/- Remark 22.13.7 (0FQ9) (2): the canonical first-variable shift isomorphism
`Hom^•(M, N)[-k] ≅ Hom^•(M⟦k⟧, N)` respects the induced right differential graded
`A`-module structures when `M` is a left DG module. -/

end OfLeft

section OfRight

variable {A : CochainDGAlgebra.{u, v} R}
  {M N : CochainComplex (ModuleCat.{v} R) ℤ}
variable  (k : ℤ)

/- Remark 22.13.7 (0FQ9) (3): the canonical first-variable shift isomorphism
`Hom^•(M, N)[-k] ≅ Hom^•(M⟦k⟧, N)` respects the induced left differential graded
`A`-module structures when `M` is a right DG module. -/

/- The source of the right-action comparison uses the global signed shift of left DG modules. -/

end OfRight
