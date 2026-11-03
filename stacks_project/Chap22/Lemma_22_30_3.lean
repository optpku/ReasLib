/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Bimodule.TensorHom
public import ReasLib.Algebra.Module.Graded.Bimodule.TensorHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedCategory
open scoped ModuleCat.Algebra RelativeTensor

noncomputable section

universe u v w x y z

section Ordinary

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {M : Type x} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
variable [IsScalarTower R Aᵐᵒᵖ M]
variable {N : Type y} [AddCommGroup N] [Module R N] [Module A N] [Module Bᵐᵒᵖ N]
variable [IsScalarTower R A N] [IsScalarTower R Bᵐᵒᵖ N]
variable [SMulCommClass A Bᵐᵒᵖ N]
variable {P : Type z} [AddCommGroup P] [Module R P] [Module Bᵐᵒᵖ P]
variable [IsScalarTower R Bᵐᵒᵖ P]

/- Lemma 22.30.3 (09LN), ordinary clause: maps from the relative tensor product and maps into
the internal Hom are canonically `R`-linearly equivalent. -/

/- Evaluation on pure tensors and naturality characterize the ordinary adjunction. -/

end Ordinary

section Graded

open GradedModule

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ℤ → Submodule R B} [GradedAlgebra 𝒝]
variable (M : Right.{0, x, v, u} 𝒜)
variable (N : Bimodule.{0, y, w, v, u} 𝒜 𝒝)
variable (P : Right.{0, z, w, u} 𝒝)

/- Lemma 22.30.3 (09LN), graded clause: in every degree, homogeneous maps from the graded
relative tensor product and into the graded internal Hom are linearly equivalent. -/

/- The degreewise equivalences assemble into the reusable total graded equivalence. -/

/- Pure-tensor evaluation and three-variable naturality characterize the graded adjunction. -/

end Graded

section DifferentialGraded

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/- Lemma 22.30.3 (09LN), differential graded clause: relative tensor and fixed-source internal
Hom are canonically isomorphic as enriched Hom complexes. -/

/- Its forward and inverse components recover the degreewise tensor-Hom equivalences. -/

end DifferentialGraded
