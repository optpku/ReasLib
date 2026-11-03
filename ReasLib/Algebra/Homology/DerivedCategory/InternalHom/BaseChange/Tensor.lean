/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Pushout.Tensor
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.ScalarExtension.Pushout.Tensor
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.BaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Internal-Hom models after tensor-product base change

This leaf specializes the pushout internal-Hom comparison to the canonical square
`R → A`, `R → R'`, `A' = A ⊗[R] R'`.  It uses the shared scoped right tensor-algebra owner so
consumers can use the specialization without rebuilding local algebra instances.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.DerivedCategory
open CochainComplex.HomComplex
open scoped TensorProduct Algebra.TensorProduct.Right

namespace CochainComplex.HomComplex.Pushout.Tensor

variable {R A R' : Type u}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']
variable [Module.Flat R A]

/- Proof strategy: specialize `CochainComplex.HomComplex.Pushout.representsRHom` to
`A' := A ⊗[R] R'` and discharge its square using the canonical tensor-product `Algebra.IsPushout`. -/

/- Proof strategy: split `hF` with
`(CochainComplex.bounded_iff (ModuleCat A) F).mp hF`, then apply the preceding tensor pushout
theorem and retain the canonical right tensor-algebra scope. -/

/- The source-facing interface starts from the finite-free representative delivered by the
relative model producer.  The finite-projective obligation is an inference detail of the
internal-Hom computation, not mathematical input that downstream users should rebuild. -/

/- Proof strategy: obtain the canonical termwise finite-projective interface from `hPfree`, then
apply `representsRHom_of_bounded`; `ModuleCat.Pushout.Tensor.cochainIso` exposes the
source's `E ⊗[R] R'` view after restriction to `R'`, while `algebraBaseChange` remains the canonical
`A ⊗[R] R'`-valued complex in the conclusion. -/

end CochainComplex.HomComplex.Pushout.Tensor
