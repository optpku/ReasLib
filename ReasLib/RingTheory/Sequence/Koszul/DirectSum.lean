/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Distributive.Monoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import ReasLib.RingTheory.Sequence.Koszul.Family
public import ReasLib.RingTheory.Sequence.Koszul.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul complexes of direct sums

The Koszul complex of a coproduct linear form is the tensor product of the two Koszul complexes.
The comparison is built from explicit maps on exterior powers in both directions.  Finite-family
concatenation is exposed as a specialization through the canonical coordinate equivalence.

@stack 0664
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory HomologicalComplex MonoidalCategory
open scoped KoszulComplex

namespace KoszulComplex

variable {R : Type u} [CommRing R]
variable {E E' : Type u} [AddCommGroup E] [Module R E]
  [AddCommGroup E'] [Module R E']

namespace DirectSum

/-- Ambient exterior-algebra multiplication defining the reverse map on a `(p,q)` tensor
summand. -/
@[stacks 0664 "ambient reverse direct-sum Koszul comparison"]
noncomputable def reverseAmbient (p q : ℕ) :
    TensorProduct R (⋀[R]^p E) (⋀[R]^q E') →ₗ[R] ExteriorAlgebra R (E × E') :=
  let left : ⋀[R]^p E →ₗ[R] ExteriorAlgebra R (E × E') :=
    (ExteriorAlgebra.map (LinearMap.inl R E E')).toLinearMap.comp (Submodule.subtype _)
  let right : ⋀[R]^q E' →ₗ[R] ExteriorAlgebra R (E × E') :=
    (ExteriorAlgebra.map (LinearMap.inr R E E')).toLinearMap.comp (Submodule.subtype _)
  (LinearMap.mul' R (ExteriorAlgebra R (E × E'))).comp (TensorProduct.map left right)

end DirectSum

namespace Family

/-- The canonical coordinate equivalence sending a pair of finite vectors to their
concatenation. -/
@[stacks 0664 "coordinate equivalence for appended Koszul families"]
noncomputable def appendLinearEquiv (r s : ℕ) :
    ((Fin r → R) × (Fin s → R)) ≃ₗ[R] (Fin (r + s) → R) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) R R).symm ≪≫ₗ
    LinearEquiv.piCongrLeft' R (fun _ : Fin r ⊕ Fin s ↦ R) finSumFinEquiv

end Family
end KoszulComplex
