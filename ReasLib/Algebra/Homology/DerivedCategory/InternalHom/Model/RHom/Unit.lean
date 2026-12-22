/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Localization.Prod
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Comparison
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Basic
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.At
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The unit object for canonical module `RHom`

The degree-zero regular module is the source-facing unit object.  This leaf owns its concrete
object and scalar maps, and it also provides the right-adjoint transport which turns an *explicit*
comparison between derived tensoring by that object and the identity into an `RHom` unit
isomorphism.  The comparison is intentionally an input: a closed presentation alone does not
choose a derived tensor-unit isomorphism.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.MonoidalCategory

namespace CategoryTheory.DerivedCategory.InternalHom.RHom.Unit

variable {A : Type u} [CommRing A]

/-- 0E1U: The regular module placed in degree zero in `D(A)`. -/
@[stacks 0E1U "degree-zero regular derived module"]
noncomputable abbrev single : DerivedCategory (ModuleCat A) :=
  ModuleCat.single0 (ModuleCat.of A A)

/- The scalar endomorphism is kept concrete, so downstream statements need not reconstruct the
  degree-zero single functor or the free-rank-one module map. -/
/-- 0E1U: Multiplication by `a` induces the corresponding map on the regular degree-zero object. -/
@[stacks 0E1U "regular degree-zero scalar map"]
noncomputable abbrev singleMap (a : A) :
    single (A := A) ⟶ single (A := A) :=
  ModuleCat.single0Functor.map (ModuleCat.ofHom (LinearMap.mulRight A a))

/-- 0E1U: The regular degree-zero map given by multiplication is scalar multiplication on the object. -/
@[simp, stacks 0E1U "regular degree-zero scalar map"]
theorem singleMap_eq_smul (a : A) :
    singleMap (A := A) a = a • 𝟙 (single (A := A)) := by
  change
    ModuleCat.single0Functor.map
        (ModuleCat.ofHom (LinearMap.mulRight A a)) =
      a • 𝟙 (ModuleCat.single0Functor.obj (ModuleCat.of A A))
  rw [← ModuleCat.single0Functor.map_id, ← Functor.map_smul]
  congr 1
  ext
  simp [LinearMap.mulRight_apply, mul_comm]

section Tensor

variable [MonoidalCategory (DerivedCategory (ModuleCat A))]

end Tensor

section RHom

end RHom

end CategoryTheory.DerivedCategory.InternalHom.RHom.Unit
