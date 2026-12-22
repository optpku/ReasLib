/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Single
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.Algebra.Homology.CochainDGAlgebra.DegreeZero
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
public import ReasLib.Algebra.Homology.CochainDGAlgebra.TensorProduct
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Composition
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite

/-!
# Ordinary Bimodules as Differential Graded Bimodules

An ordinary left-`A`, right-`B` bimodule is a left module over `A ⊗[R] Bᵐᵒᵖ`.  This file
regards it as a differential graded `(A, B)`-bimodule supported in degree zero.  The action of
the DG enveloping algebra is defined explicitly from the ordinary pure-tensor action.  The ground
ring and the algebra/module carriers may live in different universes.
-/

@[expose] public section

noncomputable section

universe u uA uB v

open CategoryTheory Limits ComplexShape HomologicalComplex
open scoped TensorProduct

namespace DifferentialGradedBimodule.DegreeZero

variable {R : Type u} [CommRing R]
variable {A : Type uA} {B : Type uB} [Ring A] [Ring B] [Algebra R A] [Algebra R B]

/-- The underlying `R`-module of an ordinary left-`A`, right-`B` bimodule. -/
abbrev restrictedBimodule (N : ModuleCat.{max uA uB} (A ⊗[R] Bᵐᵒᵖ)) : ModuleCat.{max uA uB} R :=
  (ModuleCat.restrictScalars (algebraMap R (A ⊗[R] Bᵐᵒᵖ))).obj N

/-- The single-term cochain complex underlying an ordinary bimodule. -/
noncomputable abbrev complex (N : ModuleCat.{max uA uB} (A ⊗[R] Bᵐᵒᵖ)) :
    CochainComplex (ModuleCat.{max uA uB} R) ℤ :=
  (single (ModuleCat.{max uA uB} R) (up ℤ) 0).obj (restrictedBimodule N)

/-- The canonical identification of the degree-zero term with the underlying ordinary
bimodule. -/
noncomputable def zeroIso (N : ModuleCat.{max uA uB} (A ⊗[R] Bᵐᵒᵖ)) :
    (complex N).X 0 ≅ restrictedBimodule N :=
  singleObjXSelf (up ℤ) 0 (restrictedBimodule N)

private theorem restricted_smul_assoc
    (N : ModuleCat.{max uA uB} (A ⊗[R] Bᵐᵒᵖ)) (r : R)
    (c : A ⊗[R] Bᵐᵒᵖ) (x : restrictedBimodule N) :
    (r • c) • x = r • (c • x) := by
  change (r • c) • (x : N) =
    (algebraMap R (A ⊗[R] Bᵐᵒᵖ) r) • (c • (x : N))
  rw [Algebra.smul_def, mul_smul]

private theorem restricted_smul_comm
    (N : ModuleCat.{max uA uB} (A ⊗[R] Bᵐᵒᵖ)) (r : R)
    (c : A ⊗[R] Bᵐᵒᵖ) (x : restrictedBimodule N) :
    c • (r • x) = r • (c • x) := by
  change c • ((algebraMap R (A ⊗[R] Bᵐᵒᵖ) r) • (x : N)) =
    (algebraMap R (A ⊗[R] Bᵐᵒᵖ) r) • (c • (x : N))
  rw [← mul_smul, ← mul_smul, Algebra.commutes]

private theorem cast_zero_of_index_eq (M : ℤ → ModuleCat.{v} R)
    {p q : ℤ} (h : p = q) (e : (M p : Type v) = M q) :
    cast e (0 : M p) = (0 : M q) := by
  subst q
  rfl

end DifferentialGradedBimodule.DegreeZero
