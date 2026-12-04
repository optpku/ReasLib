/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.DualizingModule
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Dimension.Zero
public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.AffineComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Graded.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ExceptionalInverseImage

/-!
# Tools for dualizing modules of proper schemes

This module brings together normalized dualizing complexes, support and
depth for scheme modules, and the derived pushforward on complexes with
quasi-coherent cohomology. In proper duality, the right adjoint to this
pushforward sends the structure sheaf of the base to the dualizing complex.
The local graded tensor instances supply the associativity and
four-factor extensionality needed for the derived tensor structures.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- The canonical `ModuleCat` graded tensor instance is mathematically available, but unfolding
  `TensorDescends` at each theorem binder can make typeclass search revisit its full dependent
  target.  Giving this existing instance a local named route keeps the same genuine tensor
  dependency while making elaboration deterministic. -/
local instance moduleCatHasGoodTensorTensor₂₃ {R : Type u} [CommRing R]
    (G₁ G₂ G₃ : GradedObject ℤ (ModuleCat R)) :
    GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃ :=
  ModuleCat.gradedHasGoodTensorRight G₁ G₂ G₃

local instance moduleCatHasGoodTensor₁₂Tensor {R : Type u} [CommRing R]
    (G₁ G₂ G₃ : GradedObject ℤ (ModuleCat R)) :
    GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃ :=
  ModuleCat.gradedHasGoodTensorLeft G₁ G₂ G₃

local instance moduleCatHasTensor₄ObjExt {R : Type u} [CommRing R]
    (G₁ G₂ G₃ G₄ : GradedObject ℤ (ModuleCat R)) :
    GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄ :=
  ModuleCat.gradedHasTensorFourExt G₁ G₂ G₃ G₄

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-!
The proper-local statements below are formulated for the derived quasicoherent right adjoint.
The all-module `ExceptionalInverseImage` API is deliberately not used: Brown representability
there produces an ambient right adjoint and does not preserve quasicoherence.  The proofs are
therefore retained as explicit geometric Prop debts while their data and tensor structures are
fully exposed in the statements.
-/

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.ExceptionalInverseImage

end AlgebraicGeometry.Scheme.ExceptionalInverseImage
