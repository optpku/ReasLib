/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Perfect.StrictlyPerfect
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Generation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.TopDegreeBaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor.Amplitude
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.StageComparison
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower.Cone
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.RepresentedHom
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Shift
public import Mathlib.Order.WithBotTop
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability
public import ReasLib.Algebra.Category.ModuleCat.Graded.Colimits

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
