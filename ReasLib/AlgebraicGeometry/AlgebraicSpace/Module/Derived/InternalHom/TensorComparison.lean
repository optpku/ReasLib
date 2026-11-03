/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed

/-!
# Tensor/internal-Hom comparison on algebraic spaces

The canonical derived comparison morphism
`K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)` is an isomorphism for objects of
`D_QCoh(𝒪_X)` when `M` is perfect, when `K` is perfect, or when `M` is
pseudo-coherent, `L` is bounded below, and `K` has finite Tor dimension.
An explicit fixed-right derived tensor model identifies the ambient tensor with the
left-derived structure-ring tensor.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalClosed
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived.InternalHom.TensorLeft

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived.InternalHom.TensorLeft
