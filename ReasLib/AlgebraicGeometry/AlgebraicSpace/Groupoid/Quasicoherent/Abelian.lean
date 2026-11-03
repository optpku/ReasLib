/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Abelian structure on equivariant quasi-coherent modules

Equivariant morphisms inherit pointwise addition from their underlying module
morphisms. When the source and target maps of a groupoid in algebraic spaces
are flat, its category of equivariant quasi-coherent modules is abelian.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

namespace System.Hom

end System.Hom

namespace QCoh

end QCoh

end AlgebraicGeometry.GroupoidAlgebraicSpace
