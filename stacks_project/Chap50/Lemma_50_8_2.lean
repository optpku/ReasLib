/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Kunneth.Derived
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry.Scheme.Hom
open DerivedCategory.DerivedTensor RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham
namespace Kunneth

variable {A : CommRingCat.{u}} {X Y : Scheme.{u}}
variable (a : X ⟶ Spec A) (b : Y ⟶ Spec A)

variable [Smooth a] [Smooth b] [CompactSpace X] [CompactSpace Y]
variable [IsAffineHom (prod.lift (𝟙 X) (𝟙 X))]
variable [IsAffineHom (prod.lift (𝟙 Y) (𝟙 Y))]

/- Lemma 50.8.2: for smooth quasi-compact schemes with affine diagonal over Spec A, the
canonical map from the derived tensor of their derived de Rham global sections to the derived
de Rham global sections of their fiber product is an isomorphism in D(A). -/

end Kunneth
end AlgebraicGeometry.Scheme.DeRham
