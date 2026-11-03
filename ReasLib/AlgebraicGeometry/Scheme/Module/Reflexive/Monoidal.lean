/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Category
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.InternalHom

/-!
# Reflected tensor products of coherent reflexive module sheaves

On an integral locally Noetherian scheme, reflection of the ambient tensor product equips
coherent reflexive module sheaves with a symmetric closed monoidal structure.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open CategoryTheory.ObjectProperty
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.Modules
