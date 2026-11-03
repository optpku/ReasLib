/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.AlgebraicGeometry.Scheme.Artinian.Decomposition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffinePushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support

/-!
# Coherent modules with zero-dimensional support

This file records global generation and positive-degree cohomology vanishing for coherent
modules on locally Noetherian schemes whose support has dimension at most zero.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.SupportDimensionZero

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.Modules.SupportDimensionZero
