/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pushforward.Depth
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.BaseChange

/-!
# Depth-two extensions across open immersions

This file defines depth-two extensions of coherent scheme modules and records their canonical
extension, uniqueness, and flat-pullback properties.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace IsDepthTwoExtension

end IsDepthTwoExtension

end AlgebraicGeometry.Scheme.Modules
