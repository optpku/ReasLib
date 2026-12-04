/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.LocallyProjective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent

/-!
# Cohomology and locally projective scheme modules

This module collects cohomology on open subsets of schemes, the tensor product and internal Hom
of module sheaves, and the quasi-coherent subcategory. It also exports local projectivity,
defined by projectivity of the module of sections over every affine open.
-/

@[expose] public section

open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
namespace Scheme.Modules
namespace IsLocallyProjective

end IsLocallyProjective
end Scheme.Modules
end AlgebraicGeometry
