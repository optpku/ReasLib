/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Quasi-finite scheme morphisms

This module re-exports the theory of quasi-finite scheme morphisms, which combines finite type
with local quasi-finiteness. It also exposes the pointwise finite-type quasi-finiteness condition
and its characterization on affine neighborhoods.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

end Scheme.Hom
end AlgebraicGeometry
