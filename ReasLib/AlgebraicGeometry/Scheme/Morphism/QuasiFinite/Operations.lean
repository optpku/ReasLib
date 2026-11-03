/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite

/-!
# Operations on quasi-finite scheme morphisms

The basic owner is split from its composition and base-change closure API so users can import the
smallest layer matching their argument.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

end Scheme.Hom
end AlgebraicGeometry
