/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.Differential

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Scheme.Hom
  Scheme.Hom.LocalCohomology

universe u

namespace AlgebraicGeometry
namespace Scheme.DeRham.Gysin

variable {Z X S : Scheme.{u}}

end Scheme.DeRham.Gysin
end AlgebraicGeometry

end
