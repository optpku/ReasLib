/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Meromorphic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections

/-!
# Meromorphic sections determined by generic stalk vectors

On an integral scheme, the generic germ determines a global meromorphic section
of a quasicoherent module. Inverting this fixed germ map extends a given vector
in the generic module stalk to a meromorphic section.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsIntegral X]

end AlgebraicGeometry.Scheme
