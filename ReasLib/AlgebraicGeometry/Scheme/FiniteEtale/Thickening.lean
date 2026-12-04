/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Finite étale covers and thickenings

This module re-exports the category of finite étale covers with its
base-change and finite-colimit constructions, together with the theory of
scheme thickenings. A thickening is a closed immersion surjective on
underlying points. The thickening API also includes finite-order
thickenings, for which the defining ideal sheaf is nilpotent.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
