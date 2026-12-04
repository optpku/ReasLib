/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Thickenings and conormal base change

This module re-exports scheme thickenings and the base change theory of conormal sheaves
for scheme immersions. The conormal comparison for a cartesian square is an epimorphism
and becomes an isomorphism under flat base change.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.IsFirstOrderThickening

open Scheme.Hom

end AlgebraicGeometry.IsFirstOrderThickening
