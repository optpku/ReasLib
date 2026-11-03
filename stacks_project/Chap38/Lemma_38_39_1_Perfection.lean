/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Colimit.VectorBundle

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.FrobeniusColimit

#check (vectorBundles : Scheme.{u} → Cat.{u + 1, u + 1})

end AlgebraicGeometry.Scheme.FrobeniusColimit
