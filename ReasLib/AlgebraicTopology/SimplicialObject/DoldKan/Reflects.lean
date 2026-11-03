/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.DoldKan.LowerFace
public import ReasLib.Algebra.Homology.HomologicalComplex.MonoEpi
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 017W

# Degreewise properties reflected by normalized Moore complexes

The normalized Moore functors are equivalences, so ReasLib's generic
`Functor.mono_of_mono_map_f`, `Functor.epi_of_epi_map_f`, and
`Functor.isIso_of_isIso_map_f` own reflection from componentwise properties of any
homological-complex-valued functor. This leaf adds only the chapter-facing lower-face bridge.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

universe u v

namespace CategoryTheory.Abelian.DoldKan.N

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : SimplicialObject A}

namespace lowerFace.app

end lowerFace.app
end CategoryTheory.Abelian.DoldKan.N
