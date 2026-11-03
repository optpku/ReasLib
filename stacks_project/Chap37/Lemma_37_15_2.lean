/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Locus.BaseChange
public import stacks_project.Chap37.Theorem_37_15_1
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Lemma 37.15.2 (1): relative flatness of a quasi-coherent module at a point is preserved
under pullback in a cartesian square of schemes. -/

/- Lemma 37.15.2 (2): in a cartesian square, relative flatness of a quasi-coherent module
is reflected at a point when the base morphism is flat at its image. -/

/- Lemma 37.15.2 (3): for a finitely presented module over a locally finitely presented
morphism, the open relative-flatness locus commutes with flat base change. -/

end AlgebraicGeometry.Scheme.Modules
