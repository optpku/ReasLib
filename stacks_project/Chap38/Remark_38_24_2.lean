/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Flattening.Local
public import stacks_project.Chap38.«38_20_13_1_FlatFunctor»
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme.Modules.Flattening

/- Remark 38.24.2 (1): over a henselian local affine base, the locus corepresenting
flatness of `ℱ` at the points of a pointed fibre mapping to `x` is a closed subscheme. -/

/- Remark 38.24.2 (2): if `f` and the stalk `ℱₓ` are finitely presented at `x`, the
closed flattening subscheme may be chosen finitely presented over the base. -/

end Scheme.Modules.Flattening
end AlgebraicGeometry
