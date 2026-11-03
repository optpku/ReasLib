/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalScheme.Affine
public import ReasLib.AlgebraicGeometry.FormalScheme.Scheme
import StacksCheckRecall

/-!
# Affine EGA formal schemes

An EGA formal scheme is affine when its underlying locally topologically ringed space
is isomorphic to an admissible formal spectrum.
-/

@[expose] public section

universe u

open CategoryTheory Opposite TopologicalSpace Topology AlgebraicGeometry
open scoped Cardinal

namespace AlgebraicGeometry.FormalScheme

/- Remark 87.9.8. Affine EGA formal schemes. -/

end AlgebraicGeometry.FormalScheme
