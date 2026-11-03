/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FppfEtale.InverseImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fppf and étale sheaf comparison for algebraic spaces

The canonical comparison units identify small étale sheaves with their fppf
pullbacks after direct image. Abelian small étale sheaves have fppf pullbacks
with vanishing positive-degree higher comparison direct images.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FppfEtale

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.FppfEtale

end

end
