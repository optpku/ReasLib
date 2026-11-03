/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Pushforward
import ReasLib.AlgebraicGeometry.Scheme.OverField
import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
import ReasLib.AlgebraicGeometry.Scheme.Variety
import ReasLib.RingTheory.Catenary.Field
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

section

variable {K : Type u} [Field K]
variable (X Y : SchemeOverField K) [Variety X] [Variety Y]
variable (f : X ⟶ Y) [IsProper f.left]

section

variable (F : X.left.Modules) [F.IsCoherent] (k : ℤ)

/- Lemma 43.6.1 (1): for a proper morphism of varieties, proper pushforward of the
degree-`k` associated cycle of a coherent sheaf agrees with the degree-`k` associated
cycle of its pushforward. -/

end

section

variable (Z : X.left.IdealSheafData) (k : ℤ)

/- Lemma 43.6.1 (2): for a proper morphism of varieties, proper pushforward of the
degree-`k` cycle of a closed subscheme agrees with the degree-`k` associated cycle of
the pushforward of its structure sheaf. -/

end

end
