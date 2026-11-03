/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.CotangentMap
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.DottedArrowMap
import Mathlib.Tactic.CrossRefAttribute
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open scoped DualNumber

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

/- Exercise 111.35.10 (1): a morphism `f : X ⟶ Y` of schemes over `S`, at a
point `x` with `y = f x`, induces a natural linear map `df : T_{X/S,x} ⟶
T_{Y/S,y}` whenever `κ(y) → κ(x)` is bijective. -/

/- Exercise 111.35.10 (2): if in addition `κ(x) = κ(s)`, the tangent map
matches the dual of the fibre-cotangent map of local rings from Exercise
111.35.2 after the inverse residue-field transport. -/

/- The tangent map is also characterized by its action on dotted dual-number arrows. -/

end AlgebraicGeometry.Scheme.Hom
