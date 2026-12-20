/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The morphism from an intersection of opens to their product
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Opens

variable {X : Scheme.{u}}

/-- The canonical morphism from an intersection of two open subschemes to their product,
pairing the two restriction morphisms; this is the data owner used in Lemma 26.21.16. -/
@[stacks 01KW]
noncomputable def interToProduct (U V : X.Opens) :
    (U ⊓ V).toScheme ⟶ U.toScheme ⨯ V.toScheme :=
  prod.lift
    (Scheme.Hom.resLE (𝟙 X) U (U ⊓ V) inf_le_left)
    (Scheme.Hom.resLE (𝟙 X) V (U ⊓ V) inf_le_right)

end AlgebraicGeometry.Scheme.Opens
