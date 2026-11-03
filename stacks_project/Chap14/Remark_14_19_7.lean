/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Extension.UniversalProperty
import StacksCheckRecall

@[expose] public section

/-!
@stack 0188

# Remark 14.19.7 compatibility facade

The universal face and degeneracy maps are owned by
`SimplicialObject.Truncated.matching.FaceFamily`; an actual one-step extension only supplies the
bridge identifying its transported structure maps with those canonical maps.
-/

open CategoryTheory
open CategoryTheory.SimplicialObject
open Opposite
open SimplexCategory
open scoped Simplicial SimplexCategory.Truncated

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {n : ℕ} (U : SimplicialObject.Truncated C n) (U_succ T : C)

variable (i : Fin (n + 2)) (j : Fin (n + 1))
variable (g : T ⟶ U_succ)
variable (f : T ⟶ U.obj (op (⦋n⦌ₙ : SimplexCategory.Truncated n)))

/- Remark 14.19.7 (1): on `T`-valued points, the universal faces are the coordinates of
the universal matching family represented by `U_succ`. -/

/- Remark 14.19.7 (2): a universal degeneracy is the morphism represented by the canonical
matching family induced by the corresponding degeneracy. -/

/- Remark 14.19.7 (3): its `i`-th face coordinate is the composite indexed by
`SimplexCategory.δ i ≫ SimplexCategory.σ j`. -/

/- Remark 14.19.7 (4): in degree zero the two face coordinates both recover `f`. -/

/- An actual extension face is its represented universal face. -/

/- An actual extension degeneracy is its represented universal degeneracy. -/

end CategoryTheory
