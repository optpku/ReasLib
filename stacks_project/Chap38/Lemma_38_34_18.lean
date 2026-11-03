/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Presentation
import ReasLib.CategoryTheory.Sites.Over.ToposWithPullbacks
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped MorphismOfTopoiIn

universe u v

/- Lemma 38.34.18 (1): postcomposition from the big h slice over `T` to the
big h slice over `S` is cocontinuous. -/

/- Lemma 38.34.18 (2): postcomposition is left adjoint to pullback. -/

/- Lemma 38.34.18 (3): pullback between the big h slices is continuous. -/

/- Lemma 38.34.18 (4): the adjoint slice functors induce the canonical
morphism of topoi from the big h topos over `T` to that over `S`. -/

/- Lemma 38.34.18 (5): the inverse image of the induced morphism of topoi is
the sheaf functor obtained from postcomposition. -/

/- Lemma 38.34.18 (6): the cocontinuous and continuous-pullback
presentations of direct image induce the same morphism of topoi. -/

section

/- Lemma 38.34.18 (7): inverse image is computed by evaluating on the
postcomposed slice object `U/S`. -/

end

section

/- Lemma 38.34.18 (8): direct image is computed by evaluating on the
pullback slice object `U ×_S T/T`. -/

end

/- Lemma 38.34.18 (9): lower shriek is left adjoint to the inverse image of
the induced morphism of topoi. -/

/- Lemma 38.34.18 (10): lower shriek preserves fibre products. -/

/- Lemma 38.34.18 (11): lower shriek preserves equalizers. -/

