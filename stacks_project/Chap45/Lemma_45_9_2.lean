/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.WeilCohomology.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u v w x

/- Lemma 45.9.2: for nonempty equidimensional smooth projective objects `X` and `Y`,
pushforward along the second projection sends the Künneth tensor `a ⊗ₜ[F] b` to
`(integral hX a) • b`. The hypotheses record (D0), (D1), and (D3), together with
the Künneth and indexed trace properties in (A) and (B). -/

