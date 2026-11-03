/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.VectorFields
public import stacks_project.Chap53.Lemma_53_26_1_Derivation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

/- Lemma 53.26.1 (1): every derivation of `𝒪_X` over `k` is zero when the smooth,
proper, connected curve `X` has genus at least two. -/

/- Lemma 53.26.1 (2): a nonzero derivation of `𝒪_X` over `k` fixes no closed point
when the smooth, proper, connected curve `X` has genus one. -/

/- Lemma 53.26.1 (3): a nonzero derivation of `𝒪_X` over `k` fixes at most two
closed points when the smooth, proper, connected curve `X` has genus zero. -/

end AlgebraicGeometry.Curve
