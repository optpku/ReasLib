/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LinearSystem.Separation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 33.23.1 (1): point and tangent-vector separation by a subspace of global sections of an
invertible module on a proper scheme over an algebraically closed field implies relative very
ampleness. -/

/- Lemma 33.23.1, proof step: separation of closed points implies that the subspace generates the
module. The source proof asserts this without restriction; it requires at least two closed points
(for `X = Spec k` and `V = 0` both hypotheses hold vacuously but `V` does not generate). -/

/- Lemma 33.23.1 (2): for a generating subspace satisfying the separation hypotheses, its
canonical morphism to the projective scheme of that subspace is a closed immersion. Generation is
an explicit premise because of the one-closed-point gap noted above; with at least two closed
points it is supplied by `generates_of_separatesClosedPoints`. -/

