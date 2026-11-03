/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Affine
import ReasLib.AlgebraicGeometry.PuncturedSpectrum.LocalCohomology

universe u v

/- Remark 31.16.3 (1): an affine punctured spectrum gives a finitely generated ideal whose
radical is the maximal ideal. -/

/- Remark 31.16.3 (2): a principal ideal whose radical is the maximal ideal gives an affine
punctured spectrum. -/

/- Remark 31.16.3 (3): after quotienting by a nonzerodivisor in the maximal ideal, degree-zero
local cohomology supported on the chosen finitely generated ideal does not vanish. -/

/- Remark 31.16.3 (4): the local-cohomology obstruction persists over a local homomorphism
with the prescribed radical condition, using the extension of the chosen ideal as support. -/

/- Remark 31.16.3 (5): an affine punctured spectrum rules out regular sequences of length two
in the local ring. -/

/- Remark 31.16.3 (6): the same regular-pair obstruction holds in a local target with the
prescribed radical condition. -/

