/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.VeryAmple

open CategoryTheory
open AlgebraicGeometry
open SheafOfModules.RingedSite

universe u

/- Example 29.38.3: for a commutative quasi-coherent graded algebra with an equipped relative
projective-spectrum realization and compatible twist presentation, generation in degree one
makes the first twist invertible and identifies it with the tautological pullback along the
canonical closed immersion into the projective bundle of the degree-one piece. -/

