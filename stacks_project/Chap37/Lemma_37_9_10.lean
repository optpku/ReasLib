/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Perturbation.Etale
import StacksCheckRecall

open CategoryTheory
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

/- Lemma 37.9.10: perturbing the two horizontal morphisms in a commutative diagram of
first-order thickenings by maps related through the canonical étale differential and
conormal comparisons preserves the primed commutative square.
-/
