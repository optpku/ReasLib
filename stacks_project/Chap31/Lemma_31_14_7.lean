/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.RegularSection
import StacksCheckRecall

open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

section LocallyRingedSpace

variable {X : AlgebraicGeometry.LocallyRingedSpace.{u}}
variable (f : X.toRingedSpace.presheaf.obj (op ⊤))

/- Lemma 31.14.7 (1): a global function on a locally ringed space is regular exactly when its
germ is a nonzerodivisor in every stalk. -/

end LocallyRingedSpace

section Scheme

variable {X : AlgebraicGeometry.Scheme.{u}}
variable (f : Γ(X, ⊤))

/- Lemma 31.14.7 (2): a global function on a scheme is regular exactly when its restriction is a
nonzerodivisor on every affine open. -/

/- Lemma 31.14.7 (3): restriction of a global function is a nonzerodivisor on every affine open
exactly when this holds on every member of some affine open cover. -/

end Scheme
