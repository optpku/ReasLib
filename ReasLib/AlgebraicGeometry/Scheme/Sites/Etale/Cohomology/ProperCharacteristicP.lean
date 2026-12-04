/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Constant
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Constant étale coefficients for proper schemes in characteristic p

This module collects small étale cohomology with constant `ZMod n` coefficients
and base change of schemes along field extensions. It also re-exports
properness, field characteristic, and algebraic closedness for the setting of
proper schemes over algebraically closed fields of positive characteristic.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.Small

end AlgebraicGeometry.Scheme.Etale.Small
