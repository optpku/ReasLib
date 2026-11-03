/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Etale
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Pullback

/-!
# Pullback of étale descent data

Pullback of singleton scheme descent data along a base change preserves the condition that
the unique component is étale.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.DescentData.Etale

variable {X S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.DescentData.Etale
