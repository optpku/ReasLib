/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.StrictTransform
import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.OpenImmersion

/-!
# Proper extension of compactifications

This module re-exports compactifications with a fixed interior, scheme blowups, and
finite type morphisms. These imports provide the language for comparing proper
ambient schemes that contain the same open subscheme.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Compactification

end AlgebraicGeometry.Scheme.Compactification
