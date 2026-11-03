/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FlatQuasiFinite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.FlatQuasiFiniteCovariance
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.ModuleDerived.FlatQuasiFinite
open AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.FlatQuasiFiniteCovariance

universe u

/- Remark 48.32.9: covariance of compactly supported cohomology along a flat quasi-finite morphism. -/

