/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.EtaleCovariance
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.ModuleDerived.Etale
open AlgebraicGeometry.Scheme.ModuleDerived.CompactSupport.EtaleCovariance

universe u

/- Remark 48.32.8: étale covariance of compactly supported cohomology. -/

