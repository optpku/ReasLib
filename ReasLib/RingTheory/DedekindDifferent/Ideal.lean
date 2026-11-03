/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.TraceElement
public import ReasLib.RingTheory.DedekindDifferent.Comparison

@[expose] public section

noncomputable section

open scoped Algebra.TensorProduct.Right TensorProduct

universe u

namespace Algebra.RelativeDualizingModule

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [IsNoetherianRing A] [IsNoetherianRing B]
variable [Module.Finite A B] [Module.Flat A B]

end Algebra.RelativeDualizingModule
