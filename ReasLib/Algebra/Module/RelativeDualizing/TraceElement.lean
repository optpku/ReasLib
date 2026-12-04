/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.Projective
public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange
public import ReasLib.Algebra.Module.RelativeDualizing.Product
public import ReasLib.Algebra.Module.RelativeDualizing.Localization
public import ReasLib.RingTheory.QuasiFinite.BaseChange

/-!
# Imports for relative dualizing trace elements

This module re-exports the trace and determinant setup for finite projective
modules. It also collects the relative dualizing algebra maps for base change
and localization, the componentwise algebra structures on products, and the
quasi-finiteness imports for scalar extension.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry
open Algebra.FiniteType.QuasiFinite Localization.Away.Relative
open scoped Algebra.DualModule Algebra.Product TensorProduct TensorProduct.Right

universe u

namespace Algebra.RelativeDualizingModule.TraceElement

end Algebra.RelativeDualizingModule.TraceElement

namespace Algebra.RelativeDualizingModule

end Algebra.RelativeDualizingModule

end
