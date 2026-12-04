/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Kernel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.IntersectionMultiplicity
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Multiplicity
public import ReasLib.RingTheory.Ideal.HilbertSamuel.TorMultiplicity

/-!
# Local intersection multiplicities and Hilbert–Samuel multiplicities

This module re-exports the Tor-length definition of local intersection multiplicity for
closed subschemes of a regular scheme. It also exposes the Hilbert–Samuel multiplicity of
an ideal on a module, computed from the normalized leading coefficient of the
Hilbert–Samuel polynomial, and the comparison of Hilbert–Samuel multiplicity with
colength for parameter ideals.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k : Type u} [Field k] (X : SchemeOverField k) [Variety X]
  [Scheme.Regular X.left] (V W : X.left.IdealSheafData)
  [IsIntegral V.subscheme] [IsIntegral W.subscheme]

end AlgebraicGeometry.Scheme.IdealSheafData
