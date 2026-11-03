/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.ModuleExtension
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.RingHom.Perfect.Basic
public import ReasLib.RingTheory.RingHom.PseudoCoherent.BaseChange

/-!
# Flat base change of perfect ring maps

Finite Tor dimension and perfectness of commutative ring maps are preserved by tensor-product
base change along a flat algebra.
-/

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right

universe u

namespace RingHom.HasFiniteTorDimension

end RingHom.HasFiniteTorDimension

namespace RingHom.IsPerfectRingMap

end RingHom.IsPerfectRingMap
