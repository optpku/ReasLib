/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.TorIndependent
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.Flatness.Tor
public import ReasLib.RingTheory.RingHom.PseudoCoherent.Basic

/-!
# Flat base change of pseudo-coherent ring maps

Pseudo-coherence of commutative ring maps is preserved by tensor-product base change along a
flat algebra.
-/

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right

universe u

namespace RingHom.IsPseudoCoherentRingMap

end RingHom.IsPseudoCoherentRingMap
