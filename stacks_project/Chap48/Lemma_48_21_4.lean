/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.TorAmplitude
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

/- Lemma 48.21.4 (1): for a flat morphism, nontrivial degree-`i` cohomology at
`x` of the compactification model of `f⁺!𝒪_Y` lies in `Set.Icc (-(d : ℤ)) 0` when
the local fibre dimension at `x` is `d`. -/

/- Lemma 48.21.4 (2): if a flat morphism has all local fibre dimensions at most
`d`, then its compactification model has Tor-amplitude in `[-d, 0]` after
restriction to `f⁻¹𝒪_Y`. -/

