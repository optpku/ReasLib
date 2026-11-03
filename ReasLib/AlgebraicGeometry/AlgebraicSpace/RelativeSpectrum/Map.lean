/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Basic

/-!
# Contravariant maps of relative spectra

A morphism of quasi-coherent algebras over a fixed algebraic space induces a map of
relative spectra in the opposite direction. On a scheme point it leaves the base map
unchanged and precomposes the descended algebra map. This is the morphism part of the
affine/algebra correspondence of Stacks, Tag 081V.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
