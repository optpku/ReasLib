/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Pushforward.Integral
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Realization

/-!
# Imports for Stein factorization

This module re-exports Zariski's Main Theorem in its relative normalization
form, which identifies the quasi-finite locus of a separated finite-type
morphism with an open subscheme of its relative normalization. It also
re-exports the setup for integral pushforwards of structure sheaves and for
constructing relative spectra by gluing.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S S' : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
