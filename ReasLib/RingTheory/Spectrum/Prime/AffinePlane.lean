/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.JacobsonSpace

/-!
# Background for the affine plane

This module re-exports polynomial algebra, finite tuple notation, and Hilbert's
Nullstellensatz for multivariate polynomials. It also exposes the Zariski topology
on prime spectra and the theory of Jacobson spaces, where closed points are dense
in every closed subspace.
-/

@[expose] public section

universe u

noncomputable section

open PrimeSpectrum

namespace MvPolynomial.AffinePlane

end MvPolynomial.AffinePlane
