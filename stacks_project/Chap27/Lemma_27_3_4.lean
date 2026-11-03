/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.Realization
import StacksCheckRecall

/-!
# Lemma 27.3.4 compatibility entry point

The relative-spectrum realization construction and its equipped uniqueness API
are owned by ReasLib.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

universe u

/- The affine-basis gluing datum for the spectra of the section rings of a
quasi-coherent algebra. -/

/- The reusable predicate records the affine-local spectrum identifications and their
compatibility with restriction. -/

/- An equipped realization records the global scheme, its structural morphism, and
compatible affine-local spectrum identifications. -/

/- Compatible isomorphisms of equipped realizations preserve both the structural
morphism and the chosen affine-local identifications. -/

/- Forgetting the equipped local identifications gives the underlying realization
predicate. -/

/- Every quasi-coherent algebra has an equipped relative-spectrum realization. -/

/- Two equipped realizations have a unique compatible isomorphism. -/

/- Lemma 27.3.4

An equipped relative-spectrum realization exists and is uniquely compatibly
isomorphic to every other equipped realization. -/

/- Forgetting the equipped data yields a scheme over the base with the affine-local
relative-spectrum realization property. -/

/- Every morphism satisfying the reusable relative-spectrum realization predicate is affine. -/

