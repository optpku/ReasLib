/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Polynomial.ArtinSchreier
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.AffineLine
public import stacks_project.Chap59.Lemma_59_83_2

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme

universe u

/- Remark 59.83.3 (Invariance under extension of algebraically closed ground field)
The Artin–Schreier cokernel computes the first étale cohomology of the affine line. -/

/- Remark 59.83.3 (Invariance under extension of algebraically closed ground field)
Polynomials supported in degrees not divisible by p give unique representatives.
If the field is not algebraically closed, additional constant representatives are needed. -/

/- Remark 59.83.3 (Invariance under extension of algebraically closed ground field)
Cohomology need not be invariant under algebraically closed ground-field extension.
By Lemma 59.83.2, this phenomenon is special to p-power torsion in characteristic p;
it does not occur for torsion prime to the characteristic. -/

/- Remark 59.83.3 (Invariance under extension of algebraically closed ground field)
The induced map of fundamental groups need not be an isomorphism, so the étale
homotopy type of the affine line depends on the algebraically closed ground field. -/

