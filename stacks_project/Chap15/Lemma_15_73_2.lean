/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Duality.ModuleCat
import StacksCheckRecall

/-!
# Dualizable complexes of modules

The source statement is recalled here in the commutative-ring setting used by the module-valued
monoidal API.  The reusable owner keeps an exact pairing explicit, avoiding a temporary instance,
and exposes the boundedness, finite-projectivity, degreewise duality, signed differential, and
converse construction as separate declarations.

@stack 0FNK
-/

@[expose] public section

/- Lemma 15.73.2 (1): the first complex in an exact pairing of module complexes is bounded. -/

/- Lemma 15.73.2 (2): the second complex in an exact pairing of module complexes is bounded. -/

/- Lemma 15.73.2 (3): every term of the first complex is finite projective. -/

/- Lemma 15.73.2 (4): every term of the second complex is finite projective. -/

/- Lemma 15.73.2 (5): opposite homogeneous degrees inherit an exact pairing. -/

/- Lemma 15.73.2 (6): the second complex is identified degreewise with the linear dual of the
first. -/

/- Lemma 15.73.2 (7): under the degreewise identifications, the second differential is the
signed transpose of the first differential. -/

/- Lemma 15.73.2 (8): a bounded complex of finite-projective modules has its canonical dual as
an exact pairing. -/

