/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSmoothLocal
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

/- Lemma 74.21.3 (1): a morphism has an étale-smooth-local-on-source-and-target
property if and only if every source point lies under a commutative square with
smooth right vertical arrow, étale comparison into the fibre product, and top
arrow of the property. -/

/- Lemma 74.21.3 (2): a morphism has an étale-smooth-local-on-source-and-target
property if and only if the property holds on the top arrow of some commutative
square with smooth right vertical arrow, étale comparison into the fibre
product, and surjective left vertical arrow. -/

/- Lemma 74.21.3 (3): a morphism has an étale-smooth-local-on-source-and-target
property if and only if the top arrow of every commutative square with smooth
right vertical arrow and étale comparison into the fibre product has the
property. -/

/- Lemma 74.21.3 (4): a morphism has an étale-smooth-local-on-source-and-target
property if and only if the property holds after base change along every member
of some smooth covering of the target. -/

/- Lemma 74.21.3 (5): a morphism has an étale-smooth-local-on-source-and-target
property if and only if every member of some étale covering of the source has
the property after composition with the morphism. -/

/- Lemma 74.21.3 (6): a morphism has an étale-smooth-local-on-source-and-target
property if and only if, after some smooth covering of the target, each base
change admits an étale source covering whose composites to the target-cover
member have the property. -/

