/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmoothLocal.Characterization
import StacksCheckRecall

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

/- Lemma 74.20.3 (1): a morphism has a smooth-local-on-source-and-target property
if and only if every source point lies under a commutative square with smooth
vertical arrows whose top arrow has the property. -/

/- Lemma 74.20.3 (2): a morphism has a smooth-local-on-source-and-target property
if and only if the property holds on the top arrow of some commutative square
with smooth vertical arrows whose left vertical arrow is surjective. -/

/- Lemma 74.20.3 (3): a morphism has a smooth-local-on-source-and-target property
if and only if the top arrow of every commutative square with smooth right
vertical arrow and smooth comparison into the fibre product has the property. -/

/- Lemma 74.20.3 (4): a morphism has a smooth-local-on-source-and-target property
if and only if the property holds after base change along every member of some
smooth covering of the target. -/

/- Lemma 74.20.3 (5): a morphism has a smooth-local-on-source-and-target property
if and only if every member of some smooth covering of the source has the
property after composition with the morphism. -/

/- Lemma 74.20.3 (6): a morphism has a smooth-local-on-source-and-target property
if and only if, after some smooth covering of the target, each base change
admits a smooth source covering whose composites to the target-cover member have
the property. -/

