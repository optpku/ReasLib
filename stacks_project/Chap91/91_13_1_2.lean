/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.RelativeDiagram
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.RelativeDiagram
import StacksCheckRecall

open CategoryTheory

universe uC2 vC2 uC2p vC2p uB2 vB2 uB2p vB2p uC1 vC1 uC1p vC1p uB1 vB1 uB1p vB1p w

/- 91.13.1.2: the relative diagram over an open cube of ringed topoi whose four
horizontal arrows are first-order thickenings. The kernel modules carry their
canonical exact rows and comparison maps c₁ and c₂. The prescribed map
ν : g⁻¹𝒢₁ ⟶ 𝒢₂ is linear over g⁻¹𝒪₁ and is compatible with the base kernel
comparison after canonical pullback transport. The site presentations are
independent, and the thickened connecting morphism is absent. -/

