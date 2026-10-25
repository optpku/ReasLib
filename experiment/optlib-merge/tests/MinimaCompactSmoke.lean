import ReasLib
open Set

example {E F : Type*} [TopologicalSpace E] [LinearOrder F]
    {f:E→F} (hf:LowerSemicontinuous f) {r:F}
    (hne:(f ⁻¹' Iic r).Nonempty) (hc:IsCompact (f ⁻¹' Iic r)) :
    {x|IsMinOn f univ x}.Nonempty ∧ IsCompact {x|IsMinOn f univ x} :=
  hf.nonempty_isCompact_isMinOn_of_isCompact_sublevel hne hc

example {E : Type*} [TopologicalSpace E] {f:E→ℝ}
    (hf:LowerSemicontinuous f) {r:ℝ} (hne:(f ⁻¹' Iic r).Nonempty)
    (hc:IsCompact (f ⁻¹' Iic r)) : ∃x,IsMinOn f univ x :=
  (hf.nonempty_isCompact_isMinOn_of_isCompact_sublevel hne hc).1

example {E : Type*} [TopologicalSpace E] {f:E→ℝ}
    (hf:LowerSemicontinuous f) {r:ℝ} (hne:(f ⁻¹' Iic r).Nonempty)
    (hc:IsCompact (f ⁻¹' Iic r)) : IsCompact {x|IsMinOn f univ x} :=
  (hf.nonempty_isCompact_isMinOn_of_isCompact_sublevel hne hc).2

example {E : Type*} [TopologicalSpace E] {f:E→ℕ}
    (hf:LowerSemicontinuous f) {r:ℕ} (hne:(f ⁻¹' Iic r).Nonempty)
    (hc:IsCompact (f ⁻¹' Iic r)) : {x|IsMinOn f univ x}.Nonempty :=
  (hf.nonempty_isCompact_isMinOn_of_isCompact_sublevel hne hc).1
