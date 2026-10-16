import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example2_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b0ac28a23caccb176c69bb71





-- Declarations for this item will be appended below by the statement pipeline.

universe u

variable {E : Type u}

/-
Example 2.1: this item is a canonical recall of the chapter owners for indicator functions,
their effective domains, real epigraphs, and proper extended-real-valued functions. -/
recall extendedIndicator

/- The finite-value locus is the canonical owner `effective_domain`, and the textbook identity
`dom(δ_C) = C` is already recorded by `effective_domain_extendedIndicator`. -/
recall effective_domain
recall effective_domain_extendedIndicator
recall mem_effective_domain_extendedIndicator

/- The real-epigraph owner for extended-real-valued functions is the chapter declaration
`realEpigraph`. -/
recall realEpigraph
recall mem_realEpigraph

-- Proof sketch: unfold the displayed real-epigraph set and `effective_domain`; if `f x ≤ y` with
-- `y : ℝ`, then
-- `(y : EReal) < ⊤`, so transitivity gives `f x < ⊤`.
/-  A point in the real epigraph projects to a point in the effective domain. -/

theorem recovered_0 {f : E → EReal} {x : E} {y : ℝ}
    (h : (x, y) ∈ realEpigraph f) : x ∈ effective_domain f := by
  first
  | exact _root_.mem_effective_domain_of_mem_realEpigraph
  | exact _root_.mem_effective_domain_of_mem_realEpigraph (f := f) (x := x) (y := y) (h := h)
  | solve | apply _root_.mem_effective_domain_of_mem_realEpigraph <;> assumption

#print axioms recovered_0



end Recovery_F_b0ac28a23caccb176c69bb71
