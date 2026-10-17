import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1e1b63bd74071540a625731a




-- Declarations for this item will be appended below by the statement pipeline.

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → EReal} {x : E}

/- Theorem 3.12 is `source-facing`: its public content is the Chapter 3 identification of the
custom directional derivative with evaluation of the owner Fréchet derivative. The supporting
`bridge/view` step factors first through the owner line-derivative predicate `HasLineDerivAt` for
the real-valued restriction `y ↦ (f y).toReal`; the Fréchet-derivative input is stronger derived
API. The primitive data for the directional-limit statement are therefore the interior
finite-domain hypothesis, the direction `d`, and a line-derivative witness in that direction. -/

-- Proof sketch: a line derivative in direction `d` gives the right-hand real slope limit with
-- value `ℓ`. Converting this limit to `EReal` along `𝓝[>] 0` and using that points sufficiently
-- close to `x` along the ray remain in the finite domain lets us replace `toReal` by the original
-- extended-real values, yielding the chapter directional derivative.
/-  If `x` lies in the interior of the finite domain and the real-valued restriction of `f` has
line derivative `ℓ` at `x` in the direction `d`, then the chapter directional derivative exists
with value `ℓ`. -/

theorem recovered_0
    (hx : x ∈ interior (finite_domain f))
    {d : E} {ℓ : ℝ}
    (hd : HasLineDerivAt ℝ (fun y ↦ (f y).toReal) ℓ x d) :
    has_directional_derivative_at f x d (ℓ : EReal) := by
  first
  | exact _root_.has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt
  | exact _root_.has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt (hx := hx) (d := d) (ℓ := ℓ) (hd := hd)
  | solve | apply _root_.has_directional_derivative_at_of_mem_interior_of_hasLineDerivAt <;> assumption

#print axioms recovered_0

theorem recovered_1
    {g : StrongDual ℝ E}
    (hx : x ∈ interior (finite_domain f))
    (hg : HasFDerivAt (fun y ↦ (f y).toReal) g x) (d : E) :
    directional_derivative f x d = (g d : EReal) := by
  first
  | exact _root_.directional_derivative_eq_of_mem_interior_of_hasFDerivAt
  | exact _root_.directional_derivative_eq_of_mem_interior_of_hasFDerivAt (g := g) (hx := hx) (hg := hg) (d := d)
  | solve | apply _root_.directional_derivative_eq_of_mem_interior_of_hasFDerivAt <;> assumption

#print axioms recovered_1
end



end Recovery_F_1e1b63bd74071540a625731a
