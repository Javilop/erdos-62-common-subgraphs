module
public import Signatures

public section
noncomputable section
namespace Audit
open Finset Tagged

/-- K = 1 + m times the number of small subsets of the tag palette. -/
theorem finite {V : Type} [Fintype V] {m q : ℕ} (size : q = m * (m-1) + 1)
    (E : V → V → Prop) [DecidableRel E] (r : V → ℕ)
    (asc : ∀ w v, E w v → r w < r v)
    (b : (V → Fin q) → V → Fin m)
    (blocks : ∀ t u v, (∀ w, r w ≤ r v → t w = u w) → b t v = b u v)
    (high : ∀ T : Finset (Fin m × Finset (Fin q)),
      T.card ≤ m * ∑ i ∈ range m, q.choose i →
      ∀ f : V → Fin m × Finset (Fin q), (∀ v, f v ∈ T) → ∃ w v, E w v ∧ f w = f v) :
    ∃ t v, m ≤ ((univ.filter fun w ↦ E w v ∧ b t w = b t v).image t).card :=
  obstruction E b r asc (by omega) blocks high

/-- After the two type tests, a matching tag determines the target. -/
theorem identify {X : Type} [LinearOrder X] {u x : X} {r W : ℕ}
    (lo : x < u ∨ (x = u ∧ 2 * (W : ℤ) - 1 ≤ 2 * (r : ℤ)))
    (hi : u < x ∨ (u = x ∧ 2 * (r : ℤ) ≤ 2 * (W : ℤ) + 1)) :
    u = x ∧ r = W :=
  Pin.unique lo hi

theorem before {P k j r W : ℕ} (lt : j < k) (hw : W ≤ P) :
    2 * (W : ℤ) - 1 < Pin.lower P k j r ∧ Pin.upper k j r < 2 * (W : ℤ) + 1 ∧
    0 < Pin.lower P k j r ∧ Pin.upper k j r < 2 * (P : ℤ) + 2 :=
  Pin.earlier lt hw

end Audit

#print axioms Tagged.fresh
#print axioms Tagged.palette_bound
#print axioms Tagged.in_palette
#print axioms Tagged.select
#print axioms Tagged.seen_mem
#print axioms Tagged.seen_earlier
#print axioms Tagged.signature
#print axioms Tagged.obstruction
#print axioms Pin.earlier
#print axioms Pin.inactive
#print axioms Pin.unique
#print axioms Pin.own
#print axioms Audit.finite
#print axioms Audit.identify
#print axioms Audit.before
