module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

/- The online obstruction in the tagged-history construction. A response to a
   full tag vector is causal in blocks. A proper colouring of the forest graph
   gives such a response by recording its colours down the realized branch. -/
@[expose] public section
noncomputable section
namespace Tagged
open Finset
variable {V : Type} {m q : ℕ}

theorem fresh (D : Fin m → Finset (Fin q)) (budget : m * (m-1) < q) :
    ∃ t : Fin q, ∀ c, (D c).card < m → t ∉ D c := by
  let B (c : Fin m) : Finset (Fin q) := if (D c).card < m then D c else ∅
  have count : (univ.biUnion B).card < (univ : Finset (Fin q)).card := by
    calc
      _ ≤ ∑ c, (B c).card := card_biUnion_le
      _ ≤ ∑ _ : Fin m, (m-1) := by
        apply sum_le_sum
        intro c _
        unfold B
        split
        · omega
        · simp
      _ = m * (m-1) := by simp
      _ < _ := by simpa using budget
  obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card count
  refine ⟨t, fun c hc h ↦ ht (mem_biUnion.mpr ⟨c, mem_univ c, ?_⟩)⟩
  simpa [B, hc] using h

def palette (m q : ℕ) : Finset (Fin m × Finset (Fin q)) :=
  univ ×ˢ ((range m).biUnion fun i ↦ powersetCard i univ)

theorem palette_bound : (palette m q).card ≤ m * ∑ i ∈ range m, q.choose i := by
  rw [palette, card_product, card_univ, Fintype.card_fin]
  apply Nat.mul_le_mul_left
  refine le_trans card_biUnion_le ?_
  simp only [card_powersetCard, card_univ, Fintype.card_fin, le_refl]

theorem in_palette (c : Fin m) (D : Finset (Fin q)) (h : D.card < m) :
    (c, D) ∈ palette m q :=
  mem_product.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨D.card, mem_range.mpr h,
    mem_powersetCard.mpr ⟨subset_univ D, rfl⟩⟩⟩

def Causal (rank : V → ℕ) (b : (V → Fin q) → V → Fin m) : Prop :=
  ∀ t u v, (∀ w, rank w ≤ rank v → t w = u w) → b t v = b u v

/-- Only the tags in earlier blocks contribute to D. -/
def Earlier (rank : V → ℕ) (D : (V → Fin q) → V → Fin m → Finset (Fin q)) : Prop :=
  ∀ t u v, (∀ w, rank w < rank v → t w = u w) → D t v = D u v

theorem select (rank : V → ℕ) (D : (V → Fin q) → V → Fin m → Finset (Fin q))
    (budget : m * (m-1) < q) (dep : Earlier rank D) (n : ℕ) :
    ∃ t : V → Fin q, ∀ v, rank v < n → ∀ c, (D t v c).card < m → t v ∉ D t v c := by
  induction n with
  | zero =>
    exact ⟨fun _ ↦ ⟨0, by omega⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    choose z hz using fun v ↦ fresh (D t v) budget
    let u : V → Fin q := fun v ↦ if rank v = n then z v else t v
    refine ⟨u, ?_⟩
    intro v hv
    have e : D u v = D t v :=
      dep u t v fun w hw ↦ ite_eq_right (by omega : rank w ≠ n)
    rw [e]
    by_cases h : rank v = n
    · simpa only [u, ite_eq_left h] using hz v
    · simpa only [u, ite_eq_right h] using ht v (by omega)

variable [Fintype V] (E : V → V → Prop) [DecidableRel E]
variable (b : (V → Fin q) → V → Fin m)

def seen (t : V → Fin q) (v : V) (c : Fin m) : Finset (Fin q) :=
  (univ.filter fun w ↦ E w v ∧ b t w = c).image t

theorem seen_mem (t : V → Fin q) (v : V) (c : Fin m) (a : Fin q) :
    a ∈ seen E b t v c ↔ ∃ w, E w v ∧ b t w = c ∧ t w = a := by
  simp [seen, and_assoc]

theorem seen_earlier (rank : V → ℕ) (asc : ∀ w v, E w v → rank w < rank v)
    (causal : Causal rank b) : Earlier rank (seen E b) := by
  intro t u v eq
  have aux : ∀ w, E w v → (b t w = b u w ∧ t w = u w) := by
    intro w he
    have lt := asc w v he
    exact ⟨causal _ _ _ fun y hy ↦ eq y (hy.trans_lt lt), eq w lt⟩
  funext c
  ext a
  rw [seen_mem, seen_mem]
  apply exists_congr
  intro w
  exact and_congr_right fun he ↦ by rw [(aux w he).1, (aux w he).2]

theorem signature (rank : V → ℕ) (asc : ∀ w v, E w v → rank w < rank v)
    (budget : m * (m-1) < q) (causal : Causal rank b)
    (scarce : ∀ t v, (seen E b t v (b t v)).card < m) :
    ∃ f : V → Fin m × Finset (Fin q),
      (∀ v, f v ∈ palette m q) ∧ (∀ w v, E w v → f w ≠ f v) := by
  obtain ⟨t, ht⟩ := select rank (seen E b) budget (seen_earlier E b rank asc causal)
    (univ.sup rank + 1)
  let f (v : V) := (b t v, seen E b t v (b t v))
  refine ⟨f, fun v ↦ in_palette _ _ (scarce t v), ?_⟩
  intro w v edge eq
  have ec : b t w = b t v := congrArg Prod.fst eq
  have es : seen E b t w (b t w) = seen E b t v (b t v) := congrArg Prod.snd eq
  apply ht w (Nat.lt_succ_of_le (le_sup (mem_univ w))) _ (scarce t w)
  rw [es]
  exact (seen_mem E b t v (b t v) (t w)).mpr ⟨w, edge, ec, rfl⟩

/-- A high chromatic template forces some vertex to see at least m
    distinct earlier tags in its own colour on a realized branch. -/
theorem obstruction (rank : V → ℕ) (asc : ∀ w v, E w v → rank w < rank v)
    (budget : m * (m-1) < q) (causal : Causal rank b)
    (high : ∀ (T : Finset (Fin m × Finset (Fin q))), T.card ≤ m * ∑ i ∈ range m, q.choose i →
      ∀ f : V → Fin m × Finset (Fin q), (∀ v, f v ∈ T) → ∃ w v, E w v ∧ f w = f v) :
    ∃ t v, m ≤ (seen E b t v (b t v)).card := by
  by_contra! h
  obtain ⟨f, hf, he⟩ := signature E b rank asc budget causal h
  obtain ⟨w, v, ew, eq⟩ := high (palette m q) palette_bound f hf
  exact he w v ew eq

end Tagged

namespace Pin

/-- Twice the lower/upper marker numbers, with a threshold T determined by
    the target rank. An inactive test has thresholds 0 and 2(P+1). -/
def lower (P k j r : ℕ) : ℤ :=
  if k < j then 0 else if k = j then 2 * (r : ℤ) else 2 * (P : ℤ) + 4

def upper (k j r : ℕ) : ℤ :=
  if k < j then 0 else if k = j then 2 * (r : ℤ) else -4

theorem earlier {P k j r W : ℕ} (h : j < k) (hw : W ≤ P) :
    2 * (W : ℤ) - 1 < lower P k j r ∧ upper k j r < 2 * (W : ℤ) + 1 ∧
    0 < lower P k j r ∧ upper k j r < 2 * (P : ℤ) + 2 := by
  simp only [lower, upper, ite_eq_right (not_lt.mpr h.le), ite_eq_right (Ne.symm h.ne)]
  omega

theorem inactive {P k r : ℕ} (hp : 0 < r) (hr : r ≤ P) :
    0 < lower P k k r ∧ upper k k r < 2 * (P : ℤ) + 2 := by
  simp only [lower, upper, lt_self_iff_false, ↓reduceIte]
  omega

/-- Two weak inequalities independently necessary for the two interleavings
    determine both the whole window and the earlier vertex rank. -/
theorem unique {X : Type} [LinearOrder X] {u x : X} {r W : ℕ}
    (lo : x < u ∨ (x = u ∧ 2 * (W : ℤ) - 1 ≤ 2 * (r : ℤ)))
    (hi : u < x ∨ (u = x ∧ 2 * (r : ℤ) ≤ 2 * (W : ℤ) + 1)) :
    u = x ∧ r = W := by
  have he : u = x := le_antisymm (hi.elim le_of_lt (fun h ↦ h.1.le)) (lo.elim le_of_lt (fun h ↦ h.1.le))
  subst x
  simp only [lt_self_iff_false, false_or, true_and] at lo hi
  exact ⟨rfl, by omega⟩

theorem own {P k W : ℕ} :
    2 * (W : ℤ) - 1 < lower P k k W ∧ upper k k W < 2 * (W : ℤ) + 1 := by
  simp only [lower, upper, lt_self_iff_false, ↓reduceIte]
  omega

end Pin
