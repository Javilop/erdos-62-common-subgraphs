# Common subgraphs: checking Lemma 2, Lemmas 5–8, Section 9 and the host definitions

Repository `Javilop/erdos-62-common-subgraphs`. The reviewed commit is also the current head: `fbd8442962afca081dc497318c999cbe9fa6b4cd` (22 Dec 2026, CI run 51096652047). It is the only commit. `paper.tex` has 866 lines. All line numbers below refer to it.

EPAD row [hbz9gy](https://erdosproblemaday.com/submission/hbz9gy). We fetched the page on 25 Dec 2026. It shows the verdict PARTIAL of the 23 December review and no later update. The verdict says "We did not check the embeddings into the listed uncountable hosts, which carry the theorem." The review lists as not checked:

> "Lemma 2 line by line, Lemma 5 onwards (the ladder interleavings, the three host types, the infinite-family criterion), and the host definitions in the cited papers."

This guide covers exactly those three items:
- (a) Lemma 2 line by line (§3);
- (b) Lemmas 5–8, Section 6.3 and Section 9 (§§4–5);
- (c) the host definitions against the cited sources (§6).

The review already accepted Lemmas 3 and 4 and audited the CI.

**Numbering.** Theorems and lemmas share one counter:
- Theorem 1 (l.76);
- Lemma 2, `l:template` (l.130);
- Lemma 3, `l:forest` (l.242);
- Lemma 4, `l:tag` (l.305);
- Lemma 5, `l:rich` (l.347);
- Lemma 6, `l:tests` (l.465);
- Lemma 7, `l:hc` (l.608);
- Lemma 8, `l:generic` (l.686).

Sections: §2 template, §3 copies, §4 tags, §5 rich prefixes, §6 ladder graphs (6.1–6.3), §7 hereditary hosts, §8 generic graphs, §9 the common graph.

**Summary of what we found:**
- **We found no false step and no missing argument in (a)–(c).**
- Each host the paper describes matches its source, with the equation and page numbers cited. Each property of a host used in the converse is a theorem or a definition in that source.
- The two finite combinatorial devices are exactly right. We re-derived both by hand and tested both exhaustively or on random data:
  - the grouped key orders that reduce each disjoint type to a single comparison (Lemma 6);
  - the half-integer thresholds that isolate the intended predecessor (§6.3).
- Four places would benefit from one more sentence (G1–G4 in §8). None affects correctness.
- Problem #62 itself stays open. Theorem 1 allows one arbitrary host, and the others must come from the list.

## 1. The claim

Theorem 1 (l.76–93):
- Let χ(G) = ℵ₁, and let 𝓗 be a finite family of the listed hosts (l.64–74). These are:
  - the full ladder graphs of Lambie-Hanson [lh, §4];
  - the hereditarily countable graphs of [hc] and [hhkk];
  - the generic unions for the Komjáth–Shelah forcings Q_f [ks, §2].
- For all m, g ≥ 1, one finite graph U embeds injectively, not necessarily induced, into G and into every member of 𝓗.
  - U has χ(U) = m+1, odd girth > g, and an order with at most m earlier neighbours per vertex.
- G and 𝓗 share a countable graph of chromatic number exactly ℵ₀.
- For set-indexed families, pointwise boundedness of the profiles p_H(j) suffices for both conclusions. If p_H(j) is unbounded at some fixed j, every common graph has χ ≤ 2(j+1).

## 2. What Lean and the CI cover

`formal/Audit.lean` has three interfaces, and the run prints 15 axiom reports.
- `Audit.finite` is the tag obstruction of Lemma 4.
- `Audit.identify` is the last step of §6.3. Two weak comparisons, in doubled integer coordinates, force equal windows and equal rank: `u = x ∧ r = W`.
- `Audit.before`, `Pin.own` and `Pin.inactive` check the marker inequalities, for tags below h and at h.

The key orders of Lemma 6, Lemma 2, Lemmas 5, 7 and 8, and §9 are written mathematics. This guide checks them by hand.

## 3. Lemma 2 (l.130–183): compactness and a minimal closed set

| lines | step | check |
|---|---|---|
| 137–143 | If every finite retained subgraph is (K−1)-colourable, so is the whole retained graph | De Bruijn–Erdős: each edge is a closed condition on the compact C = [K−1]^{V(A)}. A finite retained subgraph maps to D by s∘α, preserving arrows. So if the lemma failed, all of them would have χ ≤ K−1. ✓ |
| 145–150 | Valid pairs (s,c) form a closed set. There is a minimal closed Z of valid pairs projecting onto P | An invalid pair is witnessed by one edge and four coordinates. For a descending chain, each fibre over s is a decreasing chain of nonempty compact sets, so the intersection still projects onto P, and Zorn's lemma applies. ✓ |
| 150–154 | For each nonempty relatively open O ⊆ Z, some cylinder [p] has Z ∩ π⁻¹[p] ⊆ O | proj(Z∖O) is compact, hence closed, and it is ≠ P by minimality of Z. Take a cylinder in the complement. ✓ |
| 156–168 | p_v with α(v) ∉ dom p_v, and b_v with "s ⊇ p_v, s(α(v)) = i ⇒ c(v) = b_v(i)" | At step i, O = {s ⊇ q ∪ {α(v)↦i}, c(v) = c₀} is nonempty because Z projects onto P. A cylinder [p′] ⊆ proj O forces p′ ⊇ q ∪ {α(v)↦i}. Dropping α(v) from p′ keeps the earlier decisions, since the new q contains the old q. ✓ |
| 170–177 | Records; two adjacent vertices u → v with the same record | ω₁ injects into 2^ω in ZFC. Records are countable (length, finite prefix, finite table, b_v) and χ(A) = ℵ₁, so some arrow is monochromatic for records. The common length separates dom p_v ∪ {α(v)}, and α(u) has the same prefix as α(v). So α(u) ∉ dom p_v, and symmetrically α(v) ∉ dom p_u. On dom p_u ∩ dom p_v both tables read the same prefix, so the assignments agree. Also α(u) ≠ α(v) because α is proper. ✓ |
| 179–182 | Contradiction | b := b_u = b_v is a (K−1)-colouring of D and χ(D) ≥ K. So some arrow i → j of D has b(i) = b(j). Any lift in Z of p_u ∪ p_v ∪ {α(u)↦i, α(v)↦j} retains u → v and gives c(u) = b(i) = b(j) = c(v). ✓ |

**The shift graph Sh_d(N) (l.185–206).**
- **Chromatic number (l.193–196).** Finite hypergraph Ramsey gives a (d+1)-set whose d-subsets all have one colour. Its first and last d elements form a monochromatic arrow. ✓
- **No odd closed walk of length ℓ < d (l.198–206).** The windows [a_j, a_j+d−1] share a position because max a_j − min a_j ≤ ℓ ≤ d−1. The entry at that position is preserved along the walk. Since a_ℓ is odd, it would return at a different index of the same tuple, which contradicts strict increase. ✓
- **Brute force.** The shortest odd closed walk is 5, 7 and 9 in Sh_2(7), Sh_3(8) and Sh_4(9), and there is none in Sh_5(10). This agrees with the classical value 2d+1. It is stronger than the bound "≥ d" that the paper states and uses.

## 4. Lemma 5, Section 6, Lemma 7 and Lemma 8

### 4.1 Lemma 5 (l.347–377)

| lines | step | check |
|---|---|---|
| 356–364 | rich tuples; club E of closure points | Each tuple from below β has a bound < λ. λ is regular and uncountable, so ω rounds of closing give an unbounded closed set. ✓ |
| 366–368 | if C_α ⊆ E, its L-prefix is rich | Otherwise α < bound < C_α(L) < α, using closure of E at the next entry. ✓ |
| 368–371 | richness descends | If C_α↾j were not rich, its bound would be < C_α(j), yet C_α(j) extends it to a rich tuple. Hence ∅ is rich. ✓ |
| 373–376 | entries chosen one by one above any bound, indices afterwards in any order | Each rich prefix has unboundedly many rich extensions, and each completed prefix has unboundedly many indices. ✓ |

**Where Lemma 5 is used.**
- **λ = ω₂ for [lh].** Club guessing on S^{ω₂}_ω is a ZFC theorem of Shelah, quoted in [lh, Thm 3.2].
- **λ = ω₁ for [ks].** The guessing sequence on countable limits is a hypothesis of [ks, §2], where it is derived from ◇. The paper says so at l.680–682 ("as there"); see G1.

### 4.2 Section 6.1: the type (l.383–418)

- **(e:type) is the type word.** Read 0^s(01)^{n−s}1^s from the right, with 0 for the earlier index (l.400–401). It gives exactly X_0 > … > X_s > Z_0 > X_{s+1} > Z_1 > … > X_{n−1} > Z_{n−1−s} > … > Z_{n−1}, which is (e:type) at l.412–415. ✓
- **Exhaustive check.** For all 116,566 pairs (interleaving, s) with n ≤ 8: (e:type) holds iff the word is the disjoint type. In every such case (e:type) also implies the [hhkk] test (e:hhkk).

### 4.3 Section 6.2: Lemma 6 and the key orders (l.420–506)

Lemma 6 claims that in a shift pair (suf(u) = pre(x)), a single comparison gives the whole type: X_{s+1} < Z_0 in the lower test and Z_0 < X_s in the upper test. We re-derived each case.

| case | keys compared | check |
|---|---|---|
| lower, Z_0 < X_s | primary u_{d−1} = x_{d−2} < x_{d−1} | ✓ |
| lower, a = 0 (t ≥ 1), i = t(s+1) | Z_i has primary x_{d−2−t}. X_{i+s} and Z_{i−1} have primary x_{d−1−t}, and secondaries −s(n+1)−t < −s(n+1)−t+1 | ✓ |
| lower, a > 0 | all three primaries are x_{d−2−t}. Secondaries −a(n+1)−t < −(a−1)(n+1)−t−1 < −(a−1)(n+1)−t (l.490–493) | strict since n ≥ 1 ✓ |
| upper, Z_i vs X_{i+s}, i = ts+a | primaries agree (x_{d−2−t}). The secondary rises by 1 | ✓ |
| upper, X_{i+s} vs Z_{i−1}, i ≥ 1 | a = 0: Z_{i−1} has the larger primary x_{d−1−t}. a > 0: same primary, and Z_{i−1}'s secondary exceeds X_{i+s}'s by n | ✓ |

**The grouping (l.442–463).**
- **Lower test.** The grouped keys {−1, 0} are positions 0 and b = s+1. Every other secondary key is ≤ −2, so placing the group above all keys agrees with the numerical order. The only comparison in (e:type) between two grouped keys is X_{s+1} vs Z_0, at i = 1.
- **Upper test.** The grouped keys {0, 1} are positions 0 and b = s. The group sits between the negative keys and the keys ≥ 2, which again agrees with the numerical order. The only grouped–grouped comparison is Z_0 vs X_s, at i = 0. X_{i+s} never has key 0 for i ≥ 1, since that would need t ≥ n, while t ≤ (n−1)/s.
- Inside the group, the windows are compared from their last entry. That entry is the primary key, so the refinement is consistent with the primary comparison (l.476–480).

**Index ranges.**
- (e:d) at l.424–427 gives d−1 ≥ ⌊(n−1)/s⌋, which bounds every quotient t used, in both tests.
- In particular t ≤ d−2 whenever Z_i is compared with X_{i+s}. So the substitution u_{j+1} = x_j is always within range.

**Necessity** holds for any pair, shift or not:
- (e:type) at i = 1 contains Z_1 < X_{s+1} < Z_0;
- its first clause is Z_0 < X_s.

**Random test.** s ≤ 3, n = 2s²+1, grouped keys, and arbitrary rational M and T. Necessity held on 44,800 ordered pairs and sufficiency on 4,022 shift pairs, with 0 failures.

### 4.4 Section 6.3: isolating the predecessor (l.508–568)

| lines | step | check |
|---|---|---|
| 510–530 | ranks R ∈ [1, P]; markers M, T | as tabulated in the paper ✓ |
| 532–542 | τ_v has value 2γ(z)+1 at α_z exactly for z in a strict ancestor node, or z preceding v in its own node; 0 elsewhere | the α's follow copy order (Lemma 5, last clause) ✓ |
| 544–549 | τ_v↾(S∩α_z) = τ_z for active z | Below α_z, the copies active for v are the copies in strict ancestor nodes of z's node, plus the copies before z in its node. These are exactly the copies active for z, in both cases: z in a strict ancestor node of v, or z in v's node. Copies in other nodes of the same depth are inactive for both. ✓ |
| 551–556 | the required edge (w, tag h) passes every test j ≤ 2h+1 | For tags h′ < h: M = P+2 against T ∈ [0, P−½] (lower), and M = −2 against T ∈ [3/2, P+1] (upper). At h: R(w)−½ < R(w) < R(w)+½. Windows are equal by the shift property (Lemma 4). Then Lemma 6 gives the full type. ✓ |
| 558–564 | no competitor | A competitor needs value 2h+1, so it is an active z with γ(z) = h. If its window differs from pre(x), the smaller window fails the lower test and the larger fails the upper test; this uses only necessity. With equal windows, R(w)−½ < R(z) < R(w)+½, so z = w. This is `Audit.identify`. ✓ |
| 565–568 | extra edges harmless; injective | Value-0 indices are eligible only at layer 0. Copies need not be induced (l.55–57). Distinct indices give distinct functions. ✓ |

**Simulation.** We simulated [lh]'s rule interval by interval on 300 random tagged structures with q ≤ 3. Every earlier copy of the right tag was allowed as a candidate, which is stronger than the paper's activity rule. On all 1,644 required edges the only eligible index is the prescribed w. **Control:** with thresholds R(w) instead of R(w) ∓ ½, all 1,578 required edges in the control run fail.

### 4.5 Section 7: Lemma 7 and its application (l.570–675)

- **(⇐), l.631–650.** This is the direction Theorem 1 needs.
  - δ_v is chosen above the prefixes and above the ranks of all earlier and forbidden codes.
  - D, the transitive closure of the earlier codes, is countable, and its ordinals are < δ_v. So M_v = δ_v ∪ D is transitive, hereditarily countable, and M_v ∩ ω₁ = δ_v.
  - The spare value max_w r_w on the rest of the domain exceeds every label k. So each required neighbour is the unique eligible predecessor at its label.
  - The new code has rank > δ_v, so it avoids all earlier and forbidden vertices. ✓
- **(⇒), l.623–629.** It also holds, but it is not used.
- **Application, l.653–675.** This uses the ungrouped lower keys, so X_{s+1} < Z_0 now comes from −1 < 0. Translating to increasing indices (i′ = n−1−i) turns (e:type) into A(i) < B(i−s) for s ≤ i < n and B(i) < A(i+s+1) for 0 ≤ i ≤ n−s−2. This contains (e:hhkk) on s+1 ≤ i ≤ n−s−2. ✓
- **Test.** 360 shift pairs for s = 1–3. With the real [hhkk] sizes n = 4(s+1)²+1, (e:type) and (e:hhkk) held every time. With the [lh] sizes, the disjoint type held every time.

### 4.6 Section 8: Lemma 8 (l.686–738)

Checked against [ks, §2, p.3]. A condition there has support s, a graph on u, edge colours c, and lists h_i(α) of length m(α). C_α-separated means min C_α < h₀, with an entry of C_α strictly between consecutive h_i. Then the paper's construction gives:
- **Separation.** The order C(0) < h₀ < C(1) < h₁ < … is produced by Lemma 5 with λ = ω₁ and the extra bounds (l.708–716). ✓
- **Local injectivity of c.** Edges from earlier vertices are labelled injectively in {0, …, m−1} (l.701–703). ✓
- **Condition (1).** Labels ≤ m−1 < L = max{m, f(m)+1}. ✓
- **Condition (2), l.720–727.** For i ≥ 1 the lists are identical, so h_{j−i} < h_j < h_{j+i}, since j+i ≤ f(r) ≤ f(m) < L. For i = 0, [ks]'s own (2) would read h_j(x) < h_j(x), so i ≥ 1 is implicit there. The paper already writes i ≥ 1; see G3. ✓
- **Condition (3).** F has no odd cycle of length ≤ f(m) ≥ f(r) for r < m, and Y_r = ∅ for r ≥ m. ✓
- **Extension order.** There are no paths between old and new vertices, and the old data are unchanged. ✓

## 5. Section 9: the common graph and the converse (l.746–792)

- **d exists (l.749–756).** Pointwise boundedness bounds s_j (hence n_j) at the finitely many indices used: j < 2q for ladder hosts and j < m for hereditary hosts. It also bounds f(m) in the generic hosts. Take d > g and d > f(m). Lemma 4 then gives odd girth ≥ d > g, and it gives the odd-cycle hypothesis of Lemma 8. ✓
- **Countable conclusion (l.763–771).** Deleting finitely many vertices from G keeps χ = ℵ₁. New ladder indices go above the old ones (Lemma 5). Hereditary hosts use the avoidance clause of Lemma 7. In generic hosts, N+1 disjoint copies leave one that avoids the N used vertices. The disjoint union of U_1, U_2, … is countable and has χ exactly ℵ₀. ✓
- **Converse, lower layers (l.773–780).** In every host, each vertex has at most one earlier neighbour per layer: [lh] requirement (3), [hc] p.68, the predecessor p_k(v) of [hhkk], and local injectivity of c in [ks] (one condition contains all copy edges, by directedness). So layers < j are greedily (j+1)-colourable. ✓
- **Converse, higher layers (l.782–791).** Layers ≥ j have no odd cycle of length ≤ p_H(j) ≥ |V(F)|, so they are bipartite.
  - For [lh] and [hc], projection to block j gives an odd closed walk in the disjoint-type graph, which [lh, Thm 2.4(2), Prop. 2.8] excludes. This uses only the type test, not which eligible index is selected.
  - For [hhkk] this is Lemma 4.1. We re-derived its short proof from Lemma 3.1.
  - For [ks] it is condition (3), a clause of the definition of a condition.
  - Pairing colours gives χ(F) ≤ 2(j+1), and de Bruijn–Erdős extends this to infinite common graphs. ✓

## 6. Host definitions against the sources

| paper | source | match |
|---|---|---|
| l.383–404: ladder host. S = S^{ω₂}_ω, n_j = 2s_j²+1, consecutive I_j, τ: S∩β → ω. Eligible means τ(α) = k plus the disjoint type t^{n_j}_{s_j} for all j ≤ k. Any eligible index may be selected | [lh] Def. 2.1–2.2 (t^n_s = 0^s(01)^{n−s}1^s, 0 = first argument), §4 pp.6–7, which selects the least eligible index | Exact. "Any eligible selection" is a strict generalisation. It is harmless because the required index is unique at every level used (§6.3), and Thm 2.4(2) depends only on the type test. ✓ |
| l.580–584: (M, f, C), f: M∩Σ → ω, the same blocks and types | [hc] PDF p.56 (vertices), p.63 (the intervals I_k), pp.70–72 (edges: one eligible σ is chosen) | Exact. The source asks only that δ be a limit and C an ω-sequence cofinal in δ. The paper's nonzero δ and increasing C are admissible choices. ✓ |
| l.585–593: (M, δ, h, C), s_j = j+1, n_j = 4(s_j+1)²+1, test (e:hhkk) | [hhkk] (3.1)–(3.3), (4.1)–(4.4) | Exact, including the range i ∈ [s+1, n−s−2] and eligibility u ∈ M_v, h_v(u) = k, all j ≤ k. ✓ |
| l.679–733: Q_f, f strictly increasing, club-guessing ladders, conditions (1)–(3) | [ks] §2 pp.3–4 | Exact. ✓ |

## 7. Independent checks run on 25 December 2026

Our own script (`ladder_checks.py`) is not part of this repository. It was written from the paper and the sources only, and it uses no repository code. It runs in under one second with the Python standard library and exact rational arithmetic.

1. **(e:type) ⇔ disjoint type, and (e:type) ⇒ (e:hhkk).** Exhaustive over all interleavings with n ≤ 8 and all s: 116,566 cases, 0 failures.
2. **Lemma 6 with the grouped keys of l.432–463.** 400 random configurations with s ≤ 3 and n = 2s²+1, with arbitrary M and T. Necessity holds on 44,800 ordered pairs and sufficiency on 4,022 shift pairs, with 0 failures.
3. **§6.3 isolation.** Lambie-Hanson's eligibility rule is simulated interval by interval on 300 random structures. The unique eligible index is the prescribed neighbour on 1,644 required edges, with 0 failures. Negative control: without the ∓½ offsets, 1,578 of 1,578 required edges fail.
4. **§7 ungrouped lower order.** 180 shift pairs with the [hhkk] sizes n = 4(s+1)²+1 and 180 with the [lh] sizes, for s = 1–3. All satisfy (e:type) and (e:hhkk), or the [lh] disjoint type, with 0 failures.
5. **Odd closed walks in Sh_d(N).** Parity BFS for (d, N) = (2,7), (3,8), (4,9), (5,10) gives 5, 7, 9 and none. Every value is ≥ d.

## 8. Wording gaps (suggested drop-ins, none affects correctness)

- **G1 (l.680–682).** Add: "Lemma 5 with λ = ω₁ uses only that ⟨C_α⟩ guesses clubs. This is a hypothesis of [ks, §2], which follows from ◇. We take the C_α strictly increasing, as usual."
- **G2 (l.442–457).** The key order is correct but dense. A restatement: "key = (primary, class, value, identifier). Lower test: class 1 for the secondary keys {−1, 0}, class 0 otherwise. Upper test: class 0 for negative keys, 1 for {0, 1}, 2 for keys ≥ 2. The value is the refined pair for class-1 keys and the secondary key otherwise. Windows are compared from their last entry."
- **G3 (l.722–727).** Add: "For i = 0, condition (2) of [ks] is vacuous, as it must be. We check i ≥ 1."
- **G4 (l.89–92).** Say that a "common graph" in the converse is one common to all members of the family. The proof uses a single member H with p_H(j) ≥ |V(F)|.

**Objections a referee may raise, and where they are answered:**
- *"Lambie-Hanson takes the least eligible index, but the paper allows any."* The required index is the only eligible one at its level (§6.3, `Audit.identify`). Other selections create only extra edges, and copies need not be induced.
- *"Club guessing on ω₁ is not a ZFC theorem."* It is used only for the generic graphs, where it is part of [ks]'s own setting. The paper restricts that clause to universes where the unions exist (l.98–100).
- *"Do the hosts really have chromatic number ℵ₁?"* Theorem 1 asserts only embeddings into the listed hosts. Their chromatic numbers, proved in the sources, matter for the relevance to #62, not for the truth of the statement.
- *"The index t could run past the tuple."* (e:d) and (e:hc_d) bound it (§4.3).

## 9. Reviewer's route (about 45 minutes)

1. **Lemma 2.** Follow the table in §3. The only delicate point is l.176–177, where the prefix separation shows α(u) ∉ dom p_v.
2. **Lemma 5.** Four steps: rich tuples, the club, descent, choice (§4.1).
3. **§6.** Check (e:type) against [lh] Def. 2.2. Then check the five comparisons in the table of §4.3, and the thresholds of l.514–563 against §4.4.
4. **§7.** Check the construction of M_v (l.634–650) against [hhkk] (4.1) and [hc] p.56.
5. **§8.** Check [ks] p.3, conditions (1)–(3), against l.720–733.
6. **§9 converse.** Check [lh] Thm 2.4(2), [hhkk] Lemma 4.1 and [ks] (3).

## 10. Honest limits: what we did not check

- Lemmas 3–4 and §3, which the review read. We re-read them only for their interface: earlier neighbours carry distinct tags, and suf(x(z)) = pre(x(v)).
- The proofs inside the sources: Erdős–Hajnal's result behind [lh] Thm 2.4(2), Shelah's ZFC club guessing ([lh] Thm 3.2), [ks]'s ccc and χ(X) = ℵ₁, χ = ℵ₁ in [hhkk], and the chromatic claims of [hc]. The converse uses [lh] Thm 2.4(2), [hhkk] Lemma 4.1, whose proof we read, and [ks] (3), which is a definition.
- The Lean files, `checks/ladders.py` and the CI. We did not rerun them; the review audited the CI run.
- The literature paragraph (l.102–111: [epad], [ash], [steiner]).
- The source descriptions in §6 come from our reading of the versions the paper cites: arXiv:1902.08177v2, the CMU slides PDF, Hexagon 2611.00746v1 and arXiv:math/0212064v1. Published versions may number things differently.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude.
