# Common subgraphs with one unrestricted host

[Article](paper.pdf) · [LaTeX](paper.tex) · [Erdős #62](https://www.erdosproblems.com/62) · [Public checks](https://github.com/Javilop/erdos-62-common-subgraphs/actions)

**Javi Lopez, 22 December 2026. A partial result on Erdős #62.**

One graph can be arbitrary of chromatic number ℵ₁. The other graphs can be any finite collection from four constructions described in the article. These are the full ladder and hereditarily countable constructions of Lambie-Hanson, the graph of Howe, Huffman, Kohlmeyer and Kruer, and the generic unions for the Komjáth–Shelah forcings Q_f.

For every positive integer m, all the hosts admit copies of **one and the same finite graph** of chromatic number exactly m+1, with at most m earlier neighbours in a suitable order and with arbitrarily large odd girth. They also share a countably infinite-chromatic graph. For infinite families from the list, pointwise boundedness of the profiles in Section 1 exactly characterizes the countable conclusion.

Taking m = 3 gives the four-colour conclusion under the stated restriction. The theorem does not cover two arbitrary hosts. Copies are injective and need not be induced. The odd girth restriction permits short even cycles.

### The proof

A compactness argument places part of the arbitrary graph over an ordered shift graph. The projection can identify vertices. Sections 3 and 4 turn it into a finite forest of histories, separating copies and retaining a chromatic obstruction. In Section 6 two comparisons between ladder entries force the intended predecessor. Sections 7 and 8 give different embeddings of that same graph. Section 9 proves the simultaneous statement and its converse for unbounded profiles.

### Reproduce the checks

From the repository root, with Python 3, Poppler and either Tectonic or pdfLaTeX with the listed packages installed, run

```sh
python3 -B checks/ladders.py
bash checks/build.sh
```

The Python checks compare 161,868 pairs of lists with the literal type words, test 128 hereditary blocks and check the selectors and restrictions on an example with 94 prescribed edges. Six deliberate faults must be detected. The build script checks the distributed PDF and rebuilds the article in a temporary directory.

With Lean and Mathlib v4.36.0, use

```sh
cd formal
lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Finset.Powerset Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Prod
lake build
bash ci/check.sh
```

The [Lean proofs](formal/Signatures.lean) and [interfaces](formal/Audit.lean) cover the following arguments.

* `Audit.finite` proves the tag obstruction in Section 4. For any assignment of colours in response to the tags, causal in blocks, some vertex sees at least m earlier tags of its own colour on some assignment. The high-chromatic hypothesis is stated as the absence of a proper colouring from any signature palette of the specified size.
* `Audit.identify` proves uniqueness given the two necessary comparisons. `Pin.own`, `Pin.inactive` and `Audit.before` check the marker inequalities with doubled integer coordinates.

There are 15 axiom reports, seven deliberately altered interfaces and a fresh kernel replay including the imports. The proof that a proper colouring would give such a causal response, the order tests, all embeddings, the set theory and the infinite conclusions are written mathematics. The finite computations are checks on the construction.

A [separate verification guide](VERIFICATION-GUIDE-hbz9gy.md) checks Lemma 2, Lemmas 5–8, Section 9 and the host definitions against the cited sources step by step.

### Credit and licensing

The paper cites the original constructions and related partial results. Javi Lopez used OpenAI Codex extensively for research, proof development, verification, programming and writing. Exploratory work with Anthropic Claude on product graphs also informed the search.

The software is under [MIT](LICENSE). The paper, original exposition and test data are under [CC BY 4.0](LICENSE-DATA). See [CITATION.cff](CITATION.cff) for citation details.
