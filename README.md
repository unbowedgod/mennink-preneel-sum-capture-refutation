# The sum-capture conjecture of Mennink and Preneel: the first claim fails

A Lean 4.36.0 / Mathlib v4.36.0 refutation of the first claim of the sum-capture conjecture of B. Mennink and
B. Preneel, a conjecture from the security analysis of permutation-based hash functions. The statements to audit
are in [`Challenge.lean`](Challenge.lean); the proofs are in [`Solution.lean`](Solution.lean) and
[`SumCapture/`](SumCapture).

## The conjecture

For a set `Z ⊆ ℤ₂ⁿ` of `q` elements let `β` be the largest number of triples `(x₁, x₂, z) ∈ X₁ × X₂ × Z` with
`x₁ ⊕ x₂ = z`, over all sets `X₁, X₂ ⊆ ℤ₂ⁿ` of size `q`. Trivially `β ≥ q` for `q ≥ 1`. Conjecture 5.3.2 of
B. Mennink, *Provable Security of Cryptographic Hash Functions* (PhD thesis, KU Leuven, 2013,
[pdf](https://www.cs.ru.nl/~bmennink/pubs/13thesis.pdf)) reads:

> Let q ≤ 2ⁿ, and let Z be a set of q elements taken uniformly at random from ℤ₂ⁿ. Let β denote the maximum
> number of tuples (x₁, x₂, z) ∈ X₁ × X₂ × Z such that x₁ ⊕ x₂ = z, where X₁, X₂ are any two subsets of ℤ₂ⁿ of
> size q. [...] There exists a constant d₁ such that Pr(β > d₁ q log q) → 0 for n → ∞ and q < 2^(n/2).
> Similarly, there exists a constant d₂ such that Pr(β > d₂ q^(3/2)) → 0 for n → ∞ and q < 2^(2n/3).

It comes from B. Mennink and B. Preneel, *Hash functions based on three permutations: a generic security
analysis*, CRYPTO 2012, 330-347 ([doi](https://doi.org/10.1007/978-3-642-32009-5_20)), where it supports bounds
on the collision and preimage resistance of certain compression functions. We have read the thesis and not the
conference paper. The thesis says that the conjecture "is of independent interest", and leaves "a full proof of
Conjecture 5.3.2 as an open problem".

* J. Steinberger, *The sum-capture problem for abelian groups* ([arXiv:1309.5582](https://arxiv.org/abs/1309.5582)),
  proves the second claim up to a logarithmic factor (and notes that similar results are in course notes of
  Babai), and states: "the conjecture of Mennink and Preneel for α ≤ 1/2 remains open".
* E. Andreeva, B. Mennink and B. Preneel, *Open problems in hash function security*, Des. Codes Cryptogr. 77
  (2015), 611-631 ([doi](https://doi.org/10.1007/s10623-015-0096-0)), Section 5, "Sum-Capture Problem": "It is
  therefore of interest to further analyze the conjecture and to improve the existing results."

## Results

The first claim is false, and randomness plays no role.

| Lean theorem (namespace `SumCapture`) | Statement |
|---|---|
| `not_conjectureSubset` | The first claim is false for a uniformly random set of `q` elements. |
| `not_conjectureIID` | The first claim is false for `q` independent draws. |
| `every_set_violates` | For every constant `d` and all large `n`, **every** set `Z` of `q = 2^⌊(n-1)/2⌋` elements of `ℤ₂ⁿ` has `β > d q log₂ q`. |
| `probSubset_eq_one` | For `q = 2^⌊(n-1)/2⌋`, every `d` and all large `n`, `β > d q log₂ q` has probability `1` for a random set of `q` elements. |
| `probIID_ge_half` | The same with probability at least `1/2` for `q` independent draws. |
| `dense_subspace` | For all constants `C`, `m` and all large `k`, every set of at least `2^k` vectors in a space of dimension `2k + m` over `𝔽₂` has at least `C k` members in some subspace of dimension `k`. |
| `steinberger_endpoint` | Steinberger's formulation fails at `α = 1/2`: for `G = ℤ₂^(2k)`, every `C` and all large `k`, every `A ⊆ G` with `\|A\| = \|G\|^(1/2)` has `μ(A) > C \|A\| log \|G\|`. |

The reason is `dense_subspace`. If `W` is a subspace of dimension `k`, the choice `X₁ = X₂ = W` gives
`β ≥ 2^k |Z ∩ W|`, and `|Z ∩ W| ≥ C k` with `q = 2^k` is `β ≥ C q log₂ q`. Any `k` vectors lie in a subspace of
dimension `k`, so `C = 1` is trivial. The theorem says that every constant can be reached. We know no bound of
the form `β ≤ q polylog(q)` for this range and prove none.

## Earlier work

Steinberger's paper is the main reference for upper bounds on `β`, and we rely on its account of the earlier ones
(Babai; Alon et al.; Kiltz, Pietrzak and Szegedy). Variants were used in other security proofs, for example by S. Chen,
R. Lampe, J. Lee, Y. Seurin and J. Steinberger, *Minimizing the two-round Even–Mansour cipher*, CRYPTO 2014,
39-56 ([doi](https://doi.org/10.1007/978-3-662-44371-2_3)). Nothing here contradicts these bounds, which are of
order `q^(3/2)` in this range.

*Searches.* On 2026-11-30 we searched the web, arXiv listings, the 200 most recent entries of the Palomar
registry, GitHub, and the pull requests of the catalogue named below. We found no earlier refutation and no
earlier formalization. These searches do not establish novelty. Our own first posting, a single-file version of
this development, is
[pull request 2319 to Okidoki9903/unsolved-science](https://github.com/Okidoki9903/unsolved-science/pull/2319)
of 2026-11-30, 12:08 PM ET (problem FORM-20162 of that catalogue, whose source is the survey of 2015).

## Proof

All spaces are finite vector spaces over `𝔽₂`.

1. *Popular difference* (`popular`). If `A ⊆ Q` has at least two elements, some `c ≠ 0` has at least
   `|A| (|A| - 1) / |Q|` elements `a ∈ A` with `a + c ∈ A`.
2. *Cube lemma* (`cube`). Suppose `0 ∉ A` and `|A| ≥ 2^(-b) |Q|`. Passing to the quotient by such a `c` and keeping
   the images of those `a`, one gets a set of density at least `2^(-(2b+1))` that avoids `0` and in which every
   element has both lifts in `A`. Iterating `s` times and then spanning `g` elements gives a subspace of dimension at
   most `g + s` with at least `2^s g` elements of `A`, provided `g 2^(2^s (b+1) + s) ≤ |Q|`.
3. *Stage* (`stage`). Let `|Z| ≥ 2^k` and let `W` be a subspace of dimension `r`. Suppose that no subspace of
   dimension at most `r + 1` contains more than `2^p` points of `Z`. Then the image of `Z` modulo `W` has at least
   `2^(k-p)` elements, so without `0` its density is at least `2^(-b)`, where `b = m + p + 1 + (k - r)` in a space of
   dimension `2k + m`. The cube lemma in the quotient extends `W` by at most `g + s` dimensions and adds at least
   `2^s g` points of `Z` outside `W`.
4. *Scales* (`scales`). Keep `k - r = 2^(N-i) u` with `u = ⌊k / 2^(N+1)⌋`, and use `s = i` in the step from `i` to
   `i + 1`. Every step halves the number of unused dimensions and doubles the gain per dimension, so every step
   gains about `2^(N-1) u`, roughly `k/4`, points.
5. *Conclusion* (`dense_subspace_aux`). Suppose that every subspace of dimension `k`, and hence every smaller one,
   has fewer than `C k` points of `Z`. With `N = 8(C + 1)` and `p = ⌊k / (8 (2^N + 1))⌋` one has `(C + 1) k ≤ 2^p` for
   large `k`, so the hypothesis of the stage holds at every scale, and the total after `N` steps exceeds `C k`. This
   is a contradiction.
6. *The conjecture* (`Sequence.lean`). Take `m = 1` and `m = 2` for odd and even `n`. For independent draws the
   probability that all of them differ is at least `1/2`, by Bernoulli's inequality, as `2 q² ≤ 2ⁿ`.

There is no `native_decide` and no computation beyond arithmetic tactics.

## Reading of the statements, and limits

* *The order of the quantifiers.* "There exists a constant `d₁` such that `Pr(β > d₁ q log q) → 0` for `n → ∞` and
  `q < 2^(n/2)`" is formalized as: there is a `d` such that for every sequence `q(n) < 2^(n/2)` the probability
  tends to `0`. `probSubset_eq_one` shows that the claim also fails if `d` may depend on the sequence.
* *The degenerate case.* For `q = 1` one has `β = 1 > 0 = d q log q`, so the claim is false for a trivial reason if
  `q = 1` is allowed. This is not meant; the heuristic argument in Appendix B.4 of the thesis assumes `q ≥ 2`. The
  formal conjecture only quantifies over sequences with `q(n) → ∞`. This weakens the conjecture, and the
  refutation is stronger.
* *Sets and draws.* The thesis speaks of a set of `q` random elements and treats `Z` as a multiset in the heuristic
  argument. Both models are refuted. In the model of independent draws repeated values are counted once;
  counting them with multiplicity only makes `β` larger.
* *The logarithm* is to base 2, which changes `d` only. `steinberger_endpoint` uses the natural logarithm of `|G|`,
  as in arXiv:1309.5582.
* *The sequence.* The refutation uses `q = 2^⌊(n-1)/2⌋`, which is of order `2^(n/2)`. It does not address the range
  `q ≤ 2^(αn)` for a fixed `α < 1/2`, nor bounds of the form `q polylog(q)`. In the thesis the conjecture is
  applied to prove a collision bound at `q = 2^(n/2 (1-ε))` (Theorem 5.3.1(i)), which lies outside this sequence, so
  the theorem itself is not refuted and no attack on a hash function is given or implied.
* The second claim (`q^(3/2)`, `q < 2^(2n/3)`) is not addressed, and neither are the other open problems of the
  survey of 2015.
* *Changes against the single-file version.* The formal conjecture now asks for `q(n) → ∞`, so the two negations
  are stronger; `every_set_violates`, `probSubset_eq_one` and `probIID_ge_half` are stated with `2^⌊(n-1)/2⌋`
  directly instead of an auxiliary function. `dense_subspace` and `steinberger_endpoint` are unchanged.

## Layout and checking

| Path | Content |
|---|---|
| `Challenge.lean` | statements to audit, with `sorry` for the seven compared theorems |
| `Solution.lean` | the same theorems, proved |
| `SumCapture/Defs.lean` | the definitions of `Challenge.lean`, word for word |
| `SumCapture/Linear.lean` | finite vector spaces over the field with two elements |
| `SumCapture/Cube.lean` | the popular difference and the cube lemma |
| `SumCapture/Dense.lean` | the dense subspace theorem |
| `SumCapture/Sequence.lean` | from dense subspaces to the conjecture |
| `comparator.json`, `formalization.yaml` | Palomar configuration and metadata |

    lake exe cache get
    lake build

The proofs contain no `sorry` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The seven
`sorry`s in `Challenge.lean` are the statements themselves. The workflow
`.github/workflows/palomar-preflight.yml` runs Palomar's mechanical verification.

## Authorship and licence

Author and responsible maintainer: Danilo Hernandez
([@unbowedgod](https://github.com/unbowedgod)). The proof and the Lean code were produced by an AI agent (Claude
Opus 5.5 in Claude Code). The statements and citations were checked by a second session of the same model. No
review by a human expert is recorded.

Licensed under the Apache License 2.0, see [`LICENSE`](LICENSE).
