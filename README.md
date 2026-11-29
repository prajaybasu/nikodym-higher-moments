# Higher moments for the random-quadric Nikodym construction over finite fields

Prajay Basu · prajay@prajaybasu.com

[Read the manuscript](manuscript.pdf)

For every fixed dimension *d* ≥ 3, the paper proves that the minimum size Nikodym(*d*, *q*) of a Nikodym set in F<sub>*q*</sub><sup>*d*</sup> satisfies lim inf<sub>*q*→∞</sub> (*q*<sup>*d*</sup> − Nikodym(*d*, *q*)) / (*q*<sup>*d*−1</sup> log *q*) ≥ (*d* − 1) / log 2 over odd prime powers *q*, proving the upper bound conjectured by Tao. The proof combines a one-variable Weil bound with an average over tuples of directions, and the companion SageMath script illustrates the moment identities used in the paper.

The [Mathlib-only theorem statement](lean/NikodymStatement.lean) and its [Lean proof](lean/NikodymEndpoint.lean) cover all odd finite fields with no external mathematical hypotheses. The formalization proves the character-sum estimate it needs by Stepanov’s polynomial method.

| Directory | Contents |
| --- | --- |
| [paper](paper/) | LaTeX manuscript |
| [lean](lean/) | Lean 4 proof and transitive axiom audit |
| [scripts](scripts/) | SageMath check of the moment computations |

## Reproduce

```sh
lake exe cache get && lake build
./scripts/verify-comparator.sh
PYTHONDONTWRITEBYTECODE=1 DOT_SAGE=$(mktemp -d) sage -python scripts/check_moments.py
tectonic paper/nikodym_uniform.tex
```
