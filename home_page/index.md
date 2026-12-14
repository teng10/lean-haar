---
# Feel free to add content and custom Front Matter to this file.
# To modify the layout, see https://jekyllrb.com/docs/themes/#overriding-theme-defaults

# layout: home
layout: default
title: Formalization of Weingarten Calculus
usemathjax: true
---

LeanHaar formalizes the commutant form of Schur–Weyl duality for all dimensions
and tensor powers, Haar averaging on the unitary group, and Weingarten calculus
with inverse-Gram formulas for `k ≤ d`. Evaluated first, second and fourth moments
support QML trace identities and Born-weighted Haar-shadow unbiasedness. The
library also proves the expected stabilizer purity `27401/120050` for `|0000⟩`
after independent Haar-random two-qubit gates on `(0,1),(2,3)`, followed by
`(1,2),(3,0)`. Logarithmic entropy and shadow concentration bounds are not
formalized. See the [repository README](https://github.com/teng10/lean-haar#formalized-scope)
for theorem hypotheses and build instructions.

Useful links:

* [Zulip chat for Lean](https://leanprover.zulipchat.com/) for coordination
* [Blueprint]({{ '/blueprint/' | relative_url }})
* [Blueprint as pdf]({{ '/blueprint.pdf' | relative_url }})
* [Dependency graph]({{ '/blueprint/dep_graph_document.html' | relative_url }})
* [Doc pages for this repository]({{ '/docs/' | relative_url }})
