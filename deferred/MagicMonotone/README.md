# Deferred MagicMonotone application

The five Lean source files under this directory's `LeanHaar/Applications/MagicMonotone/` subtree are preserved unchanged from commit `4259db2e8b57db24f5ba8ebb62754d241ca180cf`. They record the older vectorized layer sums and rank-one contractions.

`test/LeanHaarTest/MagicMonotone.lean` preserves the two layer-entry tests and the application axiom guard previously in the active circuit tests. Generic circuit tests remain active.

This directory is outside the active Lake libraries, API documentation, and CI axiom audit. Its sources are archived, not maintained against subsequent core changes.

The active application now lives in [StabilizerPurity.lean](../../LeanHaar/Applications/MagicMonotone/StabilizerPurity.lean) and [FourQubit.lean](../../LeanHaar/Applications/MagicMonotone/FourQubit.lean). It defines the phase-free Pauli purity, connects its integral to `momentOp`, and derives the four-qubit two-layer formula using the shared circuit and fourth-moment results. Its [current tests](../../test/LeanHaarTest/MagicMonotone.lean) check purity on stabilizer and nonstabilizer states, the literal ordered-gate channel, the physical integral schedule and axioms. The exact expected purity is `27401/120050`; no logarithmic entropy or convergence theorem is asserted.

Do not move this archive wholesale over the active application or tests. If a distinct archived result is needed, port that result to the current matrix-channel API, reuse the shared circuit lemmas, and add only the necessary tests. Rebuild both libraries and run the current safety checks before treating the port as verified. See [ModuleMap](../../docs/ModuleMap.md) for the active boundaries.
