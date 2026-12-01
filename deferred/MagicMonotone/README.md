# Deferred MagicMonotone application

The five Lean source files under `LeanHaar/Applications/MagicMonotone/` are preserved unchanged from commit `4259db2e8b57db24f5ba8ebb62754d241ca180cf`. The original module paths are retained under this directory so the application can be restored after the core interfaces settle.

`test/LeanHaarTest/MagicMonotone.lean` preserves the two layer-entry tests and the application axiom guard previously in the active circuit tests. Generic circuit tests remain active.

This directory is outside the active Lake libraries, API documentation, and CI axiom audit. Its sources are archived, not maintained against subsequent core changes.

To restore it, move the `LeanHaar/Applications/MagicMonotone/` subtree back to the repository's `LeanHaar/Applications/`, move the test file back under the repository's `test/LeanHaarTest/`, and restore their imports in `LeanHaar.lean` and `test/LeanHaarTest.lean`. Rebuild both libraries and run the current safety checks before treating the application as verified again.
