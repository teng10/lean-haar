# Application cleanup guide

Build small, coherent modules with useful interfaces. Applications should express
their own concepts while relying on shared mathematics or functionality below
them. Cleanup should make those boundaries clearer without changing behavior or
mathematical meaning.

## Give each module a clear purpose

A module should own a mathematical object, a coherent operation or a recognizable
result. Keep its basic laws and computation rules close to the definitions they
support. Separate prerequisites, derived results and application-specific
calculations when they have distinct roles.

Choose names that explain the subject. Prefer a section in an existing coherent
module over a separate file for every helper. File count is a consequence of the
design, not a measure of quality; merging files can broaden dependencies.

Keep dependency direction clear: shared foundations support applications.
Foundations should not depend on application vocabulary or results. Check the
actual imports and declarations needed, including dependencies that consumers
currently receive indirectly.

## Design for reuse through a useful interface

- **Start with concrete uses.** Extract an abstraction when it expresses a useful
  mathematical structure, removes duplication or simplifies a real consumer.
  Generic hypotheses alone do not require a shared module.
- **Use natural assumptions.** State what the result needs without baking in
  incidental application parameters. Generalize when the mathematics or clients
  benefit; avoid unused parameters and speculative frameworks.
- **Provide the complete interface.** Review constructors, conversions, inverse
  maps, evaluation rules and essential laws together. Users should not need to
  unfold implementation details for routine operations.
- **Make definitions earn their place.** A definition should provide a
  demonstrably useful interface or vocabulary, encode a useful distinction, or
  bundle meaningful laws. Avoid layers of aliases that add no useful interface.
- **Reuse established infrastructure.** Check the standard library and pinned
  dependencies before introducing another construction or proof.

A generic helper can remain with its sole application consumer. Conversely,
application-facing names can remain as thin specializations of shared machinery
when they make the mathematics easier to read. Reassess ownership when use expands.

## Reconsider the proof before preserving its definitions

When many helpers seem necessary, step back from their call graph. Start with the
mathematical results a user needs and write a proof outline without referring to
the current implementation. Identify the few operations and structures that this
outline actually requires.

Then compare proof routes. Existing bundled constructors may supply laws that the
current code proves separately. A structural identity may replace coordinate
expansion and the intermediate objects introduced to manage it. A helper used
throughout the old proof may disappear when that proof is reorganized.

Try the new route on one complete result before changing the interface. Keep
meaningful mathematical vocabulary and necessary local constructions; remove
scaffolding that the new argument no longer needs. Do not merely inline long
expressions or replace several names with a speculative general framework.

Judge the result by the definitions, proofs and client code together. The aim is
a smaller argument that a reader can follow, not a target definition count.
Verify that statements, conventions and trusted assumptions are preserved.

## Align conventions before adding conversion layers

When layers express the same operation with different conventions, first choose
one convention that fits the intended mathematics. Check pointwise formulas and
composition order: symmetry can make averages agree while hiding different
sampled operations. Keep both conventions only when clients need the distinction.

Then reassess the supporting modules. Remove adapters whose purpose has vanished;
keep essential properties beside the object they describe, and derived laws with
their mathematical consumers. Instances are part of the interface, even when no
proof names them explicitly. Check inherited instances and the pinned dependency's
current API before retaining local proofs or forwarding declarations.

Reassess the operation, its name and its separate file independently. A useful
operation does not automatically justify a standalone module. Verify that clients
still obtain the required instances and laws after imports change.

## Compare wrappers with direct use

Before keeping a wrapper, write its replacement using existing operations in
representative statements and proofs. Compare the resulting code, including
conversion lemmas, imports and documentation. Repeated use and shorter formulas
establish convenience; they do not establish that a separate definition is needed.

Identifying an application formula with a standard mathematical operation often
calls for a theorem, rather than a new definition. Express that identity through
the dependency's existing operations. Compare alternative mathematical
formulations as well as inlining the old body: a scalar result may be obtained by
applying its functionals directly, avoiding intermediate operators constructed
only to be contracted again. Theorem-local bindings can keep these expressions
readable without adding public infrastructure.

Preserve the mathematical content of the statement. Keep meaningful tensor,
integral or operator identities instead of reducing both sides to the same
expanded sum. Verify replacements on arbitrary inputs with the original
hypotheses, not only on the particular inputs used by one application.

Distinguish the required operation from its optional name. Different input or
output types may require composition, conversion or an inner product; they do not
by themselves require another wrapper around those existing operations.

Retain a wrapper when concrete consumers benefit from its laws, invariant,
implementation boundary, type inference, or recognizable mathematical vocabulary.
State that benefit explicitly. Prefer direct use when removing the name leaves
clear statements and eliminates forwarding lemmas or unfolding instructions.
Evaluate private abbreviations separately: they may keep complex local types
readable without expanding the public interface.

Changing `def` to `abbrev` keeps the declaration and changes reducibility; it is
not removal. For both wrapper removal and reducibility changes, test elaboration
and simplification in representative consumers.

Automation should identify candidates and present representative before/after
uses for review. Reference counts determine migration scope, not the verdict.
Check semantic conventions, assumptions, public compatibility and all consumers;
do not erase meaningful distinctions merely because expressions are equal.
Report whether keeping a name is technically required or a design preference.

## Stage contributions to a dependency in their own folder

Some results extend a dependency's interface more than this project's mathematics.
Keep the ones you would propose upstream in a folder named for that dependency,
with each file written so that it could be contributed unchanged.

- **Qualify by statement.** A declaration belongs there when its statement uses
  only the dependency and the standard library, and it completes an interface the
  dependency already has. A result that needs a project definition stays in the project.
- **Mirror the destination.** Use the dependency's namespaces, naming and index
  conventions. Import only the dependency, and name the upstream file each section
  is intended for.
- **Use the dependency's natural generality.** Remove incidental project parameters,
  such as a fixed index type, before staging a result.
- **Build on the dependency's constructors.** A new bundled object should obtain its
  laws from existing structure where it can, in place of a parallel proof.
- **Keep the bridge with the consumer.** The theorem identifying a project result
  with a staged object is project mathematics. State it after the main result, so
  that a change in the dependency cannot break that result.
- **Do not stage what only one proof needs.** A step that merely rephrases a single
  argument stays private there, even when its statement is generic.

Candidates usually sit in three places: private helpers in applications whose
statements mention only dependency types; general algebra or analysis proved inside
a main-theorem file; and project definitions that repeat something the dependency
or the standard library already provides. Replace the last kind; do not stage it.
Record in the module map which staged files have no consumer yet.

## Keep representations and assumptions explicit

Distinguish mathematical objects from their coordinate representations and from
the structures that package their laws. Similar formulas or notation do not make
two types interchangeable; provide a conversion or identification theorem when
one is needed.

Document conventions that affect meaning: index order, conjugation, multiplication
order, normalization and composition direction. State the interpretation actually
proved. An algebraic expression does not acquire a probabilistic, physical or
derivative interpretation merely from its name.

Include inferred instances in the mathematical specification. Data-bearing
instances choose structures such as a topology, measurable sets or a norm;
property instances prove facts about those choices. Reuse canonical dependency
instances and keep competing choices scoped. Replacing a data instance requires
checking the resulting identification and downstream statements, even when both
choices describe the same mathematics.

For each final theorem, compare its actual types, quantifiers, hypotheses and
conclusion with the intended result. Check conventions and degenerate cases,
and distinguish proved interpretation theorems from informal motivation.
Kernel and axiom checks validate the formal statement; they do not establish
that it expresses the intended mathematical claim.

Keep temporary proof bookkeeping local. Expose results that support a meaningful
interface, rather than every intermediate step.

## Make structural changes separately from mathematical changes

Classify each declaration deliberately: keep, relocate, replace with existing
infrastructure, remove an unnecessary wrapper, restrict visibility, or defer for
new mathematical work. Moving a declaration does not by itself justify changing
its public name, assumptions or visibility.

Preserve useful interfaces even when two statements are mathematically equivalent:
different syntactic forms can serve different proof patterns. For formalization
libraries, also preserve namespace boundaries, implicit arguments, scoped notation,
instances and simplification behavior. Moving declarations upstream can change
which automation becomes available downstream.

Treat stronger theorems, broader parameter ranges and new interpretation bridges
as separate work. Keep structural cleanup small enough to review independently.

## Complete and verify each change

Record the baseline and preserve unrelated work. Inspect all consumers, not just
the original application. Update imports, references and documentation together;
remove obsolete modules only after migration is complete. Use compatibility
wrappers only when a concrete compatibility requirement warrants them.

Verify public interfaces and representative client usage, then run the project's
required coverage and safety checks. For proof libraries, check theorem statements,
trusted assumptions and kernel validation as well as compilation. Named
compatibility witnesses make preservation claims auditable. Diagnose generated
metadata differences narrowly rather than discarding substantive type differences.

Do not weaken checks to make a reorganization pass. Measure dependency or build-cost
claims instead of inferring them from fewer files. Use independent review to check
both the change and the claims made about it.

### Verify reader-facing documentation

After every cleanup, verify the reader-facing reference documents against the
resulting code, even when they need no edits. Include module maps, definition
inventories and usage guides.

- Check declaration names, public/private status, types, assumptions, conventions
  and module ownership against the source, not earlier review prose.
- Check module coverage, dependency diagrams, links and affected examples.
  Recompute any stated totals with a clear counting policy; distinguish active
  declarations from comments and generated declarations.
- Describe the current interface in reference documents. Keep removal logs,
  migration history and proposed work in separate records. Distinguish the current
  working tree from a committed release when pending files are included.
- Have an independent reviewer check agreement between the documentation and code.
  Record which documents were checked, corrections made, and verification limits,
  including generated pages or diagrams that were not rebuilt.

Keep project-specific plans, findings, validation evidence and history in separate
review records. Distinguish proposed work from completed work; keep this guide
focused on reusable design principles.

### Commit completed changes

Commit every completed, verified change automatically, including documentation-only
updates. Finish applicable checks, independent review and reader-facing
documentation updates first. Stage only the task's changes; use selective staging
when files also contain unrelated edits. Include the agreed co-author signature
and report the commit hash and any work left uncommitted.
