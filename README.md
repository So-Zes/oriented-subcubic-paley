# Oriented subcubic graphs and the Paley tournament on seven vertices

Let Q be the Paley tournament on ℤ₇, with an arc a → b exactly when b − a ∈ {1, 2, 4}. This repository contains a Lean 4 proof, checked by the Lean kernel, of the following results about oriented graphs of maximum degree at most three.

- **Main theorem.** An oriented graph of maximum degree at most three has a homomorphism to Q if and only if it contains no member of an explicit list 𝒮 of forbidden oriented graphs: the transitive K₄, 36 orientations of the prism, 8 orientations of a cubic graph of order eight, 48 orientations of the cube, and an infinite family of chains of alternating squares.
- **Cubic case.** Every orientation of a cyclically 4-edge-connected cubic graph of order more than eight has a homomorphism to Q.
- **Seven colours for 3-edge-connected cubic graphs.** Every orientation of a 3-edge-connected cubic graph has an oriented 7-colouring. This proves the conjecture that seven colours suffice for oriented graphs of maximum degree three, for this class of graphs.
- **Seven colours without triangles and K₂,₃.** Every orientation of a connected graph of maximum degree at most three without triangles and without K₂,₃ has an oriented 7-colouring.

The paper explains the proof for human readers and describes the formal statements and the acceptance check. [PDF](paper/paper.pdf)

## The statements

The definitions are in [Draft/Spec.lean](Draft/Spec.lean) (oriented graphs as asymmetric relations on `Fin n`, oriented colourings), [Draft/Lemmas/L02_Paley.lean](Draft/Lemmas/L02_Paley.lean) (the tournament Q) and [Draft/Parts/Basic.lean](Draft/Parts/Basic.lean) (the list 𝒮 as the inductive predicate `Obstruction`). The theorems are stated in [Draft/Parts/Contract.lean](Draft/Parts/Contract.lean):

```lean
def IsDirectedLabelling {n k : ℕ} (D : Fin n → Fin n → Prop) (c : Fin n → Fin k) : Prop :=
  (∀ u v, D u v → c u ≠ c v) ∧
    ∀ u v x y, D u v → D x y → c u = c y → c v ≠ c x

def paley (a b : Fin 7) : Prop :=
  (b - a).val = 1 ∨ (b - a).val = 2 ∨ (b - a).val = 4

def MainTheorem : Prop := ∀ {n : ℕ} (D : Fin n → Fin n → Prop), IsAsymmetric D →
  (∀ v, valency D v ≤ 3) →
  ((∃ f : Fin n → Fin 7, ∀ u v, D u v → paley (f u) (f v)) ↔
    ¬ ∃ S : Finset (Fin n × Fin n), Obstruction S ∧ ∀ e ∈ S, D e.1 e.2)

def MilestoneA : Prop := ∀ {n : ℕ} (D : Fin n → Fin n → Prop), IsAsymmetric D →
  (∀ v, valency D v = 3) → (underlying D).IsEdgeConnected 3 →
  ∃ c : Fin n → Fin 7, IsDirectedLabelling D c

def MilestoneB : Prop := ∀ {n : ℕ} (D : Fin n → Fin n → Prop), IsAsymmetric D →
  (underlying D).Connected → (∀ v, valency D v ≤ 3) → (underlying D).CliqueFree 3 →
  ¬ HasK23 (underlying D) → ∃ c : Fin n → Fin 7, IsDirectedLabelling D c
```

The final theorems are in [Draft/Milestones.lean](Draft/Milestones.lean):

```lean
theorem core_step : Seven.Stmt.ObstructionTheorem → Seven.Stmt.CoreStep
theorem core_all : Seven.Stmt.CoreAll
theorem main_theorem : Seven.Stmt.MainTheorem
theorem milestone_a : Seven.Stmt.MilestoneA
theorem milestone_b : Seven.Stmt.MilestoneB
```

`CoreAll` is the cubic case above. Comparing the predicate `Obstruction` with the list 𝒮 in section 3.1 of the paper is the one step that the formal proof cannot do for the reader.

## Build and check

The proof has 9,157 Lean files and about one million lines. All finite checks run in the kernel (`decide +kernel`); `native_decide` is not used. The build is heavy: it takes many hours, and a few modules need more than 12 GB of memory.

With Lean installed through Elan, run from the repository root:

```sh
lake exe cache get
bash verify/verify.sh 4
```

[verify/verify.sh](verify/verify.sh) scans the sources for `sorry`, `axiom`, `native_decide` and similar keywords, builds the final theorems with warnings treated as errors, checks that each final theorem states exactly its definition in `Contract.lean` and depends only on `propext`, `Quot.sound` and `Classical.choice`, and then re-checks every declaration of every module with the Lean kernel, in the manner of lean4checker (the argument is the number of parallel workers).

Our own run of the same checks on 8 December 2026 ended with:

```
STATEMENT OK core_step : Seven.Stmt.ObstructionTheorem->CoreStep
STATEMENT OK core_all : Seven.Stmt.CoreAll
STATEMENT OK milestone_a : Seven.Stmt.MilestoneA
STATEMENT OK milestone_b : Seven.Stmt.MilestoneB
STATEMENT OK main_theorem : Seven.Stmt.MainTheorem
AXIOMS (each of the five): [propext, Quot.sound, Classical.choice]
KERNEL RECHECK OK (9156 modules, 442597 declarations)
```

That run covered every module except `Draft/Spec.lean`, which contains only definitions; it was re-checked by the kernel separately on the same day. `verify/verify.sh` includes it.

## Palomar files (branch `palomar`)

This branch prepares the proof for the [Palomar registry](https://palomar-registry.org). Palomar requires every Lean file to use Lean's module system, so the 9,157 files of the accepted proof (commit 178d02b3, the sources of release v1.0.0) were ported to it. The port changes no statement and no proof step:

- every file starts with `module`, its imports became `public import`, and its contents are in `@[expose] public section`; the library `Draft` is compiled with `backward.privateInPublic` (see [lakefile.toml](lakefile.toml));
- 130 files also have `import all Init.Data.Array.Basic`, so that `decide +kernel` can still unfold `Array.all` and `Vector.all`;
- 2 files ([SlicedMeeting.lean](Draft/Core/SlicedMeeting.lean) and [EndGateProfiles.lean](Draft/Core/EndGateProfiles.lean)) also have `public import Mathlib.Order.Basic`, a module already in the closure of their imports: a module sees only the public part of that closure;
- in [GateFlatDecide.lean](Draft/Core/GateFlatDecide.lean), which defines a tactic, `import Lean` became `public meta import Lean` and one `partial def` became `meta partial def`;
- two declarations have one option each: `set_option backward.proofsInPublic true in` before `tipName` ([GateActualNames.lean](Draft/Core/GateActualNames.lean)) and `set_option synthInstance.maxSize 256 in` before `patch` ([ThroughArm.lean](Draft/Core/ThroughArm.lean)).

Apart from these lines every file is byte for byte the accepted file.

The Palomar files are:

- [Challenge.lean](Challenge.lean): the four statements, with the definitions they need, importing only Mathlib (`sorry` in place of the proofs);
- [Solution.lean](Solution.lean): the same statements, each proved in one step from a final theorem in [Draft/Milestones.lean](Draft/Milestones.lean);
- [comparator.json](comparator.json): the four theorem names `OrientedSubcubic.hom_to_paley_iff`, `OrientedSubcubic.cubic_c4c_maps_to_paley`, `OrientedSubcubic.seven_colouring_three_edge_connected_cubic` and `OrientedSubcubic.seven_colouring_no_triangle_no_K23`, and the axioms `propext`, `Quot.sound` and `Classical.choice`;
- [formalization.yaml](formalization.yaml): the description of the formalization.

On 10 December 2026 the whole branch was built from source with warnings treated as errors (36,564 jobs, no warning and no error); `Challenge.lean` builds with exactly four `sorry` warnings. We then checked the commit in a fresh copy, with the checks of [verify/verify.sh](verify/verify.sh) and a declaration-by-declaration comparison of the statements with the accepted build:

```
STATEMENT OK core_step : Seven.Stmt.ObstructionTheorem->CoreStep
STATEMENT OK core_all : Seven.Stmt.CoreAll
STATEMENT OK milestone_a : Seven.Stmt.MilestoneA
STATEMENT OK milestone_b : Seven.Stmt.MilestoneB
STATEMENT OK main_theorem : Seven.Stmt.MainTheorem
AXIOMS (each of the five): [propext, Quot.sound, Classical.choice]
statement closure: 1216 constants, identical to the accepted build 178d02b3
kernel re-check: 9140 of 9157 modules OK (439182 declarations), 0 rejected, 17 not finished
```

The kernel re-check of the last 17 modules was stopped when another job used up the memory of our machine, and is still to be done.

**Cost.** On our machine, with at most four Lean processes at a time, a build from source took 13.5 hours and 43 CPU hours, and the heaviest module needed 12 GiB of memory with four threads. The kernel re-check of the accepted build took 94,369 seconds, summed over its processes. Palomar checks a submission with a second kernel within fixed time limits: con-ron for at most 1 hour, then con-leche for at most 3 hours, each with `--jobs=2`. On the export of a single heavy module, con-ron took 1,315 seconds for one and did not finish within 3,600 seconds for another, and con-leche took 322 and 1,767 seconds. The proof has 36 such modules.

The port and the Palomar files were made by Claude Opus 5.5 (Anthropic) in Claude Code.

## Use of AI

The proof, the formal proof and the paper were produced by AI systems, which the author set up and directed. The table lists the harness, the model and the reasoning effort used for each part of the work.

| Work | Harness | Model | Effort |
|---|---|---|---|
| Search for the proof | Codex CLI | GPT-6.2 Astra (OpenAI) | max |
| | Claude Code | Claude Opus 5.5 (Anthropic) | xhigh |
| Independent checks of the proof | Claude Code | Claude Opus 5.5 | xhigh |
| Writing of the paper | Claude Code | Claude Opus 5.5 | xhigh |
| Lean formalization | Codex CLI | GPT-6.2 Astra | max |
| | Claude Code | Claude Opus 5.5 | high, xhigh |
| Acceptance check | Claude Code | Claude Opus 5.5 | xhigh |
| Editing of the English | Antigravity CLI | Gemini 4 Neon (Google) | high |
| Checks of the edits and the references | Claude Code | Claude Sonnet 5.5 (Anthropic) | medium |

The proof has not been read by a human referee. The Lean check covers the statements in [Draft/Parts/Contract.lean](Draft/Parts/Contract.lean).

## Related work

The conjecture that every connected oriented graph of maximum degree three has an oriented 7-colouring is due to Sopena (J. Graph Theory 25, 1997). For connected graphs of maximum degree three, nine colours were known (Duffy, MacGillivray and Sopena, Discrete Math. 342, 2019), and eight for connected cubic graphs (Duffy, Discrete Math. 343, 2020). Duffy, MacGillivray and Sopena also reduced the question of homomorphisms to Q to the cubic case. The paper lists the related work in full. We found no earlier proof of the statements above in searches of arXiv, OpenAlex, Semantic Scholar, Crossref, zbMATH Open, HAL, Zenodo and GitHub on 8 December 2026.

## Licence

The Lean code and the scripts are licensed under the Apache License, Version 2.0. [LICENSE](LICENSE). The paper is licensed under CC BY 4.0.
