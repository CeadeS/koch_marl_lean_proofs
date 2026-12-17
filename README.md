# Lean 4 formalization of the distributed tiling problem

Machine-checked proofs for Section III-F ("Communication Advantage") of

> M. E. Koch, M. Hofmann, P. Mäder. *Synchronous Communicating Finite-State Controllers
> for Adversarial Scenario Specification: A Cyber-Defense MARL Case Study.*

All statements are proved in Lean 4 with Mathlib, without `sorry` and without axioms
beyond `propext`, `Quot.sound` and `Classical.choice`.

## What is proved

| Paper | Lean name (namespace `KochMarl`) | Statement |
|---|---|---|
| Lemma III.1, upper bound | `lemma_III_1_upper` | no communication: P(cell `(r, c)` correct) ≤ 1/K |
| Lemma III.1 with ξ | `lemma_III_1_upper_mixture` | the same for policies that depend on common randomness ξ |
| Lemma III.1, achievability | `lemma_III_1_achievable` | the convention (11) reaches exactly 1/K, for every permutation `f` |
| Remark III.1 | `remark_III_1` | independent guesses succeed with probability 1/K² |
| Corollary III.1, (12) | `corollary_III_1_dec_upper`, `corollary_III_1_dec_attained` | best non-communicating expected reward is Z²/K |
| Corollary III.1, (13) | `corollary_III_1_com` | the communicating policy solves every cell, sends 2Z² symbols, expected reward Z²(1 − 2c) |
| Corollary III.1, (14) | `corollary_III_1_gap`, `gap_pos` | advantage Z²(1 − 1/K − 2c), positive if c < ½(1 − 1/K) and Z ≥ 1 |
| Failure reward | `failure_reward_dec_upper`, `failure_reward_dec_attained`, `failure_reward_gap` | E[R_Dec] = Z²(1/K + (1 − 1/K) r_fail), gap changes by −Z²(1 − 1/K) r_fail |
| Remark III.2 | `remark_III_2` | every seed entry sent once: 2Z symbols, expected reward Z² − 2cZ |
| Proposition III.1 | `proposition_III_1_upper`, `proposition_III_1_upper_mixture`, `proposition_III_1_achievable` | no communication: P(grid solved) ≤ K^(−Z), reached by every bijection ρ |
| Theorem III.1 | `theorem_III_1_separation` | the separation, including that both gaps are unbounded in Z |

## How to audit

Read two files:

1. [`KochMarl/Defs.lean`](KochMarl/Defs.lean): the model (seeds, policies, message
   histories with one-step delay, success, probability, reward) and the policies of the
   paper.
2. [`Challenge.lean`](Challenge.lean): the theorem statements, each with `sorry`.

The proofs are in `KochMarl/Basic.lean` and `KochMarl/Tiling.lean`. They do not have to
be read: `lake comparator` checks that `KochMarl/Tiling.lean` proves exactly the
statements of `Challenge.lean` over the same definitions.

## Model

* `Seed K Z = Fin Z → Fin K`. The seed pair `(ΓH, ΓV)` is uniform; `prob` and `expect`
  are counting measure and average over all `K^(2Z)` pairs, with values in `ℚ`.
* `g : Fin K × Fin K ≃ T` is the bijection onto the tile set.
* The episode has the steps `0, …, Z² + 1` (`ℓ_init`, the cells in row-major order,
  `ℓ_fin`). A message is an `Option (Fin K)`, `none` is ε. Each agent emits one symbol
  per step. A symbol emitted at step `t` is available to the other agent from step
  `t + 1` on (`hist`).
* An `AgentPolicy` maps the own seed vector, the step and the list of received messages
  to the emitted symbol, and the own seed vector, the cell and the received messages to
  the tile. `NonCommunicating` means that both agents emit ε at every step of every
  episode.
* `episodeReward cost rfail` is 1 per correct cell, `rfail` per incorrect cell, minus
  `cost` per emitted symbol. No reward at `ℓ_init` and `ℓ_fin`. `rfail = 0` is
  Equation (10).

### Differences to the text of the paper

* Policies are deterministic. Randomness ξ is covered in two ways: every bound holds for
  every deterministic joint policy, and the `_mixture` theorems state the bound for a
  finite mixture with arbitrary weights. The own previous actions are not an explicit
  input of a policy, because for a deterministic policy they are a function of the other
  inputs. Rewards and the actions of the other agent are not observed, as in the paper.
* The bounds are proved for `K ≥ 1`. The paper assumes `K ≥ 2`, which is only needed in
  `theorem_III_1_separation` for the divergence of the second gap.
* "Diverges as Z → ∞" is stated without topology: for every `M` there is a `Z₀` such
  that the gap is at least `M` for all `Z ≥ Z₀`.
* Section III-E (complexity classes) and the controller definitions of Section IV are
  not formalized. They contain no proofs.

## Verification pipeline

The workflow [`.github/workflows/verify.yml`](.github/workflows/verify.yml) runs two
independent jobs on every push, each from a clean checkout without build outputs.

| Job | Command | Establishes |
|---|---|---|
| `check` | `lake check --paranoid` | the project builds from source in a `bwrap` sandbox, the export is accepted by Lean's kernel, by `leanchecker-paranoid`, and by the four external kernels `lean4lean`, `nanoda`, `con-leche` and `con-ron`; only the three standard axioms occur |
| `comparator` | `lake comparator --paranoid` | every theorem named in `comparator.json` has the same statement in `Challenge.lean` and `KochMarl/Tiling.lean`, uses only the permitted axioms, and is accepted by all kernels |

Hardening:

* The workflow token is read-only. Actions are pinned to commit hashes. Credentials are
  not persisted in the checkout. No GitHub Actions cache is used. Dependencies are
  resolved inside the sandbox at the commits pinned in `lake-manifest.json`, and every
  declaration that reaches the export, Mathlib's included, is re-checked by all kernels.
* The elan installer is pinned to a commit and verified by SHA-256. The Lean toolchain
  is pinned in `lean-toolchain` and its git hash is asserted.
* `lakefile.toml` is declarative. `scripts/source_guard.sh` rejects `sorry`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, metaprogramming and similar constructs in
  the proof files before anything is built.
* `scripts/assert_report.py` fails the job unless the JSON report says that the run was
  sandboxed, that the verdict is `accepted`, and that each of the kernels reported
  success.

What remains trusted: the definitions in `KochMarl/Defs.lean` and the statements in
`Challenge.lean` (do they say what the paper says), Mathlib's definitions they use, the
GitHub runner, the elan binary fetched by the pinned installer, and that not all of the
kernels share the same soundness bug.

## Run locally

```sh
lake build                      # ordinary build
lake check --paranoid           # needs bubblewrap, Linux, clean checkout
lake comparator --paranoid
```
