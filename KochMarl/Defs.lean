import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The distributed tiling problem (Section III-F of the paper)

Trusted definitions. Everything a reader has to inspect in order to know what the
theorems in `Challenge.lean` say is in this file.

* `K` is the size of the seed alphabet, `Z` the side length of the grid.
* A seed vector is a function `Fin Z → Fin K`. Agent `A` observes the row seeds `ΓH`,
  agent `B` observes the column seeds `ΓV`. Both are drawn uniformly and independently.
* `g : Fin K × Fin K ≃ T` is the fixed bijection onto the tile set `T`.
* The episode has the steps `0, …, Z * Z + 1`: step `0` is `ℓ_init`, step
  `1 + (Z * r + c)` is the cell `(r, c)` (row-major order), step `Z * Z + 1` is `ℓ_fin`.
* A message is an element of `Option (Fin K)`, where `none` is the empty message `ε`.
  A message emitted at step `t` is delivered at step `t + 1`.
-/

namespace KochMarl

/-- A seed vector `Γ ∈ {0, …, K-1}^Z`. -/
abbrev Seed (K Z : ℕ) : Type := Fin Z → Fin K

/-- The message alphabet `Σ = {0, …, K-1} ∪ {ε}`; `none` is `ε`. -/
abbrev Msg (K : ℕ) : Type := Option (Fin K)

/-- A deterministic policy of one agent. The agent knows its own seed vector, the
current step (equivalently the current position), and the list of messages it has
received so far. At step `t` this list has length `t`; its entry `s` is the symbol the
other agent emitted at step `s < t`. Common or private randomness `ξ` is handled by
quantifying over all policies, see the `_mixture` theorems. -/
structure AgentPolicy (K Z : ℕ) (T : Type) where
  /-- the symbol emitted at step `t` -/
  msg : Seed K Z → ℕ → List (Msg K) → Msg K
  /-- the tile placed in cell `(r, c)` -/
  tile : Seed K Z → Fin Z → Fin Z → List (Msg K) → T

variable {K Z : ℕ} {T : Type}

/-- The step at which the agents are in cell `(r, c)`. -/
def cellStep (r c : Fin Z) : ℕ := 1 + (Z * (r : ℕ) + (c : ℕ))

/-- Message history before step `t`: the first component lists the symbols emitted by
`A` at the steps `0, …, t-1`, the second those emitted by `B`. At step `t` agent `A`
has received the second component and agent `B` the first (one-step delay). -/
def hist (πA πB : AgentPolicy K Z T) (ΓH ΓV : Seed K Z) : ℕ → List (Msg K) × List (Msg K)
  | 0 => ([], [])
  | t + 1 =>
    ((hist πA πB ΓH ΓV t).1 ++ [πA.msg ΓH t (hist πA πB ΓH ΓV t).2],
     (hist πA πB ΓH ΓV t).2 ++ [πB.msg ΓV t (hist πA πB ΓH ΓV t).1])

/-- The tile agent `A` places in cell `(r, c)`. -/
def tileA (πA πB : AgentPolicy K Z T) (ΓH ΓV : Seed K Z) (r c : Fin Z) : T :=
  πA.tile ΓH r c (hist πA πB ΓH ΓV (cellStep r c)).2

/-- The tile agent `B` places in cell `(r, c)`. -/
def tileB (πA πB : AgentPolicy K Z T) (ΓH ΓV : Seed K Z) (r c : Fin Z) : T :=
  πB.tile ΓV r c (hist πA πB ΓH ΓV (cellStep r c)).1

/-- Successful placement in cell `(r, c)`: both agents place the correct tile
`g (γ_{H,r}, γ_{V,c})` (Equation (9)). The argument `Γ = (ΓH, ΓV)` is the seed pair. -/
def CellSucc (g : Fin K × Fin K ≃ T) (πA πB : AgentPolicy K Z T)
    (r c : Fin Z) (Γ : Seed K Z × Seed K Z) : Prop :=
  tileA πA πB Γ.1 Γ.2 r c = g (Γ.1 r, Γ.2 c) ∧ tileB πA πB Γ.1 Γ.2 r c = g (Γ.1 r, Γ.2 c)

/-- The whole grid is solved. -/
def GridSucc (g : Fin K × Fin K ≃ T) (πA πB : AgentPolicy K Z T)
    (Γ : Seed K Z × Seed K Z) : Prop :=
  ∀ r c : Fin Z, CellSucc g πA πB r c Γ

/-- A joint policy is non-communicating when both agents emit `ε` at every step of
every episode. -/
def NonCommunicating (πA πB : AgentPolicy K Z T) : Prop :=
  ∀ (ΓH ΓV : Seed K Z) (t : ℕ),
    πA.msg ΓH t (hist πA πB ΓH ΓV t).2 = none ∧ πB.msg ΓV t (hist πA πB ΓH ΓV t).1 = none

/-- Probability of an event under the uniform distribution of the seed pair. -/
noncomputable def prob (p : Seed K Z × Seed K Z → Prop) : ℚ :=
  (Nat.card {Γ : Seed K Z × Seed K Z // p Γ} : ℚ) / (Nat.card (Seed K Z × Seed K Z) : ℚ)

/-- Expectation under the uniform distribution of the seed pair. -/
noncomputable def expect (f : Seed K Z × Seed K Z → ℚ) : ℚ :=
  (∑ Γ : Seed K Z × Seed K Z, f Γ) / (Nat.card (Seed K Z × Seed K Z) : ℚ)

/-- Number of non-empty symbols emitted by both agents during the episode
(steps `0, …, Z * Z + 1`). -/
def msgCount (πA πB : AgentPolicy K Z T) (Γ : Seed K Z × Seed K Z) : ℕ :=
  ((hist πA πB Γ.1 Γ.2 (Z * Z + 2)).1.filter Option.isSome).length +
  ((hist πA πB Γ.1 Γ.2 (Z * Z + 2)).2.filter Option.isSome).length

open Classical in
/-- Total reward of an episode: reward `1` for every successful cell, `rfail` for every
unsuccessful cell, minus `cost` per emitted symbol. The paper's main setting (Equation
(10)) is `rfail = 0`. -/
noncomputable def episodeReward (cost rfail : ℚ) (g : Fin K × Fin K ≃ T)
    (πA πB : AgentPolicy K Z T) (Γ : Seed K Z × Seed K Z) : ℚ :=
  (∑ r : Fin Z, ∑ c : Fin Z, if CellSucc g πA πB r c Γ then (1 : ℚ) else rfail)
    - cost * (msgCount πA πB Γ : ℚ)

/-- Expected total reward of a joint policy. -/
noncomputable def expReward (cost rfail : ℚ) (g : Fin K × Fin K ≃ T)
    (πA πB : AgentPolicy K Z T) : ℚ :=
  expect (episodeReward cost rfail g πA πB)

/-! ## The policies used in the paper -/

/-- Equation (11), agent `A`: the pre-agreed convention `f`, no messages. -/
def convA (g : Fin K × Fin K ≃ T) (f : Equiv.Perm (Fin K)) : AgentPolicy K Z T where
  msg _ _ _ := none
  tile Γ r _ _ := g (Γ r, f (Γ r))

/-- Equation (11), agent `B`. -/
def convB (g : Fin K × Fin K ≃ T) (f : Equiv.Perm (Fin K)) : AgentPolicy K Z T where
  msg _ _ _ := none
  tile Γ _ c _ := g (f.symm (Γ c), Γ c)

/-- Remark III.1, agent `A`: guess the missing column seed as `a`. -/
def guessA (g : Fin K × Fin K ≃ T) (a : Fin K) : AgentPolicy K Z T where
  msg _ _ _ := none
  tile Γ r _ _ := g (Γ r, a)

/-- Remark III.1, agent `B`: guess the missing row seed as `b`. -/
def guessB (g : Fin K × Fin K ≃ T) (b : Fin K) : AgentPolicy K Z T where
  msg _ _ _ := none
  tile Γ _ c _ := g (b, Γ c)

/-- Proof of Proposition III.1, agent `A`: convention `ρ` on whole seed vectors. -/
def gridConvA (g : Fin K × Fin K ≃ T) (ρ : Equiv.Perm (Seed K Z)) : AgentPolicy K Z T where
  msg _ _ _ := none
  tile Γ r c _ := g (Γ r, ρ Γ c)

/-- Proof of Proposition III.1, agent `B`. -/
def gridConvB (g : Fin K × Fin K ≃ T) (ρ : Equiv.Perm (Seed K Z)) : AgentPolicy K Z T where
  msg _ _ _ := none
  tile Γ r c _ := g (ρ.symm Γ r, Γ c)

/-- Communicating policy of Corollary III.1, agent `A`: at the step before each cell,
send the row seed of that cell; place the tile given by the received column seed. -/
def comA (g : Fin K × Fin K ≃ T) : AgentPolicy K Z T where
  msg Γ t _ := if h : t < Z * Z then some (Γ ⟨t / Z, Nat.div_lt_of_lt_mul h⟩) else none
  tile Γ r c l :=
    match l[Z * (r : ℕ) + (c : ℕ)]? with
    | some (some y) => g (Γ r, y)
    | _ => g (Γ r, Γ r)

/-- Communicating policy of Corollary III.1, agent `B`. -/
def comB (g : Fin K × Fin K ≃ T) : AgentPolicy K Z T where
  msg Γ t _ :=
    if h : t < Z * Z then
      some (Γ ⟨t % Z, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))⟩)
    else none
  tile Γ r c l :=
    match l[Z * (r : ℕ) + (c : ℕ)]? with
    | some (some x) => g (x, Γ c)
    | _ => g (Γ c, Γ c)

/-- Policy of Remark III.2, agent `A`: send `γ_{H,r}` once, at step `Z * r`
(at `ℓ_init` for `r = 0`, in cell `(r-1, Z-1)` for `r > 0`). -/
def effA (g : Fin K × Fin K ≃ T) : AgentPolicy K Z T where
  msg Γ t _ := if h : t % Z = 0 ∧ t / Z < Z then some (Γ ⟨t / Z, h.2⟩) else none
  tile Γ r c l :=
    match l[(c : ℕ)]? with
    | some (some y) => g (Γ r, y)
    | _ => g (Γ r, Γ r)

/-- Policy of Remark III.2, agent `B`: send `γ_{V,c}` once, at step `c`
(at `ℓ_init` for `c = 0`, in cell `(0, c-1)` for `c > 0`). -/
def effB (g : Fin K × Fin K ≃ T) : AgentPolicy K Z T where
  msg Γ t _ := if h : t < Z then some (Γ ⟨t, h⟩) else none
  tile Γ r c l :=
    match l[Z * (r : ℕ)]? with
    | some (some x) => g (x, Γ c)
    | _ => g (Γ c, Γ c)

end KochMarl
