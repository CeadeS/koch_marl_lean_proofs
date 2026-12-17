import KochMarl.Defs

/-!
# Statements

The statements of Section III-F of the paper, without proofs. `lake comparator` checks
that `KochMarl/Tiling.lean` proves exactly these statements, using only the axioms
`propext`, `Quot.sound` and `Classical.choice`. To audit the formalization it suffices to
read `KochMarl/Defs.lean` and this file.
-/

namespace KochMarl

variable {K Z : ℕ} {T : Type}

/-- Lemma III.1, upper bound: without communication, the probability that both agents
place the correct tile in a fixed cell `(r, c)` is at most `1 / K`. -/
theorem lemma_III_1_upper (hK : 0 < K) (g : Fin K × Fin K ≃ T) (πA πB : AgentPolicy K Z T)
    (h : NonCommunicating πA πB) (r c : Fin Z) :
    prob (CellSucc g πA πB r c) ≤ 1 / K := by
  sorry

/-- Lemma III.1 with common randomness `ξ`: `ξ` takes finitely many values with weights `w`
and is independent of the seeds; the joint policy may depend on `ξ`. -/
theorem lemma_III_1_upper_mixture (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    {Ξ : Type} [Fintype Ξ] (w : Ξ → ℚ) (hw0 : ∀ ξ, 0 ≤ w ξ) (hw1 : ∑ ξ, w ξ = 1)
    (πA πB : Ξ → AgentPolicy K Z T) (h : ∀ ξ, NonCommunicating (πA ξ) (πB ξ))
    (r c : Fin Z) :
    ∑ ξ, w ξ * prob (CellSucc g (πA ξ) (πB ξ) r c) ≤ 1 / K := by
  sorry

/-- Lemma III.1, achievability: the convention of Equation (11) is non-communicating and
succeeds in every cell with probability exactly `1 / K`, for every permutation `f`. -/
theorem lemma_III_1_achievable (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (f : Equiv.Perm (Fin K)) (r c : Fin Z) :
    NonCommunicating (convA (Z := Z) g f) (convB g f) ∧
      prob (CellSucc g (convA g f) (convB g f) r c) = 1 / K := by
  sorry

/-- Remark III.1: if the agents guess the missing seeds as `a` and `b`, both tiles are correct
with probability `1 / K ^ 2`. This holds for every pair of guesses, hence also for guesses
drawn independently and uniformly at random. -/
theorem remark_III_1 (hK : 0 < K) (g : Fin K × Fin K ≃ T) (a b : Fin K) (r c : Fin Z) :
    NonCommunicating (guessA (Z := Z) g a) (guessB g b) ∧
      prob (CellSucc g (guessA g a) (guessB g b) r c) = 1 / (K : ℚ) ^ 2 := by
  sorry

/-- Corollary III.1, Equation (12), upper bound: no non-communicating policy has expected
reward above `Z ^ 2 / K`. -/
theorem corollary_III_1_dec_upper (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (πA πB : AgentPolicy K Z T) (h : NonCommunicating πA πB) (cost : ℚ) :
    expReward cost 0 g πA πB ≤ (Z : ℚ) ^ 2 / K := by
  sorry

/-- Corollary III.1, Equation (12): the convention of Equation (11) attains `Z ^ 2 / K`. -/
theorem corollary_III_1_dec_attained (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (f : Equiv.Perm (Fin K)) (cost : ℚ) :
    expReward (Z := Z) cost 0 g (convA g f) (convB g f) = (Z : ℚ) ^ 2 / K := by
  sorry

/-- Corollary III.1, Equation (13): the communicating policy solves every cell for every
seed pair, emits `2 * Z ^ 2` symbols, and has expected reward `Z ^ 2 * (1 - 2 * cost)`. -/
theorem corollary_III_1_com (hK : 0 < K) (g : Fin K × Fin K ≃ T) (cost rfail : ℚ) :
    (∀ Γ : Seed K Z × Seed K Z, GridSucc g (comA g) (comB g) Γ) ∧
    (∀ Γ : Seed K Z × Seed K Z, msgCount (comA g) (comB g) Γ = 2 * Z ^ 2) ∧
    expReward (Z := Z) cost rfail g (comA g) (comB g) = (Z : ℚ) ^ 2 * (1 - 2 * cost) := by
  sorry

/-- Corollary III.1, Equation (14): the communication advantage. -/
theorem corollary_III_1_gap (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (f : Equiv.Perm (Fin K)) (cost : ℚ) :
    expReward (Z := Z) cost 0 g (comA g) (comB g)
        - expReward (Z := Z) cost 0 g (convA g f) (convB g f)
      = (Z : ℚ) ^ 2 * (1 - 1 / K - 2 * cost) := by
  sorry

/-- The advantage (14) is positive whenever `cost < 1/2 * (1 - 1/K)`. -/
theorem gap_pos (hZ : 0 < Z) (cost : ℚ) (hc : cost < 1 / 2 * (1 - 1 / (K : ℚ))) :
    0 < (Z : ℚ) ^ 2 * (1 - 1 / K - 2 * cost) := by
  sorry

/-- Failure-reward variant: with reward `rfail ≤ 1` for an unsuccessful cell, no
non-communicating policy exceeds `Z ^ 2 * (1 / K + (1 - 1 / K) * rfail)`. -/
theorem failure_reward_dec_upper (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (πA πB : AgentPolicy K Z T) (h : NonCommunicating πA πB) (cost rfail : ℚ)
    (hr : rfail ≤ 1) :
    expReward cost rfail g πA πB ≤ (Z : ℚ) ^ 2 * (1 / K + (1 - 1 / K) * rfail) := by
  sorry

/-- Failure-reward variant: the convention of Equation (11) attains the bound. -/
theorem failure_reward_dec_attained (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (f : Equiv.Perm (Fin K)) (cost rfail : ℚ) :
    expReward (Z := Z) cost rfail g (convA g f) (convB g f)
      = (Z : ℚ) ^ 2 * (1 / K + (1 - 1 / K) * rfail) := by
  sorry

/-- Failure-reward variant: the gap (14) changes by `- Z ^ 2 * (1 - 1 / K) * rfail`. -/
theorem failure_reward_gap (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (f : Equiv.Perm (Fin K)) (cost rfail : ℚ) :
    expReward (Z := Z) cost rfail g (comA g) (comB g)
        - expReward (Z := Z) cost rfail g (convA g f) (convB g f)
      = (Z : ℚ) ^ 2 * (1 - 1 / K - 2 * cost) - (Z : ℚ) ^ 2 * (1 - 1 / K) * rfail := by
  sorry

/-- Remark III.2: the policy that transmits every seed entry once solves every cell for
every seed pair, emits `2 * Z` symbols, and has expected reward `Z ^ 2 - 2 * cost * Z`. -/
theorem remark_III_2 (hK : 0 < K) (g : Fin K × Fin K ≃ T) (cost rfail : ℚ) :
    (∀ Γ : Seed K Z × Seed K Z, GridSucc g (effA g) (effB g) Γ) ∧
    (∀ Γ : Seed K Z × Seed K Z, msgCount (effA g) (effB g) Γ = 2 * Z) ∧
    expReward (Z := Z) cost rfail g (effA g) (effB g) = (Z : ℚ) ^ 2 - 2 * cost * Z := by
  sorry

/-- Proposition III.1, upper bound: without communication, the probability of solving the
entire grid is at most `K ^ (-Z)`. -/
theorem proposition_III_1_upper (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (πA πB : AgentPolicy K Z T) (h : NonCommunicating πA πB) :
    prob (GridSucc g πA πB) ≤ 1 / (K : ℚ) ^ Z := by
  sorry

/-- Proposition III.1 with common randomness `ξ`. -/
theorem proposition_III_1_upper_mixture (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    {Ξ : Type} [Fintype Ξ] (w : Ξ → ℚ) (hw0 : ∀ ξ, 0 ≤ w ξ) (hw1 : ∑ ξ, w ξ = 1)
    (πA πB : Ξ → AgentPolicy K Z T) (h : ∀ ξ, NonCommunicating (πA ξ) (πB ξ)) :
    ∑ ξ, w ξ * prob (GridSucc g (πA ξ) (πB ξ)) ≤ 1 / (K : ℚ) ^ Z := by
  sorry

/-- Proposition III.1, achievability: for every bijection `ρ` of seed vectors the
convention solves the grid with probability exactly `K ^ (-Z)`. -/
theorem proposition_III_1_achievable (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (ρ : Equiv.Perm (Seed K Z)) :
    NonCommunicating (gridConvA g ρ) (gridConvB g ρ) ∧
      prob (GridSucc g (gridConvA g ρ) (gridConvB g ρ)) = 1 / (K : ℚ) ^ Z := by
  sorry

/-- Theorem III.1 (Separation). (1) No non-communicating joint policy solves the grid with
probability above `K ^ (-Z)`. (2) The communicating policies of Corollary III.1 and Remark
III.2 solve it for every seed pair. (3), (4) Their expected reward exceeds that of every
non-communicating policy by at least `Z ^ 2 * (1 - 1/K - 2 * cost)` and
`Z ^ 2 * (1 - 1/K) - 2 * cost * Z`. (5) The first gap is unbounded in `Z` when
`cost < 1/2 * (1 - 1/K)`. (6) The second gap is unbounded in `Z` for every `cost`. -/
theorem theorem_III_1_separation (hK : 2 ≤ K) (g : Fin K × Fin K ≃ T) (cost : ℚ) :
    (∀ (Z : ℕ) (πA πB : AgentPolicy K Z T), NonCommunicating πA πB →
        prob (GridSucc g πA πB) ≤ 1 / (K : ℚ) ^ Z) ∧
    (∀ (Z : ℕ) (Γ : Seed K Z × Seed K Z),
        GridSucc g (comA g) (comB g) Γ ∧ GridSucc g (effA g) (effB g) Γ) ∧
    (∀ (Z : ℕ) (πA πB : AgentPolicy K Z T), NonCommunicating πA πB →
        (Z : ℚ) ^ 2 * (1 - 1 / K - 2 * cost)
          ≤ expReward (Z := Z) cost 0 g (comA g) (comB g) - expReward cost 0 g πA πB) ∧
    (∀ (Z : ℕ) (πA πB : AgentPolicy K Z T), NonCommunicating πA πB →
        (Z : ℚ) ^ 2 * (1 - 1 / K) - 2 * cost * Z
          ≤ expReward (Z := Z) cost 0 g (effA g) (effB g) - expReward cost 0 g πA πB) ∧
    (cost < 1 / 2 * (1 - 1 / (K : ℚ)) → ∀ M : ℚ, ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z →
        M ≤ (Z : ℚ) ^ 2 * (1 - 1 / K - 2 * cost)) ∧
    (∀ M : ℚ, ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z →
        M ≤ (Z : ℚ) ^ 2 * (1 - 1 / K) - 2 * cost * Z) := by
  sorry

end KochMarl
