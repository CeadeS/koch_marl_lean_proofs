import KochMarl.Basic

/-! Proofs of Lemma III.1, Corollary III.1, Remark III.2, Proposition III.1 and
Theorem III.1. -/

namespace KochMarl

variable {K Z : ℕ} {T : Type}

/-! ## Lemma III.1 -/

/-- Lemma III.1, upper bound: without communication, the probability that both agents
place the correct tile in a fixed cell `(r, c)` is at most `1 / K`. -/
theorem lemma_III_1_upper (hK : 0 < K) (g : Fin K × Fin K ≃ T) (πA πB : AgentPolicy K Z T)
    (h : NonCommunicating πA πB) (r c : Fin Z) :
    prob (CellSucc g πA πB r c) ≤ 1 / K := by
  rw [prob_congr (cellSucc_nonComm h g r c)]
  exact prob_le_of_card_mul_le hK hK
    (card_cell_mul_le g (fun ΓH => πA.tile ΓH r c (List.replicate (cellStep r c) none))
      (fun ΓV => πB.tile ΓV r c (List.replicate (cellStep r c) none)) r c)

theorem mixture_le {Ξ : Type} [Fintype Ξ] (w : Ξ → ℚ) (hw0 : ∀ ξ, 0 ≤ w ξ)
    (hw1 : ∑ ξ, w ξ = 1) (x : Ξ → ℚ) (b : ℚ) (hx : ∀ ξ, x ξ ≤ b) :
    ∑ ξ, w ξ * x ξ ≤ b := by
  calc ∑ ξ, w ξ * x ξ ≤ ∑ ξ, w ξ * b :=
        Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hx ξ) (hw0 ξ)
    _ = b := by rw [← Finset.sum_mul, hw1, one_mul]

/-- Lemma III.1 with common randomness `ξ`: `ξ` takes finitely many values with weights `w`
and is independent of the seeds; the joint policy may depend on `ξ`. -/
theorem lemma_III_1_upper_mixture (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    {Ξ : Type} [Fintype Ξ] (w : Ξ → ℚ) (hw0 : ∀ ξ, 0 ≤ w ξ) (hw1 : ∑ ξ, w ξ = 1)
    (πA πB : Ξ → AgentPolicy K Z T) (h : ∀ ξ, NonCommunicating (πA ξ) (πB ξ))
    (r c : Fin Z) :
    ∑ ξ, w ξ * prob (CellSucc g (πA ξ) (πB ξ) r c) ≤ 1 / K :=
  mixture_le w hw0 hw1 _ _ fun ξ => lemma_III_1_upper hK g _ _ (h ξ) r c

theorem nonComm_conv (g : Fin K × Fin K ≃ T) (f : Equiv.Perm (Fin K)) :
    NonCommunicating (convA (Z := Z) g f) (convB g f) :=
  fun _ _ _ => ⟨rfl, rfl⟩

theorem cellSucc_conv (g : Fin K × Fin K ≃ T) (f : Equiv.Perm (Fin K)) (r c : Fin Z)
    (Γ : Seed K Z × Seed K Z) :
    CellSucc g (convA g f) (convB g f) r c Γ ↔ Γ.2 c = f (Γ.1 r) := by
  simp only [CellSucc, tileA, tileB, convA, convB, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, true_and, and_true]
  constructor
  · rintro ⟨h1, -⟩; exact h1.symm
  · intro h; exact ⟨h.symm, by rw [h]; simp⟩

/-- Lemma III.1, achievability: the convention of Equation (11) is non-communicating and
succeeds in every cell with probability exactly `1 / K`, for every permutation `f`. -/
theorem lemma_III_1_achievable (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (f : Equiv.Perm (Fin K)) (r c : Fin Z) :
    NonCommunicating (convA (Z := Z) g f) (convB g f) ∧
      prob (CellSucc g (convA g f) (convB g f) r c) = 1 / K := by
  refine ⟨nonComm_conv g f, ?_⟩
  rw [prob_congr (cellSucc_conv g f r c)]
  exact prob_eq_of_card_mul_eq hK hK (card_conv_mul f r c)

/-! ## Remark III.1 -/

theorem card_fix_mul (c : Fin Z) (a : Fin K) :
    Nat.card {V : Seed K Z // V c = a} * K = Nat.card (Seed K Z) := by
  classical
  have hbij : Function.Bijective
      (fun x : {V : Seed K Z // V c = a} × Fin K => (Function.update x.1.1 c x.2 : Seed K Z)) := by
    constructor
    · rintro ⟨⟨V1, h1⟩, k1⟩ ⟨⟨V2, h2⟩, k2⟩ hV
      simp only at hV
      have hk : k1 = k2 := by simpa using congrFun hV c
      subst hk
      have hVV : V1 = V2 := by
        funext j
        by_cases hj : j = c
        · rw [hj, h1, h2]
        · simpa [Function.update_of_ne hj] using congrFun hV j
      subst hVV
      rfl
    · intro V
      exact ⟨⟨⟨Function.update V c a, by simp⟩, V c⟩, by simp⟩
  have h := Nat.card_eq_of_bijective _ hbij
  simpa [Nat.card_prod] using h

/-- Remark III.1: if the agents guess the missing seeds as `a` and `b`, both tiles are correct
with probability `1 / K ^ 2`. This holds for every pair of guesses, hence also for guesses
drawn independently and uniformly at random. -/
theorem remark_III_1 (hK : 0 < K) (g : Fin K × Fin K ≃ T) (a b : Fin K) (r c : Fin Z) :
    NonCommunicating (guessA (Z := Z) g a) (guessB g b) ∧
      prob (CellSucc g (guessA g a) (guessB g b) r c) = 1 / (K : ℚ) ^ 2 := by
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  have hiff : ∀ Γ : Seed K Z × Seed K Z,
      CellSucc g (guessA g a) (guessB g b) r c Γ ↔ (Γ.1 r = b ∧ Γ.2 c = a) := by
    intro Γ
    simp only [CellSucc, tileA, tileB, guessA, guessB, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq, true_and, and_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1.symm⟩
  rw [prob_congr hiff]
  have hcard : Nat.card {Γ : Seed K Z × Seed K Z // Γ.1 r = b ∧ Γ.2 c = a} * K ^ 2
      = Nat.card (Seed K Z × Seed K Z) := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivProd
        (p := fun H : Seed K Z => H r = b) (q := fun V : Seed K Z => V c = a)),
      Nat.card_prod, Nat.card_prod,
      show ∀ x y : ℕ, x * y * K ^ 2 = (x * K) * (y * K) from fun x y => by ring,
      card_fix_mul r b, card_fix_mul c a]
  have := prob_eq_of_card_mul_eq (Z := Z) hK (n := K ^ 2) (by positivity) hcard
  simpa using this

/-! ## Corollary III.1 and the failure-reward variant -/

theorem expReward_nonComm (hK : 0 < K) (g : Fin K × Fin K ≃ T) (πA πB : AgentPolicy K Z T)
    (h : NonCommunicating πA πB) (cost rfail : ℚ) :
    expReward cost rfail g πA πB =
      ∑ r : Fin Z, ∑ c : Fin Z,
        (prob (CellSucc g πA πB r c) + rfail * (1 - prob (CellSucc g πA πB r c))) := by
  classical
  unfold expReward
  rw [expect_congr (f' := fun Γ => ∑ r : Fin Z, ∑ c : Fin Z,
      if CellSucc g πA πB r c Γ then (1 : ℚ) else rfail)]
  · rw [expect_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [expect_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact expect_ite hK _ _
  · intro Γ
    simp [episodeReward, msgCount_nonComm h]

/-- Failure-reward variant: with reward `rfail ≤ 1` for an unsuccessful cell, no
non-communicating policy exceeds `Z ^ 2 * (1 / K + (1 - 1 / K) * rfail)`. -/
theorem failure_reward_dec_upper (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (πA πB : AgentPolicy K Z T) (h : NonCommunicating πA πB) (cost rfail : ℚ)
    (hr : rfail ≤ 1) :
    expReward cost rfail g πA πB ≤ (Z : ℚ) ^ 2 * (1 / K + (1 - 1 / K) * rfail) := by
  rw [expReward_nonComm hK g πA πB h]
  have hcell : ∀ r c : Fin Z,
      prob (CellSucc g πA πB r c) + rfail * (1 - prob (CellSucc g πA πB r c))
        ≤ 1 / K + (1 - 1 / K) * rfail := by
    intro r c
    have hp := lemma_III_1_upper hK g πA πB h r c
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hr)]
  calc ∑ r : Fin Z, ∑ c : Fin Z,
        (prob (CellSucc g πA πB r c) + rfail * (1 - prob (CellSucc g πA πB r c)))
      ≤ ∑ _r : Fin Z, ∑ _c : Fin Z, (1 / (K : ℚ) + (1 - 1 / K) * rfail) :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => hcell r c
    _ = (Z : ℚ) ^ 2 * (1 / K + (1 - 1 / K) * rfail) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Failure-reward variant: the convention of Equation (11) attains the bound. -/
theorem failure_reward_dec_attained (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (f : Equiv.Perm (Fin K)) (cost rfail : ℚ) :
    expReward (Z := Z) cost rfail g (convA g f) (convB g f)
      = (Z : ℚ) ^ 2 * (1 / K + (1 - 1 / K) * rfail) := by
  rw [expReward_nonComm hK g _ _ (nonComm_conv g f)]
  have hcell : ∀ r c : Fin Z,
      prob (CellSucc g (convA g f) (convB g f) r c)
        + rfail * (1 - prob (CellSucc g (convA g f) (convB g f) r c))
        = 1 / K + (1 - 1 / K) * rfail := by
    intro r c
    rw [(lemma_III_1_achievable hK g f r c).2]
    ring
  simp only [hcell, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Corollary III.1, Equation (12), upper bound: no non-communicating policy has expected
reward above `Z ^ 2 / K`. -/
theorem corollary_III_1_dec_upper (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (πA πB : AgentPolicy K Z T) (h : NonCommunicating πA πB) (cost : ℚ) :
    expReward cost 0 g πA πB ≤ (Z : ℚ) ^ 2 / K := by
  have := failure_reward_dec_upper hK g πA πB h cost 0 zero_le_one
  simpa [div_eq_mul_inv] using this

/-- Corollary III.1, Equation (12): the convention of Equation (11) attains `Z ^ 2 / K`. -/
theorem corollary_III_1_dec_attained (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (f : Equiv.Perm (Fin K)) (cost : ℚ) :
    expReward (Z := Z) cost 0 g (convA g f) (convB g f) = (Z : ℚ) ^ 2 / K := by
  have := failure_reward_dec_attained (Z := Z) hK g f cost 0
  simpa [div_eq_mul_inv] using this

/-! ### Communicating policies -/

theorem cell_lt (r c : Fin Z) : Z * (r : ℕ) + (c : ℕ) < Z * Z := by
  have hr := r.isLt
  have hc := c.isLt
  calc Z * (r : ℕ) + (c : ℕ) < Z * (r : ℕ) + Z := by omega
    _ = Z * ((r : ℕ) + 1) := by ring
    _ ≤ Z * Z := Nat.mul_le_mul_left _ hr

theorem length_filter_map_range (f : ℕ → Msg K) (n : ℕ) :
    (((List.range n).map f).filter Option.isSome).length
      = ((Finset.range n).filter (fun s => (f s).isSome = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih,
      Finset.range_add_one, Finset.filter_insert]
    by_cases h : (f n).isSome = true
    · simp [h]
    · simp [h]

theorem gridSucc_com (g : Fin K × Fin K ≃ T) (Γ : Seed K Z × Seed K Z) :
    GridSucc g (comA g) (comB g) Γ := by
  intro r c
  have hlt := cell_lt r c
  have hZ : 0 < Z := r.pos
  have hmod : (Z * (r : ℕ) + (c : ℕ)) % Z = c := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  have hdiv : (Z * (r : ℕ) + (c : ℕ)) / Z = r := by
    rw [Nat.mul_add_div hZ, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  constructor
  · simp only [tileA, hist_snd, cellStep]
    simp [comA, comB, hlt, hmod]
  · simp only [tileB, hist_fst, cellStep]
    simp [comA, comB, hlt, hdiv]

theorem msgCount_com (g : Fin K × Fin K ≃ T) (Γ : Seed K Z × Seed K Z) :
    msgCount (comA g) (comB g) Γ = 2 * Z ^ 2 := by
  have key : ((Finset.range (Z * Z + 2)).filter (fun s => s < Z * Z)).card = Z * Z := by
    have : (Finset.range (Z * Z + 2)).filter (fun s => s < Z * Z) = Finset.range (Z * Z) := by
      ext s; simp; omega
    rw [this, Finset.card_range]
  rw [msgCount, hist_fst, hist_snd, length_filter_map_range, length_filter_map_range]
  have hA : ∀ s : ℕ, (((comA g).msg Γ.1 s
      (hist (comA g) (comB g) Γ.1 Γ.2 s).2).isSome = true) ↔ s < Z * Z := by
    intro s; by_cases h : s < Z * Z <;> simp [comA, h]
  have hB : ∀ s : ℕ, (((comB g).msg Γ.2 s
      (hist (comA g) (comB g) Γ.1 Γ.2 s).1).isSome = true) ↔ s < Z * Z := by
    intro s; by_cases h : s < Z * Z <;> simp [comB, h]
  simp only [hA, hB, key]
  ring

theorem episodeReward_of_gridSucc (g : Fin K × Fin K ≃ T) (πA πB : AgentPolicy K Z T)
    (cost rfail : ℚ) (Γ : Seed K Z × Seed K Z) (h : GridSucc g πA πB Γ) :
    episodeReward cost rfail g πA πB Γ = (Z : ℚ) ^ 2 - cost * msgCount πA πB Γ := by
  classical
  have : ∀ r c : Fin Z, (if CellSucc g πA πB r c Γ then (1 : ℚ) else rfail) = 1 :=
    fun r c => by simp [h r c]
  simp only [episodeReward, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Corollary III.1, Equation (13): the communicating policy solves every cell for every
seed pair, emits `2 * Z ^ 2` symbols, and has expected reward `Z ^ 2 * (1 - 2 * cost)`. -/
theorem corollary_III_1_com (hK : 0 < K) (g : Fin K × Fin K ≃ T) (cost rfail : ℚ) :
    (∀ Γ : Seed K Z × Seed K Z, GridSucc g (comA g) (comB g) Γ) ∧
    (∀ Γ : Seed K Z × Seed K Z, msgCount (comA g) (comB g) Γ = 2 * Z ^ 2) ∧
    expReward (Z := Z) cost rfail g (comA g) (comB g) = (Z : ℚ) ^ 2 * (1 - 2 * cost) := by
  refine ⟨gridSucc_com g, msgCount_com g, ?_⟩
  unfold expReward
  rw [expect_congr (f' := fun _ => (Z : ℚ) ^ 2 * (1 - 2 * cost)), expect_const hK]
  intro Γ
  rw [episodeReward_of_gridSucc g _ _ cost rfail Γ (gridSucc_com g Γ), msgCount_com]
  push_cast
  ring

/-- Corollary III.1, Equation (14): the communication advantage. -/
theorem corollary_III_1_gap (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (f : Equiv.Perm (Fin K)) (cost : ℚ) :
    expReward (Z := Z) cost 0 g (comA g) (comB g)
        - expReward (Z := Z) cost 0 g (convA g f) (convB g f)
      = (Z : ℚ) ^ 2 * (1 - 1 / K - 2 * cost) := by
  rw [(corollary_III_1_com hK g cost 0).2.2, corollary_III_1_dec_attained hK g f cost]
  ring

/-- The advantage (14) is positive whenever `cost < 1/2 * (1 - 1/K)`. -/
theorem gap_pos (hZ : 0 < Z) (cost : ℚ) (hc : cost < 1 / 2 * (1 - 1 / (K : ℚ))) :
    0 < (Z : ℚ) ^ 2 * (1 - 1 / K - 2 * cost) := by
  have hZ' : (0 : ℚ) < Z := by exact_mod_cast hZ
  have : (0 : ℚ) < 1 - 1 / K - 2 * cost := by linarith
  positivity

/-- Failure-reward variant: the gap (14) changes by `- Z ^ 2 * (1 - 1 / K) * rfail`. -/
theorem failure_reward_gap (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (f : Equiv.Perm (Fin K)) (cost rfail : ℚ) :
    expReward (Z := Z) cost rfail g (comA g) (comB g)
        - expReward (Z := Z) cost rfail g (convA g f) (convB g f)
      = (Z : ℚ) ^ 2 * (1 - 1 / K - 2 * cost) - (Z : ℚ) ^ 2 * (1 - 1 / K) * rfail := by
  rw [(corollary_III_1_com hK g cost rfail).2.2, failure_reward_dec_attained hK g f cost rfail]
  ring

/-! ## Remark III.2 -/

theorem gridSucc_eff (g : Fin K × Fin K ≃ T) (Γ : Seed K Z × Seed K Z) :
    GridSucc g (effA g) (effB g) Γ := by
  intro r c
  have hZ : 0 < Z := r.pos
  have hdiv : Z * (r : ℕ) / Z = r := Nat.mul_div_cancel_left _ hZ
  constructor
  · simp only [tileA, hist_snd, cellStep]
    have : (c : ℕ) < 1 + (Z * (r : ℕ) + (c : ℕ)) := by omega
    simp [effA, effB, this]
  · simp only [tileB, hist_fst, cellStep]
    have : Z * (r : ℕ) < 1 + (Z * (r : ℕ) + (c : ℕ)) := by omega
    simp [effA, effB, this, hdiv]

theorem msgCount_eff (g : Fin K × Fin K ≃ T) (Γ : Seed K Z × Seed K Z) :
    msgCount (effA g) (effB g) Γ = 2 * Z := by
  have keyB : ((Finset.range (Z * Z + 2)).filter (fun s => s < Z)).card = Z := by
    have : (Finset.range (Z * Z + 2)).filter (fun s => s < Z) = Finset.range Z := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        have : Z ≤ Z * Z := Nat.le_mul_self Z
        omega
    rw [this, Finset.card_range]
  have keyA : ((Finset.range (Z * Z + 2)).filter
      (fun s => s % Z = 0 ∧ s / Z < Z)).card = Z := by
    rcases Nat.eq_zero_or_pos Z with rfl | hZ
    · simp
    have : (Finset.range (Z * Z + 2)).filter (fun s => s % Z = 0 ∧ s / Z < Z)
        = (Finset.range Z).image (fun a => Z * a) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨-, h0, hlt⟩
        refine ⟨s / Z, hlt, ?_⟩
        have := Nat.div_add_mod s Z
        omega
      · rintro ⟨a, ha, rfl⟩
        refine ⟨?_, Nat.mul_mod_right _ _, by rw [Nat.mul_div_cancel_left _ hZ]; exact ha⟩
        have : Z * a < Z * Z := Nat.mul_lt_mul_of_pos_left ha hZ
        omega
    rw [this, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hZ h),
      Finset.card_range]
  rw [msgCount, hist_fst, hist_snd, length_filter_map_range, length_filter_map_range]
  have hA : ∀ s : ℕ, (((effA g).msg Γ.1 s
      (hist (effA g) (effB g) Γ.1 Γ.2 s).2).isSome = true) ↔ (s % Z = 0 ∧ s / Z < Z) := by
    intro s; by_cases h : s % Z = 0 ∧ s / Z < Z <;> simp [effA, h]
  have hB : ∀ s : ℕ, (((effB g).msg Γ.2 s
      (hist (effA g) (effB g) Γ.1 Γ.2 s).1).isSome = true) ↔ s < Z := by
    intro s; by_cases h : s < Z <;> simp [effB, h]
  simp only [hA, hB, keyA, keyB]
  ring

/-- Remark III.2: the policy that transmits every seed entry once solves every cell for
every seed pair, emits `2 * Z` symbols, and has expected reward `Z ^ 2 - 2 * cost * Z`. -/
theorem remark_III_2 (hK : 0 < K) (g : Fin K × Fin K ≃ T) (cost rfail : ℚ) :
    (∀ Γ : Seed K Z × Seed K Z, GridSucc g (effA g) (effB g) Γ) ∧
    (∀ Γ : Seed K Z × Seed K Z, msgCount (effA g) (effB g) Γ = 2 * Z) ∧
    expReward (Z := Z) cost rfail g (effA g) (effB g) = (Z : ℚ) ^ 2 - 2 * cost * Z := by
  refine ⟨gridSucc_eff g, msgCount_eff g, ?_⟩
  unfold expReward
  rw [expect_congr (f' := fun _ => (Z : ℚ) ^ 2 - 2 * cost * Z), expect_const hK]
  intro Γ
  rw [episodeReward_of_gridSucc g _ _ cost rfail Γ (gridSucc_eff g Γ), msgCount_eff]
  push_cast
  ring

/-! ## Proposition III.1 -/

/-- Proposition III.1, upper bound: without communication, the probability of solving the
entire grid is at most `K ^ (-Z)`. -/
theorem proposition_III_1_upper (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (πA πB : AgentPolicy K Z T) (h : NonCommunicating πA πB) :
    prob (GridSucc g πA πB) ≤ 1 / (K : ℚ) ^ Z := by
  have hle := card_grid_le g
    (fun ΓH r c => πA.tile ΓH r c (List.replicate (cellStep r c) none))
    (GridSucc g πA πB) (fun Γ hΓ r c => ((cellSucc_nonComm h g r c Γ).1 (hΓ r c)).1)
  have := prob_le_of_card_mul_le (Z := Z) (p := GridSucc g πA πB) hK (n := K ^ Z)
    (by positivity) (by rw [card_seedPair]; exact Nat.mul_le_mul_right _ hle)
  simpa using this

/-- Proposition III.1 with common randomness `ξ`. -/
theorem proposition_III_1_upper_mixture (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    {Ξ : Type} [Fintype Ξ] (w : Ξ → ℚ) (hw0 : ∀ ξ, 0 ≤ w ξ) (hw1 : ∑ ξ, w ξ = 1)
    (πA πB : Ξ → AgentPolicy K Z T) (h : ∀ ξ, NonCommunicating (πA ξ) (πB ξ)) :
    ∑ ξ, w ξ * prob (GridSucc g (πA ξ) (πB ξ)) ≤ 1 / (K : ℚ) ^ Z :=
  mixture_le w hw0 hw1 _ _ fun ξ => proposition_III_1_upper hK g _ _ (h ξ)

theorem gridSucc_gridConv (g : Fin K × Fin K ≃ T) (ρ : Equiv.Perm (Seed K Z))
    (Γ : Seed K Z × Seed K Z) :
    GridSucc g (gridConvA g ρ) (gridConvB g ρ) Γ ↔ Γ.2 = ρ Γ.1 := by
  simp only [GridSucc, CellSucc, tileA, tileB, gridConvA, gridConvB,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and, and_true]
  constructor
  · intro h
    funext c
    exact ((h c c).1).symm
  · intro h r c
    rw [h]
    simp

/-- Proposition III.1, achievability: for every bijection `ρ` of seed vectors the
convention solves the grid with probability exactly `K ^ (-Z)`. -/
theorem proposition_III_1_achievable (hK : 0 < K) (g : Fin K × Fin K ≃ T)
    (ρ : Equiv.Perm (Seed K Z)) :
    NonCommunicating (gridConvA g ρ) (gridConvB g ρ) ∧
      prob (GridSucc g (gridConvA g ρ) (gridConvB g ρ)) = 1 / (K : ℚ) ^ Z := by
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  rw [prob_congr (gridSucc_gridConv g ρ)]
  have := prob_eq_of_card_mul_eq (Z := Z) (p := fun Γ => Γ.2 = ρ Γ.1) hK (n := K ^ Z)
    (by positivity) (by rw [card_seedPair, card_graph])
  simpa using this

/-! ## Theorem III.1 -/

theorem gap_diverges (cost : ℚ) (hc : cost < 1 / 2 * (1 - 1 / (K : ℚ)))
    (M : ℚ) : ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z → M ≤ (Z : ℚ) ^ 2 * (1 - 1 / K - 2 * cost) := by
  have hb : (0 : ℚ) < 1 - 1 / K - 2 * cost := by linarith
  refine ⟨⌈M / (1 - 1 / K - 2 * cost)⌉₊ + 1, fun Z hZ => ?_⟩
  have h1 : M / (1 - 1 / K - 2 * cost) ≤ (Z : ℚ) := by
    have h2 : M / (1 - 1 / K - 2 * cost) ≤ (⌈M / (1 - 1 / K - 2 * cost)⌉₊ : ℚ) :=
      Nat.le_ceil _
    have h3 : ((⌈M / (1 - 1 / K - 2 * cost)⌉₊ + 1 : ℕ) : ℚ) ≤ (Z : ℚ) := by exact_mod_cast hZ
    push_cast at h3
    linarith
  have hZ1 : (1 : ℚ) ≤ Z := by
    have : 1 ≤ Z := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hb] at h1
  nlinarith [mul_nonneg (sub_nonneg.mpr hZ1) hb.le]

theorem gap_eff_diverges (hK : 2 ≤ K) (cost : ℚ) (M : ℚ) :
    ∃ Z₀ : ℕ, ∀ Z : ℕ, Z₀ ≤ Z → M ≤ (Z : ℚ) ^ 2 * (1 - 1 / K) - 2 * cost * Z := by
  have hK' : (2 : ℚ) ≤ K := by exact_mod_cast hK
  have ha : (1 : ℚ) / 2 ≤ 1 - 1 / K := by
    have : (1 : ℚ) / K ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  refine ⟨⌈2 * (|M| + 2 * |cost|)⌉₊ + 1, fun Z hZ => ?_⟩
  have h1 : 2 * (|M| + 2 * |cost|) ≤ (Z : ℚ) := by
    have h2 : 2 * (|M| + 2 * |cost|) ≤ (⌈2 * (|M| + 2 * |cost|)⌉₊ : ℚ) := Nat.le_ceil _
    have h3 : ((⌈2 * (|M| + 2 * |cost|)⌉₊ + 1 : ℕ) : ℚ) ≤ (Z : ℚ) := by exact_mod_cast hZ
    push_cast at h3
    linarith
  have hZ1 : (1 : ℚ) ≤ Z := by
    have : 1 ≤ Z := by omega
    exact_mod_cast this
  have hM := le_abs_self M
  have hM0 := abs_nonneg M
  have hc := le_abs_self cost
  have hc0 := abs_nonneg cost
  -- Z * (Z * a - 2 * cost) with Z * a ≥ Z / 2 ≥ |M| + 2 |cost|
  have h4 : |M| ≤ (Z : ℚ) * (1 - 1 / K) - 2 * cost := by nlinarith
  have h5 : (Z : ℚ) ^ 2 * (1 - 1 / K) - 2 * cost * Z
      = (Z : ℚ) * ((Z : ℚ) * (1 - 1 / K) - 2 * cost) := by ring
  rw [h5]
  nlinarith [mul_le_mul hZ1 h4 hM0 (by linarith : (0 : ℚ) ≤ Z)]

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
  have hK0 : 0 < K := by omega
  refine ⟨fun Z πA πB h => proposition_III_1_upper hK0 g πA πB h,
    fun Z Γ => ⟨gridSucc_com g Γ, gridSucc_eff g Γ⟩, ?_, ?_,
    fun hc M => gap_diverges cost hc M, fun M => gap_eff_diverges hK cost M⟩
  · intro Z πA πB h
    have h1 := corollary_III_1_dec_upper hK0 g πA πB h cost
    rw [(corollary_III_1_com (Z := Z) hK0 g cost 0).2.2]
    have : (Z : ℚ) ^ 2 / K = (Z : ℚ) ^ 2 * (1 / K) := by ring
    linarith
  · intro Z πA πB h
    have h1 := corollary_III_1_dec_upper hK0 g πA πB h cost
    rw [(remark_III_2 (Z := Z) hK0 g cost 0).2.2]
    have : (Z : ℚ) ^ 2 / K = (Z : ℚ) ^ 2 * (1 / K) := by ring
    linarith

end KochMarl
