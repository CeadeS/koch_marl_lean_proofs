import KochMarl.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Auxiliary lemmas: message histories and counting. -/

namespace KochMarl

variable {K Z : ℕ} {T : Type}

theorem hist_fst (πA πB : AgentPolicy K Z T) (ΓH ΓV : Seed K Z) (t : ℕ) :
    (hist πA πB ΓH ΓV t).1 =
      (List.range t).map (fun s => πA.msg ΓH s (hist πA πB ΓH ΓV s).2) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [hist, List.range_succ, ih]

theorem hist_snd (πA πB : AgentPolicy K Z T) (ΓH ΓV : Seed K Z) (t : ℕ) :
    (hist πA πB ΓH ΓV t).2 =
      (List.range t).map (fun s => πB.msg ΓV s (hist πA πB ΓH ΓV s).1) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [hist, List.range_succ, ih]

theorem hist_nonComm {πA πB : AgentPolicy K Z T} (h : NonCommunicating πA πB)
    (ΓH ΓV : Seed K Z) (t : ℕ) :
    hist πA πB ΓH ΓV t = (List.replicate t none, List.replicate t none) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := (h ΓH ΓV t).1
    have h2 := (h ΓH ΓV t).2
    rw [ih] at h1 h2
    simp [hist, ih, h1, h2, List.replicate_succ']

theorem msgCount_nonComm {πA πB : AgentPolicy K Z T} (h : NonCommunicating πA πB)
    (Γ : Seed K Z × Seed K Z) : msgCount πA πB Γ = 0 := by
  simp [msgCount, hist_nonComm h]

/-- Without communication the tile of `A` depends on `ΓH` only and the tile of `B` on
`ΓV` only. -/
theorem cellSucc_nonComm {πA πB : AgentPolicy K Z T} (h : NonCommunicating πA πB)
    (g : Fin K × Fin K ≃ T) (r c : Fin Z) (Γ : Seed K Z × Seed K Z) :
    CellSucc g πA πB r c Γ ↔
      (πA.tile Γ.1 r c (List.replicate (cellStep r c) none) = g (Γ.1 r, Γ.2 c) ∧
       πB.tile Γ.2 r c (List.replicate (cellStep r c) none) = g (Γ.1 r, Γ.2 c)) := by
  simp [CellSucc, tileA, tileB, hist_nonComm h]

/-! ### Counting -/

theorem card_seedPair : Nat.card (Seed K Z × Seed K Z) = K ^ Z * K ^ Z := by
  simp [Seed]

theorem card_seedPair_pos (hK : 0 < K) : (0 : ℚ) < (Nat.card (Seed K Z × Seed K Z) : ℚ) := by
  rw [card_seedPair]; positivity

theorem prob_congr {p q : Seed K Z × Seed K Z → Prop} (h : ∀ Γ, p Γ ↔ q Γ) :
    prob p = prob q := by
  have : p = q := funext fun Γ => propext (h Γ)
  rw [this]

theorem prob_le_of_card_mul_le (hK : 0 < K) {p : Seed K Z × Seed K Z → Prop} {n : ℕ}
    (hn : 0 < n)
    (h : Nat.card {Γ : Seed K Z × Seed K Z // p Γ} * n ≤ Nat.card (Seed K Z × Seed K Z)) :
    prob p ≤ 1 / n := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [prob, div_le_div_iff₀ (card_seedPair_pos hK) hn', one_mul]
  exact_mod_cast h

theorem prob_eq_of_card_mul_eq (hK : 0 < K) {p : Seed K Z × Seed K Z → Prop} {n : ℕ}
    (hn : 0 < n)
    (h : Nat.card {Γ : Seed K Z × Seed K Z // p Γ} * n = Nat.card (Seed K Z × Seed K Z)) :
    prob p = 1 / n := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [prob, div_eq_div_iff (card_seedPair_pos hK).ne' hn'.ne', one_mul]
  exact_mod_cast h

/-- Core of Lemma III.1: for strategies that depend on the own seed only, the number of
seed pairs with a correct cell `(r, c)`, times `K`, is at most the number of seed pairs. -/
theorem card_cell_mul_le (g : Fin K × Fin K ≃ T) (σA σB : Seed K Z → T) (r c : Fin Z) :
    Nat.card {Γ : Seed K Z × Seed K Z //
        σA Γ.1 = g (Γ.1 r, Γ.2 c) ∧ σB Γ.2 = g (Γ.1 r, Γ.2 c)} * K
      ≤ Nat.card (Seed K Z × Seed K Z) := by
  classical
  have hinj : Function.Injective
      (fun x : {Γ : Seed K Z × Seed K Z //
          σA Γ.1 = g (Γ.1 r, Γ.2 c) ∧ σB Γ.2 = g (Γ.1 r, Γ.2 c)} × Fin K =>
        ((x.1.1.1, Function.update x.1.1.2 c x.2) : Seed K Z × Seed K Z)) := by
    rintro ⟨⟨⟨H1, V1⟩, h1⟩, k1⟩ ⟨⟨⟨H2, V2⟩, h2⟩, k2⟩ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, hV⟩ := heq
    have hk : k1 = k2 := by simpa using congrFun hV c
    subst hk
    have hc : V1 c = V2 c := by
      have h3 := h1.1.symm.trans h2.1
      simpa using g.injective h3
    have hVV : V1 = V2 := by
      funext j
      by_cases hj : j = c
      · rw [hj]; exact hc
      · simpa [Function.update_of_ne hj] using congrFun hV j
    subst hVV
    rfl
  have h := Nat.card_le_card_of_injective _ hinj
  simpa [Nat.card_prod] using h

/-- Exact count for the convention `f` of Equation (11). -/
theorem card_conv_mul (f : Equiv.Perm (Fin K)) (r c : Fin Z) :
    Nat.card {Γ : Seed K Z × Seed K Z // Γ.2 c = f (Γ.1 r)} * K
      = Nat.card (Seed K Z × Seed K Z) := by
  classical
  have hbij : Function.Bijective
      (fun x : {Γ : Seed K Z × Seed K Z // Γ.2 c = f (Γ.1 r)} × Fin K =>
        ((x.1.1.1, Function.update x.1.1.2 c x.2) : Seed K Z × Seed K Z)) := by
    constructor
    · rintro ⟨⟨⟨H1, V1⟩, h1⟩, k1⟩ ⟨⟨⟨H2, V2⟩, h2⟩, k2⟩ heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, hV⟩ := heq
      have hk : k1 = k2 := by simpa using congrFun hV c
      subst hk
      have hc : V1 c = V2 c := h1.trans h2.symm
      have hVV : V1 = V2 := by
        funext j
        by_cases hj : j = c
        · rw [hj]; exact hc
        · simpa [Function.update_of_ne hj] using congrFun hV j
      subst hVV
      rfl
    · rintro ⟨H, V⟩
      exact ⟨⟨⟨(H, Function.update V c (f (H r))), by simp⟩, V c⟩, by simp⟩
  have h := Nat.card_eq_of_bijective _ hbij
  simpa [Nat.card_prod] using h

/-- Core of Proposition III.1: the number of seed pairs with a fully correct grid is at
most `K ^ Z`. -/
theorem card_grid_le (g : Fin K × Fin K ≃ T) (σA : Seed K Z → Fin Z → Fin Z → T)
    (P : Seed K Z × Seed K Z → Prop)
    (hP : ∀ Γ, P Γ → ∀ r c : Fin Z, σA Γ.1 r c = g (Γ.1 r, Γ.2 c)) :
    Nat.card {Γ : Seed K Z × Seed K Z // P Γ} ≤ K ^ Z := by
  have hinj : Function.Injective (fun x : {Γ : Seed K Z × Seed K Z // P Γ} => x.1.1) := by
    rintro ⟨⟨H1, V1⟩, h1⟩ ⟨⟨H2, V2⟩, h2⟩ heq
    simp only at heq
    subst heq
    have hVV : V1 = V2 := by
      funext c
      have h3 := (hP _ h1 c c).symm.trans (hP _ h2 c c)
      simpa using g.injective h3
    subst hVV
    rfl
  have h := Nat.card_le_card_of_injective _ hinj
  simpa [Seed] using h

theorem card_graph (ρ : Equiv.Perm (Seed K Z)) :
    Nat.card {Γ : Seed K Z × Seed K Z // Γ.2 = ρ Γ.1} = K ^ Z := by
  have hbij : Function.Bijective
      (fun x : {Γ : Seed K Z × Seed K Z // Γ.2 = ρ Γ.1} => x.1.1) := by
    constructor
    · rintro ⟨⟨H1, V1⟩, h1⟩ ⟨⟨H2, V2⟩, h2⟩ heq
      simp only at heq h1 h2
      subst heq h1 h2
      rfl
    · intro H
      exact ⟨⟨(H, ρ H), rfl⟩, rfl⟩
  have h := Nat.card_eq_of_bijective _ hbij
  simpa [Seed] using h

/-! ### Expectation -/

theorem expect_const (hK : 0 < K) (a : ℚ) :
    expect (fun _ : Seed K Z × Seed K Z => a) = a := by
  have h := (card_seedPair_pos (Z := Z) hK).ne'
  simp only [expect, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  field_simp

theorem expect_congr {f f' : Seed K Z × Seed K Z → ℚ} (h : ∀ Γ, f Γ = f' Γ) :
    expect f = expect f' := by
  have : f = f' := funext h
  rw [this]

open Classical in
theorem expect_ite (hK : 0 < K) (p : Seed K Z × Seed K Z → Prop) (a : ℚ) :
    expect (fun Γ => if p Γ then (1 : ℚ) else a) = prob p + a * (1 - prob p) := by
  have h := (card_seedPair_pos (Z := Z) hK).ne'
  have h1 : (Nat.card {Γ : Seed K Z × Seed K Z // p Γ} : ℚ)
      = ((Finset.univ.filter p).card : ℚ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : ((Finset.univ.filter (fun Γ => ¬ p Γ)).card : ℚ)
      = (Nat.card (Seed K Z × Seed K Z) : ℚ) - ((Finset.univ.filter p).card : ℚ) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, eq_sub_iff_add_eq, add_comm]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  simp only [expect, prob, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, h2]
  field_simp

theorem expect_sum {ι : Type} (s : Finset ι) (f : ι → Seed K Z × Seed K Z → ℚ) :
    expect (fun Γ => ∑ i ∈ s, f i Γ) = ∑ i ∈ s, expect (f i) := by
  simp only [expect]
  rw [Finset.sum_comm, Finset.sum_div]

end KochMarl
