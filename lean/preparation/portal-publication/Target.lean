import Mathlib

def oddFubiniIsRanking {n : ℕ} (ranking : Fin n → Fin n) : Prop :=
  ∀ i : Fin n,
    (ranking i).val = (Finset.univ.filter fun p : Fin n => ranking p < ranking i).card

def oddFubiniIsRunLeader {n : ℕ} (ranking : Fin n → Fin n) (i : Fin n) : Prop :=
  ∀ p : Fin n, p.val + 1 = i.val → ranking i ≤ ranking p

noncomputable def oddFubiniStrictCount (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun ranking : Fin n → Fin n =>
    oddFubiniIsRanking ranking ∧
    (∀ i j : Fin n, i < j →
      oddFubiniIsRunLeader ranking i → oddFubiniIsRunLeader ranking j →
      ranking i < ranking j) ∧
    (Finset.univ.filter (oddFubiniIsRunLeader ranking)).card = k).card

def oddFubiniIsStirlingWord {m : ℕ} (word : Fin (2 * m) → Fin m) : Prop :=
  (∀ a : Fin m, (Finset.univ.filter fun i : Fin (2 * m) => word i = a).card = 2) ∧
  (∀ i p q : Fin (2 * m), i < p → p < q → word i = word q → word i < word p)

noncomputable def oddFubiniStirlingDescents {m : ℕ} (word : Fin (2 * m) → Fin m) : ℕ := by
  classical
  exact (if m = 0 then 0 else 1) +
    (Finset.univ.filter fun i : Fin (2 * m) =>
      ∃ p : Fin (2 * m), i.val + 1 = p.val ∧ word p < word i).card

noncomputable def oddFubiniSecondOrderEulerian (m d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun word : Fin (2 * m) → Fin m =>
    oddFubiniIsStirlingWord word ∧ oddFubiniStirlingDescents word = d).card

def wishpool_target_prop : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    oddFubiniStrictCount (2 * j + 1) (j + 1) =
      Finset.sum (Finset.range (j + 1)) (fun i => oddFubiniSecondOrderEulerian j i * 2 ^ i)
