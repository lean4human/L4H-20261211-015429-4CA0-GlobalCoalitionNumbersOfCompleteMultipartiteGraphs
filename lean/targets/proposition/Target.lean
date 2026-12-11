import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (partSize : Fin m → ℕ),
    2 ≤ m →
    (∀ i : Fin m, 1 ≤ partSize i) →
    (∀ i j : Fin m, i ≤ j → partSize j ≤ partSize i) →
    let Vertex : Type := Σ i : Fin m, Fin (partSize i)
    let isTransversal : Set Vertex → Prop := fun A =>
      ∀ i : Fin m, ∃ x : Fin (partSize i), (⟨i, x⟩ : Vertex) ∈ A
    let partitionSizes : Set ℕ :=
      {k | ∃ blockOf : Vertex → Fin k,
        Function.Surjective blockOf ∧
        ∀ a : Fin k,
          ¬ isTransversal {v | blockOf v = a} ∧
          ∃ b : Fin k, b ≠ a ∧
            isTransversal ({v | blockOf v = a} ∪ {v | blockOf v = b})}
    let boundValues : Set ℕ :=
      {r | ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ (∀ i : Fin m, t ≤ partSize i) ∧
        r = t + Finset.sum
          ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < t))
          (fun i => partSize i - t + 1)}
    ∃ maximum : ℕ, IsGreatest partitionSizes maximum ∧ IsGreatest boundValues maximum
