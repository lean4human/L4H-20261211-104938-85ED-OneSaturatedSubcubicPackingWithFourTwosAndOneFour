import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 3) →
    (∀ v, G.degree v = 3 →
      ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1) →
    (∃ v, G.degree v = 3) →
    (∀ v, G.degree v = 3 →
      ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v) →
    ∃ c : V → Fin 5,
      ∀ u v, u ≠ v → c u = c v →
        (if c u = 4 then (4 : ℕ∞) else (2 : ℕ∞)) < G.edist u v
