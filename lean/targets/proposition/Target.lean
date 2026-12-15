import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.Pi

abbrev ToppPolygon (n : ℕ) := Fin n → ℝ × ℝ

noncomputable def toppVertexCentroid {n : ℕ} (P : ToppPolygon n) : ℝ × ℝ :=
  ((∑ i, (P i).1) / (n : ℝ), (∑ i, (P i).2) / (n : ℝ))

def toppCentroidMove {n : ℕ} (permissive : Bool) (P Q : ToppPolygon n) : Prop :=
  ∃ i : Fin n, (∀ j, j ≠ i → Q j = P j) ∧
    ((∃ t : ℝ, Q i = P i + t • (toppVertexCentroid P - P i)) ∨
      (permissive = true ∧ P i = toppVertexCentroid P))

def toppNoncollinear {n : ℕ} (P : ToppPolygon n) : Prop :=
  ∃ i j k : Fin n,
    ((P j).1 - (P i).1) * ((P k).2 - (P i).2) ≠
    ((P j).2 - (P i).2) * ((P k).1 - (P i).1)

def triangleSquaredDistance (a b : ℝ × ℝ) : ℝ :=
  (a.1 - b.1)^2 + (a.2 - b.2)^2

def toppEquilateral (P : ToppPolygon 3) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ i j, i ≠ j → triangleSquaredDistance (P i) (P j) = d

def wishpool_target_prop : Prop :=
  ∀ P : ToppPolygon 3, toppNoncollinear P →
    ∃ (m : ℕ) (F : ℕ → ToppPolygon 3), m ≤ 2 ∧ F 0 = P ∧ toppEquilateral (F m) ∧
      ∀ k < m, toppCentroidMove false (F k) (F (k + 1))
