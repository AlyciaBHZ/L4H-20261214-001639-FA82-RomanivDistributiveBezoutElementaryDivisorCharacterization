import Mathlib

open scoped BigOperators

universe u

-- Using the opposite ring gives the corresponding conditions on right ideals.
private def romanivDistributiveBezoutOnLeft (R : Type u) [Ring R] : Prop :=
  (∀ s : Finset R, ∃ a : R,
    Submodule.span R (↑s : Set R) = Submodule.span R ({a} : Set R)) ∧
  (∀ I J K : Submodule R R, I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K))

private def romanivElementaryDivisorDomain (R : Type u) [Ring R] : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) R),
    ∃ (P : (Matrix (Fin m) (Fin m) R)ˣ) (Q : (Matrix (Fin n) (Fin n) R)ˣ)
      (d : ℕ → R),
      (P.val * A * Q.val = fun i j => if i.val = j.val then d i.val else 0) ∧
      ∀ i : ℕ, i + 1 < min m n → ∀ r s : R, ∃ x y : R,
        r * d (i + 1) * s = d i * x ∧ r * d (i + 1) * s = y * d i

private def romanivMatrixFull {R : Type u} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) :
    Prop :=
  ∃ (k : ℕ) (X Y : Fin k → Matrix (Fin 2) (Fin 2) R),
    (∑ i, X i * A * Y i) = 1

private def romanivMatrixNonsingular {R : Type u} [Ring R]
    (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  (∀ x : Fin 2 → R, A.mulVec x = 0 → x = 0) ∧
  (∀ y : Fin 2 → R, Matrix.vecMul y A = 0 → y = 0)

private def romanivMatrixNontriviallyClear {R : Type u} [Ring R]
    (A : Matrix (Fin 2) (Fin 2) R) : Prop :=
  ∃ (H : Matrix (Fin 2) (Fin 2) R) (U V : (Matrix (Fin 2) (Fin 2) R)ˣ),
    A = H + U.val ∧ H * V.val * H = H ∧ H ≠ 0 ∧ ¬ IsUnit H

def wishpool_target_prop : Prop :=
  ∀ (R : Type u) [Ring R] [IsDomain R],
    (∃ a b : R, a * b ≠ b * a) →
    romanivDistributiveBezoutOnLeft R →
    romanivDistributiveBezoutOnLeft (MulOpposite R) →
    (romanivElementaryDivisorDomain R ↔
      ∀ A : Matrix (Fin 2) (Fin 2) R,
        romanivMatrixFull A → romanivMatrixNonsingular A → romanivMatrixNontriviallyClear A)
