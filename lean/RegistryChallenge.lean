/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace Siegel
open Matrix Polynomial
open scoped Matrix BigOperators Polynomial
abbrev Ix (g : ℕ) := Fin g ⊕ Fin g
abbrev Sq (g : ℕ) (R : Type*) := Matrix (Ix g) (Ix g) R

def form (g : ℕ) (R : Type*) [CommRing R] : Sq g R := fromBlocks 0 1 (-1) 0
def hamiltonian {g : ℕ} {R : Type*} [CommRing R] (X : Sq g R) : Prop :=
  Xᵀ * form g R + form g R * X = 0

/-- Integrality of the conjugation action forces a primitive positive similitude to be symplectic. -/
theorem primitive_similitude {g : ℕ} (A : Sq g ℤ) (m : ℤ) (hm : 0 < m)
    (primitive : ∀ p : ℕ, p.Prime → ∃ i j, ¬(p:ℤ) ∣ A i j)
    (similitude : Aᵀ * form g ℤ * A = m • form g ℤ)
    (integral : ∀ X, hamiltonian X → ∃ Y : Sq g ℤ,
      A*X*(-(form g ℤ * Aᵀ * form g ℤ)) = m • Y) :
    m = 1 ∧ Aᵀ * form g ℤ * A = form g ℤ ∧ IsUnit A.det := by
  sorry

end Siegel
