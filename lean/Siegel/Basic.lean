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
def outer {ι R : Type*} [Mul R] (v : ι → R) : Matrix ι ι R := fun i j => v i * v j
def generator {g : ℕ} {R : Type*} [CommRing R] (v : Ix g → R) := outer v * form g R
def basePoint (g : ℕ) : Sq g ℝ := (-(1/2) : ℝ) • form g ℝ
def bracket {A : Type*} [Ring A] (j x : A) := j*x-x*j

section
variable {g : ℕ} {R : Type*} [CommRing R]

@[simp] theorem form_sq : form g R * form g R = -1 := by
  rw [form, fromBlocks_multiply]
  simp [fromBlocks_neg, ← fromBlocks_one]
@[simp] theorem form_transpose : (form g R)ᵀ = -form g R := by
  simp [form, fromBlocks_transpose, fromBlocks_neg]

theorem mul_form_form (X : Sq g R) : X * form g R * form g R = -X := by
  rw [Matrix.mul_assoc, form_sq]; simp

theorem outer_transpose (v : Ix g → R) : (outer v)ᵀ = outer v := by
  ext i j; exact mul_comm _ _

theorem symmetric_times_form (S : Sq g R) (h : Sᵀ = S) : hamiltonian (S*form g R) := by
  simp [hamiltonian, transpose_mul, h, Matrix.mul_assoc]

theorem generator_hamiltonian (v : Ix g → R) : hamiltonian (generator v) :=
  symmetric_times_form _ (outer_transpose v)

theorem form_conj (X : Sq g R) (h : hamiltonian X) : form g R * X * form g R = Xᵀ := by
  have e := congrArg (fun Z : Sq g R => Z * form g R) (show Xᵀ*form g R + form g R*X = 0 from h)
  simp [add_mul, mul_form_form] at e
  exact neg_add_eq_zero.mp e |>.symm

theorem outer_conj (A : Sq g R) (v : Ix g → R) :
    A * outer v * Aᵀ = outer (A *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, outer, transpose_apply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem conjugate_generator (A : Sq g R) (v : Ix g → R) :
    A*generator v*(-(form g R * Aᵀ * form g R)) = generator (A *ᵥ v) := by
  unfold generator
  rw [← outer_conj A v]
  simp only [mul_neg, ← Matrix.mul_assoc, mul_form_form, neg_mul, neg_neg]

end
end Siegel
