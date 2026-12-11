/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Siegel.Basic

@[expose] public section
noncomputable section
namespace Siegel
open Matrix Polynomial
open scoped Matrix BigOperators Polynomial
private theorem polarization {g : ℕ} (a b : Ix g → ℤ) (i j : Ix g) :
    (outer (a+b) - outer a - outer b) i j = a i*b j + b i*a j := by
  simp [outer]; ring

private theorem symm_span {g : ℕ} (S : Sq g ℤ) (hs : Sᵀ = S) :
    S * form g ℤ ∈ Submodule.span ℤ (Set.range (generator (g := g) (R := ℤ))) := by
  classical
  let e (i : Ix g) : Ix g → ℤ := Pi.single i 1
  let idx := Fintype.equivFin (Ix g)
  let row (i j : Ix g) : ℤ := if idx i < idx j then S i j else 0
  have dec : S = ∑ i, ((S i i) • outer (e i) + (outer (e i + row i) - outer (e i) - outer (row i))) := by
    ext j k
    simp only [Matrix.sum_apply, Matrix.add_apply, polarization, Finset.sum_add_distrib, Matrix.smul_apply,
      smul_eq_mul, outer, e, Pi.single_apply, mul_ite, ite_mul, mul_zero, zero_mul, one_mul, mul_one]
    by_cases h : j = k
    · subst k; simp [row]
    · have hsym : S k j = S j k := congrFun (congrFun hs j) k
      rcases lt_or_gt_of_ne (fun q : idx j = idx k => h (idx.injective q)) with hl | hl
      · simp [row, h, Ne.symm h, hl, not_lt_of_ge hl.le]
      · simp [row, h, Ne.symm h, hl, not_lt_of_ge hl.le, hsym]
  let M := Submodule.span ℤ (Set.range (generator (g := g) (R := ℤ)))
  have gen (v : Ix g → ℤ) : generator v ∈ M := Submodule.subset_span ⟨v,rfl⟩
  rw [dec, Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  simp only [add_mul, sub_mul, Matrix.smul_mul]
  exact M.add_mem (M.smul_mem _ (gen _)) (M.sub_mem (M.sub_mem (gen _) (gen _)) (gen _))

theorem rank_one_lattice (g : ℕ) (X : Sq g ℤ) :
    hamiltonian X ↔ X ∈ Submodule.span ℤ (Set.range (generator (g := g) (R := ℤ))) := by
  constructor
  · intro h
    let S := -(X*form g ℤ)
    have hs : Sᵀ = S := by
      dsimp [S]
      rw [transpose_mul, form_transpose, ← form_conj X h]
      simp [← Matrix.mul_assoc]
    have he : S*form g ℤ = X := by simp [S, mul_form_form]
    exact he ▸ symm_span S hs
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => obtain ⟨v,rfl⟩ := hx; exact generator_hamiltonian v
    | zero => simp [hamiltonian]
    | add x y hx hy px py =>
      unfold hamiltonian at *
      rw [transpose_add, add_mul, mul_add]
      linear_combination (norm := abel) px + py
    | smul k x hx px =>
      unfold hamiltonian at *
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, px, smul_zero]

theorem level_transvections {g : ℕ} (v : Ix g → ℤ) :
    let X := generator v
    let T := 1 + (3:ℤ) • X
    hamiltonian X ∧ X^2 = 0 ∧ Tᵀ * form g ℤ * T = form g ℤ ∧ (T-1)^2 = 0 := by
  let X := generator v
  have ham : Xᵀ*form g ℤ + form g ℤ*X = 0 := generator_hamiltonian v
  have isot : v ⬝ᵥ (form g ℤ *ᵥ v) = 0 := by
    have he := Matrix.dotProduct_transpose_mulVec (form g ℤ) v v
    rw [form_transpose, neg_mulVec, dotProduct_neg] at he
    omega
  have nil : X*X = 0 := by
    let col := Matrix.replicateCol Unit v
    have rep : outer v = col*colᵀ := by ext i j; simp [col,outer,Matrix.mul_apply]
    have z : colᵀ*form g ℤ*col = 0 := by
      ext i j
      change _ = (0:ℤ)
      rw [Matrix.dotProduct_mulVec] at isot
      exact isot
    change (outer v*form g ℤ)*(outer v*form g ℤ) = 0
    rw [rep]
    calc
      _ = col*(colᵀ*form g ℤ*col)*colᵀ*form g ℤ := by simp only [Matrix.mul_assoc]
      _ = 0 := by simp [z]
  have van : Xᵀ*form g ℤ*X = 0 := by
    rw [eq_neg_of_add_eq_zero_left ham]
    simp [Matrix.mul_assoc, nil]
  refine ⟨ham, by simpa [pow_two] using nil, ?_, ?_⟩
  · change (1+(3:ℤ) • X)ᵀ * form g ℤ * (1+(3:ℤ) • X) = _
    simp only [transpose_add, transpose_one, transpose_smul, add_mul, mul_add, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, van, smul_zero]
    rw [eq_neg_of_add_eq_zero_left ham]
    module
  · change ((1 + (3:ℤ) • X) - 1)^2 = 0
    simp only [add_sub_cancel_left, pow_two, Matrix.smul_mul, Matrix.mul_smul, nil, smul_zero]


end Siegel

