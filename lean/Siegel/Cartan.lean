/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Siegel.Basic

@[expose] public section
noncomputable section
namespace Siegel
open Matrix Polynomial
open scoped Matrix BigOperators Polynomial
theorem cartan_stripping {n : ℕ} (A K : Matrix (Fin n) (Fin n) ℝ)
    (hc : A^3 = -A) (hp : (-(K*(1+(2:ℝ) • A^2))).PosDef) :
    K.det ≠ 0 ∧ (1+(2:ℝ) • A^2)^2 = 1 ∧
    (∀ x ≠ 0, A *ᵥ x = 0 → x ⬝ᵥ (K *ᵥ x) < 0) ∧
    (∀ x ≠ 0, A^2 *ᵥ x = -x → 0 < x ⬝ᵥ (K *ᵥ x)) ∧
    ∀ V : Submodule ℝ (Fin n → ℝ), (∀ x ∈ V, A *ᵥ x ∈ V) →
      (∀ x ∈ V, x ⬝ᵥ (K *ᵥ x) ≤ 0) → ∀ x ∈ V, A *ᵥ x = 0 := by
  let B := 1+(2:ℝ) • A^2
  have hd : K.det ≠ 0 := by
    intro e
    have hn := hp.det_pos
    rw [Matrix.det_neg, Matrix.det_mul, e, zero_mul, mul_zero] at hn
    exact lt_irrefl _ hn
  have h4 : A^2*A^2 = -A^2 := by
    calc
      _ = A^3*A := by noncomm_ring
      _ = _ := by rw [hc,neg_mul,pow_two]
  have invol : B^2 = 1 := by
    dsimp [B]
    simp only [pow_two, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul] at *
    rw [h4]
    module
  have val (x : Fin n → ℝ) (hx : x ≠ 0) := hp.dotProduct_mulVec_pos hx
  have vals (x : Fin n → ℝ) (hx : x ≠ 0) : 0 < -(x ⬝ᵥ (K *ᵥ (B *ᵥ x))) := by
    simpa only [star_trivial, B, neg_mulVec, dotProduct_neg, mulVec_mulVec] using val x hx
  have negSpace (x : Fin n → ℝ) (hx : x ≠ 0) (he : A^2 *ᵥ x = -x) : 0 < x ⬝ᵥ (K *ᵥ x) := by
    have eq : B *ᵥ x = -x := by
      simp [B, Matrix.add_mulVec, Matrix.smul_mulVec, he, two_smul]
    simpa [eq, Matrix.mulVec_neg, dotProduct_neg] using vals x hx
  refine ⟨hd,invol,?_,negSpace,?_⟩
  · intro x hx he
    have h2 : A^2 *ᵥ x = 0 := by rw [pow_two, ← mulVec_mulVec, he, mulVec_zero]
    have eq : B *ᵥ x = x := by simp [B, Matrix.add_mulVec, Matrix.smul_mulVec, h2]
    simpa [eq, Matrix.mulVec_neg, dotProduct_neg] using vals x hx
  · intro V stab nonpos x hx
    by_contra h
    have he : A^2 *ᵥ (A *ᵥ x) = -(A *ᵥ x) := by
      rw [mulVec_mulVec, ← pow_succ, hc, neg_mulVec]
    exact (not_lt_of_ge (nonpos _ (stab _ hx))) (negSpace _ h he)

theorem symplectic_cartan (g : ℕ) :
    hamiltonian (basePoint g) ∧ (basePoint g)^2 = (-(1/4) : ℝ) • 1 ∧
    (∀ X, bracket (basePoint g) (bracket (basePoint g) (bracket (basePoint g) X)) =
      -bracket (basePoint g) X) ∧
    ∀ X : Sq g ℝ, hamiltonian X →
      X + (2:ℝ) • bracket (basePoint g) (bracket (basePoint g) X) = -Xᵀ ∧
      (X ≠ 0 → 0 < -(X*(X + (2:ℝ) • bracket (basePoint g) (bracket (basePoint g) X))).trace) := by
  let F := form g ℝ
  have ff : F*F = -1 := form_sq
  have xff (Y : Sq g ℝ) : Y*F*F = -Y := mul_form_form Y
  have twice (X : Sq g ℝ) : bracket (basePoint g) (bracket (basePoint g) X) =
      (-(1/2):ℝ) • (X+F*X*F) := by
    simp only [bracket, basePoint, ← show F = form g ℝ from rfl, mul_sub, sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, ff, xff, neg_one_mul]
    module
  have conjug (X : Sq g ℝ) : F*bracket (basePoint g) X*F = bracket (basePoint g) X := by
    have one (Y : Sq g ℝ) : F*(F*Y)*F = -(Y*F) := by
      rw [← Matrix.mul_assoc F F Y, ff, neg_one_mul, neg_mul]
    have two (Y : Sq g ℝ) : F*(Y*F)*F = -(F*Y) := by rw [← Matrix.mul_assoc F Y F, xff]
    simp only [bracket, basePoint, ← show F = form g ℝ from rfl, mul_sub, sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, one, two]
    module
  refine ⟨?_,?_,?_,?_⟩
  · simp [hamiltonian, basePoint, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
  · simp only [basePoint, pow_two, Matrix.smul_mul, Matrix.mul_smul, form_sq, smul_neg, smul_smul]
    norm_num
  · intro X
    rw [twice, conjug]
    module
  · intro X hX
    have eq : X + (2:ℝ) • bracket (basePoint g) (bracket (basePoint g) X) = -Xᵀ := by
      rw [twice, show F*X*F = Xᵀ from form_conj X hX]
      module
    refine ⟨eq,?_⟩
    intro hx
    rw [eq, mul_neg, Matrix.trace_neg, neg_neg]
    have pos := (Matrix.posSemidef_self_mul_conjTranspose X).trace_nonneg
    have nz := (Matrix.trace_mul_conjTranspose_self_eq_zero_iff (A := X)).not.mpr hx
    exact lt_of_le_of_ne (by simpa using pos) (by simpa [eq_comm] using nz)


end Siegel

