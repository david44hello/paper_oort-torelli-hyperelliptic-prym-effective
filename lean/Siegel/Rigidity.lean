/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Siegel.Basic

@[expose] public section
noncomputable section
namespace Siegel
open Matrix Polynomial
open scoped Matrix BigOperators Polynomial
private theorem outer_test {g : ℕ} {R : Type*} [CommRing R] (A : Sq g R) (v : Ix g → R)
    (h : A*generator v*(-(form g R*Aᵀ*form g R)) = generator v) : outer (A *ᵥ v) = outer v := by
  rw [conjugate_generator] at h
  simpa only [generator, mul_form_form, neg_inj] using congrArg (fun Z : Sq g R => Z*form g R) h

private theorem outer_rigidity {g : ℕ} (A : Sq g (ZMod 3))
    (h : ∀ v, outer (A *ᵥ v) = outer v) : A = 1 ∨ A = -1 := by
  classical
  have column (j i k : Ix g) := congrFun (congrFun (h (Pi.single j 1)) i) k

  have off (i j : Ix g) (hne : i ≠ j) : A i j = 0 := by
    have e := column j i i
    simpa [outer, Matrix.mulVec_single, Pi.single_eq_of_ne hne, hne] using e
  have sq (j : Ix g) : A j j ^2 = 1 := by simpa [outer, Matrix.mulVec_single, pow_two] using column j j j
  have row (i : Ix g) : (A *ᵥ (fun _ => 1)) i = A i i := by
    simp only [Matrix.mulVec, dotProduct, mul_one]
    rw [Finset.sum_eq_single i]
    · intro b _ hb
      exact off i b (Ne.symm hb)
    · simp
  have couples (i j : Ix g) : A i i * A j j = 1 := by
    simpa only [outer, row, mul_one] using congrFun (congrFun (h (fun _ => 1)) i) j
  cases isEmpty_or_nonempty (Ix g) with
  | inl he => exact Or.inl (Subsingleton.elim _ _)
  | inr hn =>
    obtain ⟨j⟩ := hn
    have sign : A j j = 1 ∨ A j j = -1 := sq_eq_one_iff.mp (sq j)
    rcases sign with e | e
    · left; ext i k
      by_cases hik : i = k
      · subst k; simpa [e] using couples i j
      · simp [off _ _ hik, Matrix.one_apply_ne hik]
    · right; ext i k
      by_cases hik : i = k
      · subst k
        have := couples i j
        rw [e, mul_neg_one] at this
        simpa using congrArg Neg.neg this
      · simp [off _ _ hik, Matrix.one_apply_ne hik]

theorem primitive_similitude {g : ℕ} (A : Sq g ℤ) (m : ℤ) (hm : 0 < m)
    (primitive : ∀ p : ℕ, p.Prime → ∃ i j, ¬(p:ℤ) ∣ A i j)
    (similitude : Aᵀ * form g ℤ * A = m • form g ℤ)
    (integral : ∀ X, hamiltonian X → ∃ Y : Sq g ℤ,
      A*X*(-(form g ℤ * Aᵀ * form g ℤ)) = m • Y) :
    m = 1 ∧ Aᵀ * form g ℤ * A = form g ℤ ∧ IsUnit A.det := by
  have divis (i j : Ix g) : m ∣ (A i j)^2 := by
    let v : Ix g → ℤ := Pi.single j 1
    obtain ⟨Y,hy⟩ := integral _ (generator_hamiltonian v)
    rw [conjugate_generator] at hy
    have e := congrArg (fun Z : Sq g ℤ => Z * (-form g ℤ)) hy
    simp only [generator, mul_neg, mul_form_form, neg_neg, Matrix.smul_mul] at e
    refine ⟨(Y*(-form g ℤ)) i i, ?_⟩
    have ee := congrFun (congrFun e i) i
    change outer (A *ᵥ v) i i = -(m * (Y * form g ℤ) i i) at ee
    simpa [outer, v, Matrix.mulVec_single, pow_two] using ee
  have hm1 : m = 1 := by
    by_contra hn
    have hnat : m.natAbs ≠ 1 := by
      have := Int.natAbs_of_nonneg hm.le
      omega
    let p := m.natAbs.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hnat
    have hd : (p:ℤ) ∣ m := by
      exact_mod_cast (Int.natCast_dvd.mpr (Nat.minFac_dvd m.natAbs))
    obtain ⟨i,j,hij⟩ := primitive p hp
    exact hij ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (hd.trans (divis i j)))
  rw [hm1, one_smul] at similitude
  refine ⟨hm1, similitude, ?_⟩
  have inv : (-(form g ℤ*Aᵀ*form g ℤ))*A = 1 := by
    rw [neg_mul, Matrix.mul_assoc (form g ℤ * Aᵀ), Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, similitude, form_sq, neg_neg]
  have det := congrArg Matrix.det inv
  rw [Matrix.det_mul, Matrix.det_one] at det
  exact isUnit_iff_exists_inv'.mpr ⟨_,det⟩

theorem level_three_kernel {g : ℕ} (A : Sq g (ZMod 3)) (hA : Aᵀ * form g _ * A = form g _) :
    (∀ X : Sq g (ZMod 3), hamiltonian X → A*X*(-(form g _ * Aᵀ * form g _)) = X) ↔
    A = 1 ∨ A = -1 := by
  constructor
  · intro h
    exact outer_rigidity A (fun v => outer_test A v (h _ (generator_hamiltonian v)))
  · rintro (rfl | rfl) X _
    · simp [form_sq]
    · simp [form_sq]


end Siegel

