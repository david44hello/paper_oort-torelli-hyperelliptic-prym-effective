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



open Matrix Polynomial
open scoped Matrix BigOperators Polynomial
private theorem index_of_annihilator {n d : ℕ} (W : AddSubgroup (Fin n → ℤ))
    (hd : d ≠ 0) (h : ∀ x : Fin n → ℤ, d • x ∈ W) :
    W.index ≠ 0 ∧ W.index ∣ d^n := by
  have leW : (nsmulAddMonoidHom (α := Fin n → ℤ) d).range ≤ W := by
    rintro _ ⟨x,rfl⟩
    exact h x
  have hv := AddSubgroup.index_dvd_of_le leW
  rw [AddSubgroup.index_range_nsmul] at hv
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hv
  exact ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero _ hd) hv,hv⟩

theorem resultant_lattice {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (f h : ℤ[X])
    (hf : 0 < f.natDegree) (hh : 0 < h.natDegree) (hc : T.charpoly = f*h)
    (hr : f.resultant h ≠ 0) :
    let R := f.resultant h
    let W := (aeval T f).mulVecLin.ker.toAddSubgroup ⊔ (aeval T h).mulVecLin.ker.toAddSubgroup
    (∃ P Q : Matrix (Fin n) (Fin n) ℤ, P+Q = R • 1 ∧ P*Q = 0 ∧ Q*P = 0 ∧
      P^2 = R • P ∧ Q^2 = R • Q ∧ aeval T f * P = 0 ∧ aeval T h * Q = 0) ∧
    W.index ≠ 0 ∧ W.index ∣ R.natAbs^n := by
  classical
  let R := f.resultant h
  obtain ⟨p,q,_,_,bz⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f h le_rfl le_rfl (Or.inl hf.ne')
  let P := aeval T (h*q)
  let Q := aeval T (f*p)
  have zero (b : ℤ[X]) : aeval T ((f*h)*b) = 0 := by
    rw [← hc, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  have sum : P+Q = R • 1 := by
    change aeval T (h*q) + aeval T (f*p) = _
    rw [← map_add, add_comm, bz, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  have PQ : P*Q = 0 := by
    change aeval T (h*q) * aeval T (f*p) = _
    rw [← map_mul, show h*q*(f*p) = f*h*(q*p) by ring, zero]
  have QP : Q*P = 0 := by
    change aeval T (f*p) * aeval T (h*q) = _
    rw [← map_mul, show f*p*(h*q) = f*h*(p*q) by ring, zero]
  have fp : aeval T f * P = 0 := by
    change aeval T f * aeval T (h*q) = _
    rw [← map_mul, ← mul_assoc, zero]
  have hq : aeval T h * Q = 0 := by
    change aeval T h * aeval T (f*p) = _
    rw [← map_mul, show h*(f*p) = f*h*p by ring, zero]
  have sqP := congrArg (fun Z : Matrix (Fin n) (Fin n) ℤ => Z*P) sum
  have sqQ := congrArg (fun Z : Matrix (Fin n) (Fin n) ℤ => Z*Q) sum
  simp only [add_mul, QP, PQ, add_zero, zero_add, Matrix.smul_mul, one_mul] at sqP sqQ
  refine ⟨⟨P,Q,sum,PQ,QP,by simpa [pow_two] using sqP,by simpa [pow_two] using sqQ,fp,hq⟩,?_⟩
  let W := (aeval T f).mulVecLin.ker.toAddSubgroup ⊔ (aeval T h).mulVecLin.ker.toAddSubgroup
  apply index_of_annihilator W (Int.natAbs_ne_zero.mpr hr)
  intro x
  have ph : P *ᵥ x ∈ (aeval T f).mulVecLin.ker.toAddSubgroup := by
    change (aeval T f) *ᵥ P *ᵥ x = 0
    rw [mulVec_mulVec, fp, zero_mulVec]
  have qh : Q *ᵥ x ∈ (aeval T h).mulVecLin.ker.toAddSubgroup := by
    change (aeval T h) *ᵥ Q *ᵥ x = 0
    rw [mulVec_mulVec, hq, zero_mulVec]
  have mem : R • x ∈ W := by
    have eq := congrArg (fun Z : Matrix (Fin n) (Fin n) ℤ => Z *ᵥ x) sum
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, one_mulVec] at eq
    exact eq ▸ W.add_mem ((show (aeval T f).mulVecLin.ker.toAddSubgroup ≤ W from le_sup_left) ph)
      ((show (aeval T h).mulVecLin.ker.toAddSubgroup ≤ W from le_sup_right) qh)
  change R.natAbs • x ∈ W
  rw [← natCast_zsmul, Int.natCast_natAbs]
  rcases le_total 0 R with hp | hn
  · rwa [abs_of_nonneg hp]
  · simpa [abs_of_nonpos hn] using W.neg_mem mem

theorem isotypic_lattice {n l : ℕ} (P : Fin l → Matrix (Fin n) (Fin n) ℚ)
    (d : Fin l → ℕ) (hd : ∀ i, 0 < d i) (total : ∑ i, P i = 1)
    (integral : ∀ i, ∃ B : Matrix (Fin n) (Fin n) ℤ, B.map (Int.cast : ℤ → ℚ) = (d i) • P i) :
    let W (i : Fin l) : AddSubgroup (Fin n → ℤ) :=
      ((P i).mulVecLin.range.toAddSubgroup).comap (Int.castAddHom ℚ |>.compLeft (Fin n))
    (⨆ i, W i).index ≠ 0 ∧ (⨆ i, W i).index ∣ (Finset.univ.lcm d)^n := by
  classical
  let L := Finset.univ.lcm d
  let W (i : Fin l) := ((P i).mulVecLin.range.toAddSubgroup).comap ((Int.castAddHom ℚ).compLeft (Fin n))
  have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr (fun i _ => (hd i).ne')
  apply index_of_annihilator (⨆ i, W i) hL
  intro x
  choose B hB using integral
  have hdvd (i : Fin l) : d i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
  let y (i : Fin l) := (L/d i) • (B i *ᵥ x)
  let qx : Fin n → ℚ := fun k => (x k : ℚ)
  have images (i : Fin l) (k : Fin n) :
      (y i k : ℚ) = (L:ℚ) * (P i *ᵥ qx) k := by
    have val (j : Fin n) : ((B i k j : ℤ) : ℚ) = (d i : ℚ)*P i k j := congrFun (congrFun (hB i) k) j
    have mul : ((L / d i : ℕ) : ℚ)*(d i : ℚ) = L := by exact_mod_cast Nat.div_mul_cancel (hdvd i)
    change (((L/d i) • ((B i *ᵥ x) k) : ℤ) : ℚ) = _
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Matrix.mulVec_apply_eq_sum, Int.cast_sum, qx]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [val j, ← mul_assoc, ← mul_assoc, mul, mul_assoc]
  have mem (i : Fin l) : y i ∈ W i := by
    change (fun k => (y i k : ℚ)) ∈ (P i).mulVecLin.range
    refine ⟨(L:ℚ) • qx, ?_⟩
    ext k
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] using (images i k).symm
  have eq : ∑ i, y i = L • x := by
    funext k
    apply (Int.cast_injective (α := ℚ))
    have sum : ∑ i, (P i *ᵥ qx) k = qx k := by
      have e := congrArg (fun Z : Matrix (Fin n) (Fin n) ℚ => (Z *ᵥ qx) k) total
      simpa only [Matrix.sum_mulVec, Finset.sum_apply, one_mulVec] using e
    simp only [Finset.sum_apply, Int.cast_sum, images, ← Finset.mul_sum, sum, Pi.smul_apply, nsmul_eq_mul,
      Int.cast_mul, Int.cast_natCast, qx]
  exact eq ▸ (⨆ i, W i).sum_mem (fun i _ => (le_iSup W i) (mem i))



open Matrix Polynomial
open scoped Matrix BigOperators Polynomial
/-- Defect and optimality on an inclusion poset of irreducible subvarieties with special closure. -/
def defect {α : Type*} [PartialOrder α] (dim : α → ℕ) (C : ClosureOperator α) (w : α) :=
  dim (C w) - dim w
def optimal {α : Type*} [PartialOrder α] (dim : α → ℕ) (C : ClosureOperator α) (v w : α) : Prop :=
  w ≤ v ∧ ∀ u, w < u → u ≤ v → defect dim C w < defect dim C u

theorem hodge_generic_optimality {α : Type*} [PartialOrder α] [OrderTop α]
    (dim : α → ℕ) (hm : StrictMono dim) (C : ClosureOperator α) (v : α) (hg : C v = ⊤) :
    (∀ s ≤ v, C s = s → (∀ u, s < u → u ≤ v → C u ≠ u) →
      optimal dim C v s ∧ defect dim C s = 0) ∧
    ∀ w t, w ≤ v → w ≤ t → C t = t → dim v + dim t < dim w + dim ⊤ →
      ∃ u, w ≤ u ∧ u < v ∧ optimal dim C v u ∧ defect dim C u ≤ defect dim C w ∧
        defect dim C w < defect dim C v := by
  have nonneg (w : α) := hm.monotone (C.le_closure w)
  have zero (w : α) : defect dim C w = 0 ↔ C w = w := by
    constructor
    · intro he
      by_contra h
      have ht := hm (lt_of_le_of_ne (C.le_closure w) (Ne.symm h))
      unfold defect at he
      omega
    · intro he
      simp [defect, he]
  constructor
  · intro s hle hs hmax
    have hz := (zero s).2 hs
    refine ⟨⟨hle, fun u hsu huv => ?_⟩, hz⟩
    rw [hz]
    exact Nat.pos_of_ne_zero (fun e => hmax u hsu huv ((zero u).1 e))
  · intro w t hw hwt hct hgap
    have hst : dim (C w) ≤ dim t := hm.monotone (hct ▸ C.monotone hwt)
    have hv := hm.monotone (show v ≤ ⊤ from le_top)
    have hd : defect dim C w < defect dim C v := by
      simp only [defect, hg]
      have := nonneg w
      omega
    have extend (k : ℕ) (a : α) (ha : a ≤ v) (hk : dim v - dim a = k) :
        ∃ u, a ≤ u ∧ optimal dim C v u ∧ defect dim C u ≤ defect dim C a := by
      induction k using Nat.strong_induction_on generalizing a with
      | h k ih =>
        by_cases hopt : optimal dim C v a
        · exact ⟨a, le_rfl, hopt, le_rfl⟩
        have hbad : ¬ ∀ u, a < u → u ≤ v → defect dim C a < defect dim C u :=
          fun good => hopt ⟨ha,good⟩
        push Not at hbad
        obtain ⟨b,hab,hbv,hba⟩ := hbad
        have key : dim v - dim b < k := by have := hm hab; have := hm.monotone hbv; omega
        obtain ⟨u,hbu,hou,hdu⟩ := ih _ key b hbv rfl
        exact ⟨u,hab.le.trans hbu,hou,hdu.trans hba⟩
    obtain ⟨u,hwu,hou,hu⟩ := extend _ w hw rfl
    refine ⟨u,hwu,lt_of_le_of_ne hou.1 ?_,hou,hu,hd⟩
    rintro rfl
    omega


end Siegel
#print axioms Siegel.cartan_stripping
#print axioms Siegel.symplectic_cartan
#print axioms Siegel.rank_one_lattice
#print axioms Siegel.level_transvections
#print axioms Siegel.primitive_similitude
#print axioms Siegel.level_three_kernel
#print axioms Siegel.resultant_lattice
#print axioms Siegel.isotypic_lattice
#print axioms Siegel.hodge_generic_optimality
