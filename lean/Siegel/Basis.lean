/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Siegel.Lattice
public import Mathlib.Data.Sym.Card

@[expose] public section
noncomputable section
namespace Siegel
open Matrix
open scoped Matrix

def integralLattice (g : ℕ) := Submodule.span ℤ (Set.range (generator (g := g) (R := ℤ)))
def symmetricEntries {g : ℕ} (c : Sym2 (Ix g) → ℤ) : Sq g ℤ := fun i j => c s(i,j)
def extract {g : ℕ} (X : Sq g ℤ) := -(X*form g ℤ)

theorem extract_symmetric {g : ℕ} (X : Sq g ℤ) (hx : hamiltonian X) : (extract X)ᵀ = extract X := by
  dsimp [extract]
  rw [transpose_mul, form_transpose, ← form_conj X hx]
  simp [← Matrix.mul_assoc]

/-- Unordered pairs index the independent entries of the symmetric matrix -XJ. -/
def latticeCoordinates (g : ℕ) : (Sym2 (Ix g) → ℤ) ≃ₗ[ℤ] integralLattice g where
  toFun c := ⟨symmetricEntries c * form g ℤ, (rank_one_lattice _ _).mp <| symmetric_times_form _ (by
    ext i j; change c s(j,i) = c s(i,j); rw [Sym2.eq_swap])⟩
  invFun X := Sym2.lift ⟨extract (g := g) X.val, fun i j => congrFun (congrFun
    (extract_symmetric (g := g) X.val ((rank_one_lattice g X.val).mpr X.property)) j) i⟩
  left_inv c := by
    funext q
    induction q using Sym2.inductionOn with
    | _ i j => change (-(symmetricEntries c*form g ℤ*form g ℤ)) i j = c s(i,j)
               rw [mul_form_form,neg_neg]; rfl
  right_inv X := by
    apply Subtype.ext
    change (-(X.val * form g ℤ)) * form g ℤ = X.val
    simp [mul_form_form]
  map_add' u v := by apply Subtype.ext; exact add_mul _ _ _
  map_smul' k u := by
    apply Subtype.ext
    change (k • symmetricEntries u) * form g ℤ = k • (symmetricEntries u * form g ℤ)
    exact Matrix.smul_mul _ _ _

def integralBasis (g : ℕ) : Module.Basis (Sym2 (Ix g)) ℤ (integralLattice g) :=
  (Pi.basisFun ℤ _).map (latticeCoordinates g)

theorem integral_rank (g : ℕ) : Module.finrank ℤ (integralLattice g) = g*(2*g+1) := by
  rw [← (latticeCoordinates g).finrank_eq, Module.finrank_fintype_fun_eq_card, Sym2.card, Nat.choose_two_right]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_cancel]
  rw [show (g+g+1)*(g+g) = (g*(2*g+1))*2 by ring, Nat.mul_div_cancel _ (by decide)]

def pairMatrix {g : ℕ} (q : Sym2 (Ix g)) : Sq g ℤ := fun i j => if s(i,j) = q then 1 else 0

theorem integral_basis_matrix {g : ℕ} (q : Sym2 (Ix g)) :
    ((integralBasis g q : integralLattice g) : Sq g ℤ) = pairMatrix q * form g ℤ := by
  change symmetricEntries ((Pi.basisFun ℤ _) q) * form g ℤ = _
  congr 1
  ext i j
  simp [symmetricEntries, pairMatrix, Pi.basisFun_apply, Pi.single_apply]

theorem bracket_closed {g : ℕ} (X Y : Sq g ℤ) (hx : hamiltonian X) (hy : hamiltonian Y) :
    hamiltonian (bracket X Y) := by
  have rev (A B : Sq g ℤ) (ha : hamiltonian A) (hb : hamiltonian B) :
      (A*B)ᵀ * form g ℤ = form g ℤ * B * A := by
    have a := eq_neg_of_add_eq_zero_left ha
    have b := eq_neg_of_add_eq_zero_left hb
    rw [transpose_mul, Matrix.mul_assoc, a, mul_neg, ← Matrix.mul_assoc, b, neg_mul, neg_neg]
  unfold hamiltonian bracket
  rw [transpose_sub, sub_mul, rev X Y hx hy, rev Y X hy hx, mul_sub]
  simp only [Matrix.mul_assoc]
  abel

private theorem form_entry_bound {g : ℕ} (i j : Ix g) : |form g ℤ i j| ≤ 1 := by
  rcases i with i|i <;> rcases j with j|j <;> simp [form, Matrix.one_apply] <;> split <;> norm_num

private theorem pair_entry_bound {g : ℕ} (q r : Sym2 (Ix g)) (i j : Ix g) :
    |(pairMatrix q * form g ℤ * pairMatrix r) i j| ≤ 1 := by
  classical
  have inj (u a b : Ix g) (h : s(u,a) = s(u,b)) : a = b := by
    simp at h
    rcases h with h | ⟨h,k⟩ <;> simp_all
  by_cases hq : ∃ a, s(i,a) = q
  · obtain ⟨a,rfl⟩ := hq
    have row (b : Ix g) : (pairMatrix s(i,a) * form g ℤ) i b = form g ℤ a b := by
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · simp [pairMatrix]
      · intro k _ hk
        simp only [pairMatrix, if_neg (fun e => hk (inj i k a e)), zero_mul]
      · simp
    rw [Matrix.mul_apply]
    simp only [row]
    by_cases hr : ∃ b, s(b,j) = r
    · obtain ⟨b,rfl⟩ := hr
      rw [Finset.sum_eq_single b]
      · simpa [pairMatrix] using form_entry_bound a b
      · intro k _ hk
        have ne : s(k,j) ≠ s(b,j) := by
          rw [@Sym2.eq_swap _ k j, @Sym2.eq_swap _ b j]
          exact fun e => hk (inj _ _ _ e)
        simp [pairMatrix,ne]
      · simp
    · push Not at hr
      simp [pairMatrix,hr]
  · push Not at hq
    simp [Matrix.mul_apply, pairMatrix, hq]

/-- The coordinates of every basis bracket are integral and bounded by two. -/
theorem structure_constant_bound {g : ℕ} (q r : Sym2 (Ix g)) (i j : Ix g) :
    let X : Sq g ℤ := integralBasis g q
    let Y : Sq g ℤ := integralBasis g r
    |extract (bracket X Y) i j| ≤ 2 := by
  dsimp only
  rw [integral_basis_matrix, integral_basis_matrix]
  have e : extract (bracket (pairMatrix q * form g ℤ) (pairMatrix r * form g ℤ)) =
      pairMatrix q * form g ℤ * pairMatrix r - pairMatrix r * form g ℤ * pairMatrix q := by
    simp only [bracket, extract, sub_mul, ← Matrix.mul_assoc, mul_form_form]; abel
  rw [e]
  exact (abs_sub _ _).trans (by linarith [pair_entry_bound q r i j, pair_entry_bound r q i j])

/-- In the integral basis, every bracket has an explicit expansion with all coefficients of size at most two. -/
theorem bounded_bracket_expansion {g : ℕ} (q r : Sym2 (Ix g)) :
    ∃ c : Sym2 (Ix g) → ℤ,
      bracket ((integralBasis g q).val) ((integralBasis g r).val) =
        ∑ k, c k • (integralBasis g k).val ∧ ∀ k, |c k| ≤ 2 := by
  let X := integralBasis g q
  let Y := integralBasis g r
  let Z : integralLattice g := ⟨bracket X.val Y.val, (rank_one_lattice _ _).mp
    (bracket_closed _ _ ((rank_one_lattice _ _).mpr X.property) ((rank_one_lattice _ _).mpr Y.property))⟩
  refine ⟨fun k => (integralBasis g).repr Z k, ?_, ?_⟩
  · have e := congrArg (fun x : integralLattice g => x.val) ((integralBasis g).sum_repr Z)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using e.symm
  · intro k
    induction k using Sym2.inductionOn with
    | _ i j =>
      have e : (integralBasis g).repr Z s(i,j) =
          (latticeCoordinates g).symm Z s(i,j) := Pi.basisFun_repr _ _ _ _
      change |(integralBasis g).repr Z s(i,j)| ≤ 2
      rw [e]
      exact structure_constant_bound q r i j

end Siegel
