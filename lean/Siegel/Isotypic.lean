/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Siegel.Basic

@[expose] public section
noncomputable section
namespace Siegel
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


end Siegel

