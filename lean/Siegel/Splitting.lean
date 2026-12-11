/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Siegel.Isotypic

@[expose] public section
noncomputable section
namespace Siegel
open Matrix Polynomial
open scoped Matrix BigOperators Polynomial

/-- The all-factor resultant bound for the index of the sum of the integral kernel lattices. -/
theorem resultant_family_index {n l : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (f : Fin l → ℤ[X]) (hc : T.charpoly = ∏ i, f i) (hf : ∀ i, 0 < (f i).natDegree)
    (hr : ∀ i, (f i).resultant (∏ j ∈ Finset.univ.erase i, f j) ≠ 0) :
    let L := Finset.univ.lcm (fun i => (f i).resultant (∏ j ∈ Finset.univ.erase i, f j))
    let W := ⨆ i, (aeval T (f i)).mulVecLin.ker.toAddSubgroup
    W.index ≠ 0 ∧ W.index ∣ L.natAbs^n := by
  classical
  let q (i : Fin l) := ∏ j ∈ Finset.univ.erase i, f j
  let R (i : Fin l) := (f i).resultant (q i)
  let L := Finset.univ.lcm R
  have hL : L ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun i _ => hr i
  have factor (i) : f i*q i = T.charpoly := by
    rw [hc]; exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have bez (i) : ∃ a b : ℤ[X], f i*a + q i*b = C (R i) := by
    obtain ⟨a,b,_,_,e⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (f i) (q i)
      le_rfl le_rfl (Or.inl (hf i).ne')
    exact ⟨a,b,e⟩
  choose a b hab using bez
  have dvdL (i) : R i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
  choose c hLmul using dvdL
  let G (i : Fin l) := q i * (b i * C (c i))
  let F := C L - ∑ i, G i
  have dvdF (i : Fin l) : f i ∣ F := by
    have self : f i ∣ C L - G i := by
      refine ⟨a i * C (c i),?_⟩
      rw [hLmul i, map_mul, ← hab i]
      dsimp [G]; ring
    have others : f i ∣ ∑ j ∈ Finset.univ.erase i, G j := by
      apply Finset.dvd_sum
      intro j hj
      have hij : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ _⟩
      have hq : f i ∣ q j := ⟨_, (Finset.mul_prod_erase _ f hij).symm⟩
      exact dvd_mul_of_dvd_left hq _
    convert dvd_sub self others using 1
    dsimp [F]
    rw [← Finset.sum_erase_add _ G (Finset.mem_univ i)]
    abel
  choose u hu using dvdF
  have vanish (w : ℤ[X]) : aeval T (T.charpoly*w) = 0 := by
    rw [map_mul, Matrix.aeval_self_charpoly, zero_mul]
  have fnil : (aeval T F)^l = 0 := by
    have e : F^l = T.charpoly * ∏ i, u i := calc
      _ = ∏ _ : Fin l, F := by simp
      _ = ∏ i, (f i*u i) := Finset.prod_congr rfl (fun i _ => hu i)
      _ = _ := by rw [Finset.prod_mul_distrib, hc]
    rw [← map_pow, e, vanish]
  have Gann (i) : aeval T (f i) * aeval T (G i) = 0 := by
    rw [← map_mul, show f i * G i = T.charpoly * (b i*C (c i)) by rw [← factor i]; dsimp [G]; ring, vanish]
  have FG (i) : aeval T F * aeval T (G i) = 0 := by
    rw [hu i, map_mul]
    calc
      _ = aeval T (u i)*(aeval T (f i)*aeval T (G i)) := by
        rw [← Matrix.mul_assoc, ← map_mul, mul_comm (f i), map_mul]
      _ = 0 := by rw [Gann, mul_zero]
  have fsq : (aeval T F)^2 = L • aeval T F := calc
    _ = aeval T F * (L • 1 - ∑ i, aeval T (G i)) := by
      conv_lhs => rw [pow_two]; rhs; unfold F; rw [map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_sum]
    _ = _ := by simp only [mul_sub, Matrix.mul_smul, Matrix.mul_one, Finset.mul_sum, FG, Finset.sum_const_zero, sub_zero]
  have powers (k : ℕ) : (aeval T F)^(k+1) = L^k • aeval T F := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ _ (k+1), ih, Matrix.smul_mul, ← pow_two, fsq, smul_smul, ← pow_succ]
  have linear : aeval T F = 0 := by
    have e := powers l
    rw [pow_succ, fnil, zero_mul] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ hL)
  have partition : ∑ i, aeval T (G i) = L • 1 := by
    simp only [F, map_sub, map_sum, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, sub_eq_zero] at linear
    exact linear.symm
  let W := ⨆ i, (aeval T (f i)).mulVecLin.ker.toAddSubgroup
  have Wmem (x : Fin n → ℤ) : L • x ∈ W := by
    have e := congrArg (fun Z : Matrix (Fin n) (Fin n) ℤ => Z *ᵥ x) partition
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, one_mulVec] at e
    rw [← e]
    apply W.sum_mem
    intro i _
    apply (show (aeval T (f i)).mulVecLin.ker.toAddSubgroup ≤ W from le_iSup (fun k : Fin l => (aeval T (f k)).mulVecLin.ker.toAddSubgroup) i)
    change aeval T (f i) *ᵥ aeval T (G i) *ᵥ x = 0
    rw [mulVec_mulVec, Gann, zero_mulVec]
  have incl : (nsmulAddMonoidHom (α := Fin n → ℤ) L.natAbs).range ≤ W := by
    rintro _ ⟨x,rfl⟩
    change L.natAbs • x ∈ W
    rw [← natCast_zsmul, Int.natCast_natAbs]
    rcases le_total 0 L with hp | hn
    · simpa [abs_of_nonneg hp] using Wmem x
    · simpa [abs_of_nonpos hn] using W.neg_mem (Wmem x)
  have hd := AddSubgroup.index_dvd_of_le incl
  rw [AddSubgroup.index_range_nsmul] at hd
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hd
  exact ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hL)) hd,hd⟩

end Siegel
