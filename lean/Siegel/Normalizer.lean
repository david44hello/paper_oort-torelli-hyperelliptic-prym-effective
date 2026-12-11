/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Siegel.Lattice

@[expose] public section
noncomputable section
namespace Siegel
open Matrix
open scoped Matrix

/-- A level-three integral matrix and its negative have distinct unipotent behavior. -/
theorem negative_lift_not_unipotent {g : ℕ} (hg : 0 < g) (A : Sq g ℤ)
    (h : ∀ i j, (3:ℤ) ∣ (A-1) i j) (k : ℕ) : (-A-1)^k ≠ 0 := by
  let reduce : Sq g ℤ →+* Sq g (ZMod 3) := (Int.castRingHom (ZMod 3)).mapMatrix
  have red : reduce A = 1 := by
    apply sub_eq_zero.mp
    rw [← reduce.map_one, ← map_sub]
    ext i j
    obtain ⟨m,hm⟩ := h i j
    change (( (A-1) i j : ℤ) : ZMod 3) = 0
    rw [hm, Int.cast_mul]
    simp only [Int.cast_ofNat, show (3 : ZMod 3) = 0 by decide, zero_mul]
  have one3 : (-1-1 : Sq g (ZMod 3)) = 1 := by
    ext i j
    by_cases h : i=j
    · subst j; simp; decide
    · simp [Matrix.one_apply_ne h]
  intro pow
  have eq := congrArg reduce pow
  simp only [map_pow, map_sub, map_neg, map_one, map_zero, red, one3, one_pow] at eq
  let j : Ix g := Sum.inl ⟨0,hg⟩
  have e := congrFun (congrFun eq j) j
  simpa using e

/-- A linear operation integral on the rank-one generators is integral on the full lattice. -/
theorem integrality_by_transvections {g : ℕ} (φ : Sq g ℤ →ₗ[ℤ] Sq g ℚ)
    (hφ : ∀ v, ∃ B : Sq g ℤ, φ (generator v) = B.map (Int.cast : ℤ → ℚ))
    (X : Sq g ℤ) (hx : hamiltonian X) : ∃ B : Sq g ℤ, φ X = B.map (Int.cast : ℤ → ℚ) := by
  have mem := (rank_one_lattice g X).mp hx
  clear hx
  induction mem using Submodule.span_induction with
  | mem x h => obtain ⟨v,rfl⟩ := h; exact hφ v
  | zero => exact ⟨0,by ext; simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := jh
    exact ⟨B+C, by rw [map_add,hB,hC]; ext; simp⟩
  | smul a x _ ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨a • B,?_⟩
    rw [map_smul,hB]
    ext i j
    change a • (B i j : ℚ) = ((a • B i j : ℤ) : ℚ)
    simp [zsmul_eq_mul]
end Siegel
