/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. -/
module
public import Siegel.Basic

@[expose] public section
noncomputable section
namespace Siegel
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

