import ColmezArithmetic.SeesawPairs
import ColmezArithmetic.SeesawSplit

/-!
# Two consecutive integrals with a reindexed compact block

The compact coefficient may be written in any order of its coordinates.
Agreement just on the definite subgroup suffices. At odd string length,
the unipotent transformation law extends this agreement to the entire
Bessel group, before any support restriction on the outer arguments.
-/
noncomputable section
open New New.Grading New.Space NumberField Function
namespace Colmez.Seesaw

section Odd
variable {E ι X : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι]
  [Fintype X] [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
  (Y : Grading V N X s)

theorem agree_of_levi (ho : Odd s) {W W' : Y.besselGroup → ℂ}
    (hw : Y.IsEquivariant W) (hw' : Y.IsEquivariant W')
    (he : ∀ g : G E (1 : X → ℤˣ), W ⟨Y.inclX g, Y.inclX_mem_besselGroup g⟩ =
      W' ⟨Y.inclX g, Y.inclX_mem_besselGroup g⟩) : W = W' := by
  funext γ
  obtain ⟨r,hr⟩ := γ
  obtain ⟨u,hu,g,rfl⟩ := Y.exists_unipotent_mul_inclX hr
  let t : Y.besselGroup := ⟨u,Y.unipotent_le_besselGroup hu⟩
  let a : Y.besselGroup := ⟨Y.inclX g,Y.inclX_mem_besselGroup g⟩
  exact (hw.unipotent_mul t (Y.hasDegreeGe_two_of_odd ho hu) a).trans
    ((congrArg (_ * ·) (he g)).trans (hw'.unipotent_mul t (Y.hasDegreeGe_two_of_odd ho hu) a).symm)

end Odd

variable {E : Type} [Field E] [CMType E] [WeilData E] (R : AnalyticRow E)
    {M H : ℕ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    (W : ∀ j (hj : 2*j ≤ R.len), H j → M j → (R.grading (2*j) hj).besselGroup → ℂ)
    (L : ∀ j, (∀ i, Gf E (R.Y i)) → M j →ₗ[ℂ] M (j+1))

def AnalyticRow.InteriorPairs : Prop :=
  ∀ j (hj : 2*(j+1) ≤ R.len) ξ (t : H j), ∃ t' : H (j+1), ∀ y v g,
    R.pairOn ξ y j hj (W j (by omega) t v) g =
      W (j+1) hj t' (L j y v)
        ⟨(R.grading (2*(j+1)) hj).inclX g, (R.grading (2*(j+1)) hj).inclX_mem_besselGroup g⟩

def AnalyticRow.EvenOn (t₀ : H 0) : Prop :=
  ∀ j (hj : 2*j ≤ R.len) (ξ : ∀ i, GInf E (R.signs i)), ∃ t : H j, ∀ y v,
    (withSource R (W 0 (by simp) t₀ v)).unfoldStageOn ξ y (2*j) hj =
      W j hj t (chain L y j v)

theorem even_on_of_pairs (ho : Odd R.len)
    (hw : ∀ j (hj : 2*j ≤ R.len) t v, (R.grading (2*j) hj).IsEquivariant (W j hj t v))
    (hp : R.InteriorPairs W L) (t₀ : H 0) : R.EvenOn W L t₀ := by
  intro j hj ξ
  induction j with
  | zero => exact ⟨t₀,fun _ _ ↦ rfl⟩
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih (by omega)
    obtain ⟨u,hu⟩ := hp j hj ξ t
    refine ⟨u,fun y v ↦ ?_⟩
    have hs : Odd (R.len - 2*(j+1)) := by
      obtain ⟨n,hn⟩ := ho
      exact ⟨n-(j+1),by omega⟩
    refine agree_of_levi _ hs (row_equivariant (withSource R (W 0 (by simp) t₀ v))
      ξ y (hw 0 _ t₀ v) _ hj) (hw _ _ _ _) ?_
    intro g
    have h := hu y (chain L y j v) g
    rw [← ht y v] at h
    exact h

end Colmez.Seesaw
