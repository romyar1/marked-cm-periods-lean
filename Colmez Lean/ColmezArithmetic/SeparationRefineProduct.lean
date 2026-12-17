import ColmezArithmetic.SeparationRefineTensor

/-!
# Forming the periodic frame before specialization to a CM type
-/
noncomputable section
open New New.Variety CategoryTheory AlgebraicGeometry CommRingCat
namespace Colmez.Vacuum.AnalyticFrame
variable {V : Type} [FinComplexSpace V] {X : Scheme.{0}} {I : Type}
    {p : V → (Spec (of ℂ) ⟶ X)} {L : LineBundle X I} (F : AnalyticFrame p L)
    {Λ : Submodule ℤ V} {a : V → V → ℂ} (f : X ⟶ X) (d : V →L[ℂ] V)

theorem pull_transforms (he : ∀ z, p z ≫ f = p (d z)) (hm : ∀ l ∈ Λ, d l ∈ Λ)
    (h : F.Transforms Λ a) :
    (F.pull f d he).Transforms Λ (fun l z => a (d l) (d z)) := by
  intro l hl z j hj
  change F.value (d (z+l)) j = _
  rw [map_add]
  exact h _ (hm _ hl) _ _ ((pull_inside f d he).mp hj)

set_option maxHeartbeats 900000 in
theorem quotient_frame (g h : X ⟶ X) (hf : ∀ z, p z ≫ f = p (d z))
    (hg : ∀ z, p z ≫ g = p (z + d z)) (hh : ∀ z, p z ≫ h = p 0)
    (hd : ∀ l ∈ Λ, d l ∈ Λ) (hF : F.Transforms Λ a)
    (he : ∀ l ∈ Λ, ∀ z, a (l + d l) (z + d z) = a l z * a l z * a (d l) (d z))
    (hn : ∀ l ∈ Λ, ∀ z, a l z ≠ 0) :
    ∃ G : AnalyticFrame p (((L.pull g).mul ((L.pull h).mul (L.pull h))).mul
        (((L.mul L).mul (L.pull f)).inv)),
      G.Transforms Λ (fun _ _ => 1) ∧ ∀ z i,
        G.value z ((i,(i,i)),((i,i),i)) = F.value (z + d z) i *
          (F.value 0 i * F.value 0 i) * (F.value z i * F.value z i * F.value (d z) i)⁻¹ := by
  let b := ContinuousLinearMap.id ℂ V + d
  let Z := F.pull (q := p) h 0 hh
  have hZ : Z.Transforms Λ (fun _ _ => 1) := by
    intro l _ z i _
    exact (one_mul _).symm
  have hY := F.pull_transforms f d hf hd hF
  have hX := F.pull_transforms g b hg (fun l hl => add_mem hl (hd l hl)) hF
  refine ⟨_,(hX.mul (hZ.mul hZ)).quotient ((hF.mul hF).mul hY) ?_ ?_,fun _ _ => rfl⟩
  · intro l hl z
    simp only [mul_one]
    exact he l hl z
  · intro l hl z
    exact mul_ne_zero (mul_ne_zero (hn l hl z) (hn l hl z)) (hn _ (hd l hl) _)

end Colmez.Vacuum.AnalyticFrame
