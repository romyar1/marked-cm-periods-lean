import ColmezArithmetic.TateCubicalChart

/-!
# The prescribed map of a polarized analytic chart

The torus coordinates are fixed before selecting a geometric chart.
CM-linearity can be checked on this map and transferred to any of
its geometric realizations.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Vacuum
variable {K : Type} [Field K]

def SignedAxes (M : CubicalFibreModel (Spec (of (𝓞 K)))) (η : K →+* ℂ)
    (E : Type) [Field E] [CMType E] [WeilData E]
    (f : TorusSpace E →+ (Over.mk (complexBase η) ⟶ M.group)) : Prop :=
  ∃ C : GeometricFibreChart η M E,
    markedExpMap (σ := η) (M := M) C.uniformization = f

variable {M : CubicalFibreModel (Spec (of (𝓞 K)))} {η : K →+* ℂ}
    {E : Type} [Field E] [CMType E] [WeilData E] [ModuleObj (𝓞 E) M.group]
    {f : TorusSpace E →+ (Over.mk (complexBase η) ⟶ M.group)}

theorem SignedAxes.marked (H : SignedAxes M η E f)
    (act : ∀ (b : 𝓞 E) z, f (diagonal b z) = b • f z) :
    ∃ C : GeometricFibreChart η M E, C.IsCMMarked ∧
      markedExpMap (σ := η) (M := M) C.uniformization = f := by
  obtain ⟨C,h⟩ := H
  refine ⟨C,?_,h⟩
  intro b z
  rw [h]
  exact act b z

end Colmez.Vacuum
