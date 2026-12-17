import ColmezArithmetic.TateCharts
import ColmezArithmetic.TateNormalizedChart
import ColmezArithmetic.TateBaseScale

/-!
# Normalization on the family of complex fibres

This separates the dependence of the polarizer on an embedding from
the dependence of its division points on a lift of that embedding.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Vacuum
variable {K E F : Type} [Field K] [NumberField K] [Field E] [CMType E] [W : WeilData E]
    [Field F] [CMType F] [Algebra F E] {η : K →+* ℂ}
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {f : TorusSpace E →+ (Over.mk (complexBase η) ⟶ M.group)}
    {f' : ∀ ρ : ℂ ≃+* ℂ, TorusSpace (Fibre E ρ) →+
      (Over.mk (complexBase (ρ.toRingHom.comp η)) ⟶ M.group)}

def NormalizedFamily (F : Type) [Field F] [CMType F] [Algebra F E]
    (M : CubicalFibreModel (Spec (of (𝓞 K)))) (η : K →+* ℂ)
    (f : TorusSpace E →+ (Over.mk (complexBase η) ⟶ M.group))
    (f' : ∀ ρ : ℂ ≃+* ℂ, TorusSpace (Fibre E ρ) →+
      (Over.mk (complexBase (ρ.toRingHom.comp η)) ⟶ M.group))
    (hu : UnitCertificate E) : Prop :=
  ∃ q : (K →+* ℂ) → E, (∀ σ, q σ ≠ 0) ∧ q η = 1 ∧ ∀ ρ : ℂ ≃+* ℂ,
    ∃ (D : WeilData (Fibre E ρ)) (T : Tate E ρ) (p : BottomFactor F),
      T.t = algebraMap F E p.t ∧ p.Minimal ∧
      (show E from (T.weil hu).j) * (q (ρ.toRingHom.comp η) * star (q (ρ.toRingHom.comp η))) =
        (show E from D.j) ∧
      ∀ (N : ℕ) (hN : N ≠ 0),
        (f' ρ (rationalImage D ((show Fibre E ρ from (q (ρ.toRingHom.comp η))⁻¹) •
          divisionLift (T.weil hu) hN))).left =
        specMap ρ.toRingHom ≫ (f (halfPoint N (divisionGenerator E hN))).left

set_option maxHeartbeats 1900000 in
theorem normalize_family (hu : UnitCertificate E) (law : M.line.picClass.ParallelogramLaw)
    (C : GeometricFibreChart η M E) (hC : C.IsCMMarked)
    (hf : markedExpMap (σ := η) (M := M) C.uniformization = f)
    (j' : (K →+* ℂ) → E) (hj : j' η = W.j)
    (charts : ∀ ρ : ℂ ≃+* ℂ, ∃ V : WeilData (Fibre E ρ),
      (show E from V.j) = j' (ρ.toRingHom.comp η) ∧
      letI := V
      SignedAxes M (ρ.toRingHom.comp η) (Fibre E ρ) (f' ρ))
    (action : ∀ (ρ : ℂ ≃+* ℂ) (b : 𝓞 (Fibre E ρ)) z,
      f' ρ (diagonal b z) = (show 𝓞 E from b) • f' ρ z)
    (scales : ∀ (ρ : ℂ ≃+* ℂ) [V : WeilData (Fibre E ρ)]
      (D : GeometricFibreChart (ρ.toRingHom.comp η) M (Fibre E ρ)),
      D.IsCMMarked → Nonempty (ChartScale F E (W.j / (show E from V.j)))) :
    NormalizedFamily F M η f f' hu := by
  let t := fun σ => W.j / j' σ
  have ht : t η = 1 := by unfold t; rw [hj,div_self W.j_ne_zero]
  have hs (σ : K →+* ℂ) : Nonempty (ChartScale F E (t σ)) := by
    let ρ := IntegralSection.liftEmbedding η σ
    obtain ⟨V,hv,H⟩ := charts ρ
    let := V
    obtain ⟨D,hD,_⟩ := H.marked (action ρ)
    have hσ : ρ.toRingHom.comp η = σ := IntegralSection.lift_comp η σ
    rw [hσ] at hv
    unfold t
    rw [← hv]
    exact scales ρ D hD
  obtain ⟨b,hb⟩ := scales_with_origin F E η t ht hs
  refine ⟨fun σ => (b σ).q,fun σ => (b σ).ne,hb,?_⟩
  intro ρ
  obtain ⟨V,hv,H⟩ := charts ρ
  let := V
  obtain ⟨D,hD,hf'⟩ := H.marked (action ρ)
  have he : W.j / (show E from V.j) = t (ρ.toRingHom.comp η) :=
    congrArg (W.j / ·) hv
  obtain ⟨T,hT,hj',hp⟩ := normalized_generator ρ C D hC hD law (b _) he hu
  simp only [hf,hf'] at hp
  exact ⟨V,T,(b _).p,hT,(b _).minimal,hj',hp⟩

end Colmez.Vacuum
