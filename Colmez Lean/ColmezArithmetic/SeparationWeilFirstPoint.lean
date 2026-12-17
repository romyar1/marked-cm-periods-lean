import ColmezArithmetic.SeparationWeilPairedMetric
import ColmezArithmetic.SeparationWeilPlaceLabels
import ColmezArithmetic.SeparationWeilAxisExponential
import ColmezArithmetic.TateStagePoints

/-!
# The original marked point of the paired model

Both the choice of the complex exponential and the choice of tangent
coordinates disappear at the initial embedding. The result is the
specified relabelling of the original point.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField SharedLean.CM CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Vacuum Vacuum.IntegralSection
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (σ₀ : B.L →+* ℂ) (h : B.Eigenchart)

set_option maxHeartbeats 1600000 in
theorem firstPoint_of_diagonal (hg : g.z σ₀ = B.C.t σ₀)
    (b : InfinitePlace s.L ≃ Fin B.n)
    (hb : ∀ v, (ω.comp M.ι).comp (B.τ (b v)) = (Φ v).toRatAlgHom)
    (z : TorusSpace s.L) :
    letI := B.isogeny.action
    s.firstPoint M B g σ₀ h z = (B.exponential h σ₀).u (CMExponential.placeCoordinates b z) := by
  let := B.isogeny.action
  change (B.exponential h σ₀).u (Axis.linear (Equiv.refl _) (s.markedAxes M B)
    (B.C.regular σ₀) (s.direction_ne M B g σ₀) z) = _
  refine congrArg (B.exponential h σ₀).u ?_
  have ha := s.markedAxes_unique M B b hb
  funext k
  rw [Axis.linear_apply,CMExponential.placeCoordinates_apply,← ha]
  have hd (v : InfinitePlace s.L) : s.direction M B g σ₀ v = B.C.t σ₀ (s.markedAxes M B v) :=
    congrFun hg (s.index M B v)
  rw [hd,Equiv.apply_symm_apply,div_self (B.C.regular σ₀ _),one_mul]
  rfl

variable {L : Type} [Field L] [NumberField L] {ψ : M.M →ₐ[ℚ] L}
    {A : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [ModuleObj (𝓞 s.L) A]
    (D : PairedModel.Data (ω.comp M.ι) (s.field.induce S) ψ A)
    {σ : L →+* ℂ}

set_option maxHeartbeats 1800000 in
theorem paired_firstPoint (he : (D.first σ).u = (D.second σ).u)
    (b : InfinitePlace s.L ≃ Fin (typeDimension (ω.comp M.ι) (s.field.induce S)))
    (hb : ∀ v, (ω.comp M.ι).comp (typeLabel (ω.comp M.ι) (s.field.induce S) (b v)) =
      (Φ v).toRatAlgHom) (z : TorusSpace s.L) :
    s.firstPoint M D.model D.fock σ D.eigen z = (D.first σ).u (CMExponential.placeCoordinates b z) := by
  have eq := s.firstPoint_of_diagonal M D.model D.fock σ D.eigen (D.fock_initial he) b hb z
  exact eq.trans (DFunLike.congr_fun (D.exponential σ) _)

set_option maxHeartbeats 1800000 in
theorem paired_projection (he : (D.first σ).u = (D.second σ).u)
    (b : InfinitePlace s.L ≃ Fin (typeDimension (ω.comp M.ι) (s.field.induce S)))
    (hb : ∀ v, (ω.comp M.ι).comp (typeLabel (ω.comp M.ι) (s.field.induce S) (b v)) =
      (Φ v).toRatAlgHom)
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] (u : Uniformisation Q (TorusSpace s.L))
    (p : (Over.map (complexBase σ)).obj Q ⟶ A)
    (proj : ∀ z, atGeneric (O := ℂ) u.expMap z ≫ p.left =
      ((D.first σ).u (CMExponential.placeCoordinates b z)).left) :
    ∀ z, atGeneric (O := ℂ) u.expMap z ≫ p.left =
      (s.firstPoint M D.model D.fock σ D.eigen z).left := by
  intro z
  exact (proj z).trans (congrArg Over.Hom.left (s.paired_firstPoint M D he b hb z)).symm

end Colmez.ChosenBottom.Stage
