import ColmezArithmetic.SeparationExpansionMatrix
import Lib.CM.Colmez.BaseChangeChart

/-!
# The tangent comparison from the original Hodge chart

Pull back the same étale chart to the level field. At either
embedding, the marked ray on a Hodge period vector has the
corresponding standard basis vector as derivative. Thus the
common tangent matrix consists of zeros and ones.
-/
noncomputable section
open New New.Variety New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat PointFn
open scoped Classical Topology
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

namespace PowerBase.FibreMap
variable {N : ℕ} {D : PowerBase N} {E E' : Type} [Field E] [Field E'] [CMType E] [CMType E']
    {X : PullbackModel E N D.Sections D.J} {Y : PullbackModel E' N D.Sections D.J}
    (b : D.FibreMap X) (b' : D.FibreMap Y)
    {I : Type} (e : InfinitePlace E ≃ I) (e' : InfinitePlace E' ≃ I)
    (r r' : I → ℂ) {n : ℕ} {L : Type} [Field L] [NumberField L]
    (B : HodgeChart L n) (κ : L →+* D.k)
    (p : (Over.map (specMap κ ≫ genericBase L)).obj D.A ⟶ B.A)
    (i : I → Fin n)

/-- The marked ray in the period uniformization on the given
Hodge model. It specifies only complex points. -/
def PeriodAxes (σ : L →+* ℂ) : Prop :=
  ∃ (u : (Fin n → ℂ) →+ (Over.mk (complexBase σ) ⟶ B.A)) (Λ : Submodule ℤ (Fin n → ℂ)),
    IsPeriodDatumOn B.A B.z σ u Λ (Matrix.diagonal (B.t σ)) (B.κ σ) ∧
    ∀ (j : I) (z : ℂ), b.ray e r (Pi.single j 1) z ≫ p.left =
      (u (z • (Matrix.diagonal (B.t σ)).mulVec (Pi.single (i j) 1))).left

variable {b b' e e' r r' B κ p i} {σ σ' : L →+* ℂ}

set_option maxHeartbeats 900000 in
theorem PeriodAxes.first (h : b.PeriodAxes e r B κ p i σ) (k : Fin n) (j : I) :
    b.first e r (ofSection (pullChart p B.z k)) (Pi.single j 1) =
      b.embedding ((Pi.single (i j) 1 : Fin n → D.k) k) := by
  obtain ⟨u,Λ,⟨D₀,_,_,hol,_,_,der,_⟩,hr⟩ := h
  let v := (Matrix.diagonal (B.t σ)).mulVec (Pi.single (i j) 1)
  let f (w : Fin n → ℂ) := ofSection (B.z k) (of ℂ) (u w).left
  have hin : LandsIn (u 0).left B.V := by
    rw [map_zero]
    exact B.chart.zero_landsIn (φ := ofHom σ) (by simp [complexBase,genericBase])
  have hf : AnalyticAt ℂ f 0 := (hol 0 (isRegularOn_ofSection _) hin).2
  have hd : DifferentiableAt ℂ f (0 + (0 : ℂ) • v) := by simpa using hf.differentiableAt
  have he : deriv (fun z : ℂ => f (z • v)) 0 = (Pi.single (i j) 1 : Fin n → ℂ) k := by
    have hder : fderiv ℂ f 0 v = (Pi.single (i j) 1 : Fin n → ℂ) k := der _ _
    simpa only [zero_add,zero_smul,hder] using hd.deriv_comp_add_smul
  unfold FibreMap.first
  simp only [pullChart,ofSection_pull (p := p),hr]
  refine he.trans ?_
  by_cases hkj : k = i j <;> simp [hkj]

set_option maxHeartbeats 950000 in
theorem common_of_periods [Fintype I] (hp : IsGroupBaseChange (R := ℤ)
    (specMap κ ≫ genericBase L) p) (h : b.PeriodAxes e r B κ p i σ)
    (h' : b'.PeriodAxes e' r' B κ p i σ') :
    b.CommonTangent b' e e' r r' := by
  apply common_of_matrix b b' e e' r r' (B.chart.isEtaleChart.baseChange hp) _
    (fun k j => (Pi.single (i j) 1 : Fin n → D.k) k) h.first h'.first
  rw [landsIn_preimage]
  have hz := hp.pullSection_comp 0
  rw [map_zero] at hz
  rw [hz]
  have hzero := B.chart.zero_landsIn (φ := ofHom κ) (t := specMap κ ≫ genericBase L) rfl
  simpa [Hom.zero_def] using hzero

end PowerBase.FibreMap
end Colmez.Vacuum
