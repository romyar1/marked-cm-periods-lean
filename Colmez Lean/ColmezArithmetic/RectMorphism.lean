import ColmezArithmetic.RectFrame
import ColmezArithmetic.RectAdjoint

/-!
# Simultaneous integral realization with the original complex fibres

A map of lattices can be spread over every sufficiently large extension.
The morphism on the original fibre is retained, together with the square
needed for comparison at a second embedding.
-/

noncomputable section
open New New.Arakelov New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.Limits SharedLean.CM
open ERH.VacuumDescent.CubicalFibreModel (existsUnique_hom_of_periodMap exists_lift)
open scoped Classical
namespace Colmez.Rect
open Colmez.Graph
attribute [local instance 2000] New.instModuleObjInt
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
    {C : HodgeChart K n} {D : HodgeChart K m} {σ : K →+* ℂ}
    (P : Frame C σ) (Q : Frame D σ) (T : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ))

structure Lift where
  f : C.A ⟶ D.A
  [add : IsAdditive f]
  g : P.X ⟶ Q.X
  [add' : IsAdditive g]
  square : g.left ≫ Q.p.left = P.p.left ≫ f.left
  point : ∀ z, Q.u.expMap (T z) = P.u.expMap z ≫ g

attribute [instance] Lift.add Lift.add'

namespace Frame
def Defined (F : IntermediateField ℚ ℂ) [NumberField F] : Prop :=
  ∀ φ : K →+* F, F.val.toRingHom.comp φ = σ →
    ∃ g : P.X ⟶ Q.X, IsAdditive g ∧ (∀ z, Q.u.expMap (T z) = P.u.expMap z ≫ g) ∧
      Realizes P.p Q.p g φ F.val.toRingHom

theorem defined (hT : ∀ z ∈ P.u.lattice, T z ∈ Q.u.lattice) :
    OverFinite (P.Defined Q T) := by
  obtain ⟨I,hI,N,hn,hpn⟩ := CMExponential.projective_complex P.X
  obtain ⟨J,hJ,M,hm,hpm⟩ := CMExponential.projective_complex Q.X
  obtain ⟨g,⟨hg,he⟩,_⟩ := existsUnique_hom_of_periodMap
    P.u Q.u T hT hn hpn hm hpm
  obtain ⟨F,hF,h⟩ := Graph.integral P.u Q.u P.cart Q.cart g
  exact ⟨F,hF,fun K _ hl φ hφ => ⟨g,hg,fun z => (he z).symm,h K hl φ hφ⟩⟩

variable {F : IntermediateField ℚ ℂ} [NumberField F] (φ : K →+* F)
    {P₀ : Frame C (F.val.toRingHom.comp φ)}
    {Q₀ : Frame D (F.val.toRingHom.comp φ)}
    {T₀ : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)}

theorem Defined.lift (h : P₀.Defined Q₀ T₀ F) :
    letI := φ.toAlgebra
    Nonempty (Lift P₀.extend Q₀.extend T₀) := by
  let := φ.toAlgebra
  obtain ⟨g,hg,he,f,a,hf,ha,hq⟩ := h φ rfl
  have ea : a = P₀.extend.p := Graph.pull_ext a P₀.extend.p
    (ha.trans P₀.extend_left.symm)
  subst a
  refine ⟨{ f := f, add := hf, g := g, add' := hg, square := ?_, point := he }⟩
  have hm : (Over.map (complexBase F.val.toRingHom)).map g ≫ Q₀.extend.p =
      P₀.extend.p ≫ f := by
    apply Graph.pull_ext
    change (g.left ≫ Q₀.extend.p.left) ≫ (D.projection F).left =
      (P₀.extend.p.left ≫ f.left) ≫ (D.projection F).left
    erw [Category.assoc,Q₀.extend_left,Category.assoc]
    exact hq.symm
  exact congrArg Over.Hom.left hm

end Frame
namespace Lift
variable {P Q T}

def tangent (l : Lift P Q T) : (Fin n → K) →ₗ[K] (Fin m → K) :=
  tangentMapₗ l.f D.z C.chart D.chart (genDualBase_eq K)

theorem reads (l : Lift P Q T) : Reads σ (C.t σ) (D.t σ) l.tangent T :=
  P.read Q l.square l.point

theorem integral (l : Lift P Q T) : ∀ v ∈ C.lattice, l.tangent v ∈ D.lattice := by
  intro v hv
  exact (IsTangentTransport.of_rectangular_hom l.f C.chart D.chart).lie
    ⟨v,hv,rfl⟩

theorem at_embedding (l : Lift P Q T) {η : K →+* ℂ} (R : Frame C η) (S : Frame D η) :
    ∃ (g : R.X ⟶ S.X) (U : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)),
      g.left ≫ S.p.left = R.p.left ≫ l.f.left ∧
      (∀ z, S.u.expMap (U z) = R.u.expMap z ≫ g) ∧
      Reads η (C.t η) (D.t η) l.tangent U := by
  obtain ⟨g,hg,hq⟩ := Graph.transfer R.cart S.cart l.f
  obtain ⟨U,hu⟩ := exists_lift g R.u S.u
  exact ⟨g,U,hq,hu,R.read S hq hu⟩

end Lift
end Colmez.Rect
