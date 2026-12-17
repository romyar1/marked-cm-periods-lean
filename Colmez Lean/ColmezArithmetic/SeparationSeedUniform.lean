import ColmezArithmetic.SeparationSeedTheta

/-!
# A marked uniformisation on the complex fibre

Its periods project to periods of the given Hodge chart. Multiplying
the universal covering vector by two is the lift of the canonical
map used to define the algebraic section.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart.Marker.Extension
attribute [local instance] Marker.field Marker.number Extension.field Extension.number
variable {E F : Type} [Field E] [CMType E] [WeilData E] [Field F] [CMType F] [WeilData F]
    {L : Type} [Field L] [NumberField L] {n : ℕ} {B : HodgeChart L n}
    {H : IntegralSection B.A} {σ τ : L →+* ℂ} {C : H.Chart σ E}
    {M : C.Marker B} (R : M.Extension) (e : R.k →+* ℂ) (K : H.Chart τ F)

structure Uniform where
  U : Uniformisation (R.complexFibre e) (TorusSpace F)
  uniform : ∀ z, (atGeneric U.expMap z ≫ (R.π e).left) ≫ R.p.left = (K.e z).left

abbrev project := (R.π e).left ≫ R.doubled

def Generated : Prop :=
  ∃ (I : Type) (N : LineBundle (R.complexFibre e).left I), N.IsLinearSystem ∧
    N.picClass = (R.line.pull (R.π e).left).picClass

namespace Uniform
variable {R e K} (T : R.Uniform e K)

def Action [ModuleObj (𝓞 F) R.A] : Prop :=
  ∀ (a : 𝓞 F) (z : TorusSpace F), atGeneric T.U.expMap (diagonal a z) ≫ (R.π e).left =
    (atGeneric T.U.expMap z ≫ (R.π e).left) ≫ (a • 𝟙 R.A).left

theorem period {l : TorusSpace F} (hl : l ∈ T.U.lattice) : l ∈ realLattice F Unit := by
  rw [← K.kernel,← map_zero K.e]
  apply Over.OverMorphism.ext
  rw [← T.uniform,← T.uniform]
  simp only [atGeneric,(T.U.eq_zero_iff l).mp hl,map_zero]

theorem stable (l : TorusSpace F) (hl : l ∈ T.U.lattice) :
    multiplication F 1 l ∈ realLattice F Unit :=
  nsmul_mem (T.period hl) (2 * 1)

theorem doubled (z : TorusSpace F) :
    atGeneric T.U.expMap z ≫ R.project e = (K.e (multiplication F 1 z)).left := by
  let g := ((2 : ℕ) • 𝟙 (R.complexFibre e)).left
  have h : atGeneric T.U.expMap (multiplication F 1 z) = atGeneric T.U.expMap z ≫ g := by
    change atGeneric T.U.expMap ((2 * 1 : ℕ) • z) = _
    simp only [g,Nat.mul_one,atGeneric,map_nsmul,← Over.comp_left,AddMonObj.comp_nsmul,
      Category.comp_id]
  rw [← T.uniform,h,Category.assoc,Category.assoc]
  unfold g
  rw [← Category.assoc ((2 : ℕ) • 𝟙 (R.complexFibre e)).left,
    (R.complexChange e).nsmul_id_comp,Category.assoc]

include T in
theorem holomorphic (z : TorusSpace F) : HolomorphicAt (fun w => (K.e w).left) z := by
  have h : (fun w => (K.e w).left) =
      fun w => (atGeneric T.U.expMap w ≫ (R.π e).left) ≫ R.p.left := funext fun w => (T.uniform w).symm
  rw [h]
  exact ((T.U.holomorphicAt z).comp_hom (R.π e).left).comp_hom R.p.left

end Uniform
end Colmez.Vacuum.IntegralSection.Chart.Marker.Extension
