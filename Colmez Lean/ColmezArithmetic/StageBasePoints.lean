import ColmezArithmetic.StageBaseExponential

/-!
# Comparison of the two canonical exponentials

Both maps use the abstractly chosen period datum of the corresponding
CM model. Uniqueness identifies them through the complex point equivalence.
-/
noncomputable section
open New New.Arakelov NumberField SharedLean.CM CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.CMModel
variable {E K T : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field T] [NumberField T] {η : K →ₐ[ℚ] ℂ} {Φ : EmbeddingType E}
    (B : CMModel η Φ) (κ : B.L →ₐ[ℚ] T) (h : B.Eigenchart) (σ : T →+* ℂ)

set_option maxHeartbeats 1000000 in
theorem extend_exponential :
    letI : Algebra B.L T := κ.toAlgebra
    letI := B.isogeny.action
    letI := (B.extend κ).isogeny.action
    ((B.extend κ).exponential (B.extend_eigen κ h) σ).u =
      (B.C.restrictPoints T σ).symm.toAddMonoidHom.comp
        (B.exponential h (σ.comp κ.toRingHom)).u := by
  let : Algebra B.L T := κ.toAlgebra
  let := B.isogeny.action
  let := (B.extend κ).isogeny.action
  exact (B.C.extend T).period_unique σ
    ((B.extend κ).exponential_datum (B.extend_eigen κ h) σ)
    (B.C.extend_period T σ (B.exponential_datum h (σ.comp κ.toRingHom)))

set_option maxHeartbeats 900000 in
theorem extend_exp_point (v : Fin B.n → ℂ) :
    letI : Algebra B.L T := κ.toAlgebra
    letI := B.isogeny.action
    letI := (B.extend κ).isogeny.action
    (((B.extend κ).exponential (B.extend_eigen κ h) σ).u v).left ≫ (B.C.projection T).left =
      ((B.exponential h (σ.comp κ.toRingHom)).u v).left := by
  let : Algebra B.L T := κ.toAlgebra
  let := B.isogeny.action
  let := (B.extend κ).isogeny.action
  have he := DFunLike.congr_fun (B.extend_exponential κ h σ) v
  exact (congrArg (fun y => y.left ≫ (B.C.projection T).left) he).trans
    (congrArg CommaMorphism.left ((B.C.restrictPoints T σ).apply_symm_apply _))

set_option maxHeartbeats 900000 in
theorem extend_exp_lattice :
    (B.extend κ).expLattice (B.extend_eigen κ h) σ =
      B.expLattice h (σ.comp κ.toRingHom) := by
  let : Algebra B.L T := κ.toAlgebra
  let := B.isogeny.action
  let := (B.extend κ).isogeny.action
  ext v
  refine (((B.extend κ).exponential (B.extend_eigen κ h) σ).ker v).symm.trans
    (Iff.trans ?_ ((B.exponential h (σ.comp κ.toRingHom)).ker v))
  have he := DFunLike.congr_fun (B.extend_exponential κ h σ) v
  exact iff_of_eq (congrArg (· = 0) he) |>.trans
    (B.C.restrictPoints T σ).symm.map_eq_zero_iff

end Colmez.CMModel
