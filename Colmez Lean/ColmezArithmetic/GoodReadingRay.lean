import ColmezArithmetic.SeparationExpansionRay

/-!
# Identifying a formal ray from doubling and first derivatives
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New CategoryTheory AlgebraicGeometry CommRingCat PowerSeries Colmez.Vacuum

variable {S : Scheme.{0}} (s : Spec (of ℂ) ⟶ S)
    {A : Over S} [IsAbelianScheme A] {d : ℕ}
    {γ : ℂ → (Spec (of ℂ) ⟶ A.left)}
    {t : Spec (of (PowerSeries ℂ)) ⟶ A.left} {W : A.left.Opens}

private theorem trunc_taylor {F : PowerSeries ℂ} {f : ℂ → ℂ}
    (h₀ : F.constantCoeff = f 0) (h₁ : coeff 1 F = deriv f 0) :
    FormalRay.trunc 2 F = FormalRay.trunc 2 (taylorAtZero f) := by
  rw [← sub_eq_zero,← map_sub,FormalRay.mk_zero]
  intro n hn
  rw [map_sub,sub_eq_zero,coeff_taylorAtZero]
  interval_cases n
  · simpa using h₀
  · simpa using h₁

theorem taylor_of_double (hd : SmoothOfRelativeDimension d A.hom)
    (hγ : HolomorphicAt γ 0) (hbase : ∀ z, γ z ≫ A.hom = s)
    (hdbl : ∀ z, γ (2*z) = γ z ≫ (2 • 𝟙 A).left)
    (ht : t ≫ A.hom = specMap C ≫ s)
    (ht₂ : specMap (rescale (2 : ℂ)) ≫ t = t ≫ (2 • 𝟙 A).left)
    (hW : IsAffineOpen W) (h₀ : LandsIn (γ 0) W) (htW : LandsIn t W)
    (hfirst : ∀ f : Γ(A.left,W),
      let g := PointFn.ofSection f
      constantCoeff (g _ t) = g _ (γ 0) ∧
      coeff 1 (g _ t) = deriv (fun z => g _ (γ z)) 0) :
    IsTaylorArc γ t := by
  obtain ⟨u,hu⟩ := exists_taylorArc hγ
  have hbu : u ≫ A.hom = specMap C ≫ s := by
    have hc := hu.comp A.hom
    simp only [hbase] at hc
    exact hc.unique (constant_taylorArc _)
  have hu₂ : specMap (rescale (2 : ℂ)) ≫ u = u ≫ (2 • 𝟙 A).left := by
    have he := hu.rescale 2
    simp only [hdbl] at he
    exact he.unique (hu.comp _)
  let a : Over.mk (specMap C ≫ s) ⟶ A := Over.homMk t ht
  let b : Over.mk (specMap C ≫ s) ⟶ A := Over.homMk u hbu
  have db (x : Over.mk (specMap C ≫ s) ⟶ A) : x.left ≫ (2 • 𝟙 A).left = (x+x).left := by
    change (x ≫ (2 • 𝟙 A)).left = _
    rw [AddMonObj.comp_nsmul,Category.comp_id,two_nsmul]
  have huW := (hu W _ (PointFn.isRegularOn_ofSection 0) h₀).1
  suffices h : t = u by rwa [h]
  apply congrArg CommaMorphism.left (FormalRay.eq_of_tangent s hd a b
    (ht₂.trans (db a)) (hu₂.trans (db b)) hW htW huW ?_)
  apply PointFn.point_eq_of_ofSection_eq hW (htW.comp _) (huW.comp _)
  intro f
  have hr := PointFn.isRegularOn_ofSection f
  rw [hr (ofHom (FormalRay.trunc 2)) _ htW,hr (ofHom (FormalRay.trunc 2)) _ huW,
    (hu W _ hr h₀).2]
  exact trunc_taylor (hfirst f).1 (hfirst f).2

end Colmez.Local.FrameReading
