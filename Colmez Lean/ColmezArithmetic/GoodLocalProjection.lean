import ColmezArithmetic.GoodLocalTaylor

/-!
# Holomorphic and Taylor comparisons detected by projection
-/

noncomputable section
namespace Colmez.Local.FrameReading


open New New.Variety MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat Colmez.Vacuum
  CartesianMonoidalCategory SeriesPoint
open scoped MonoidalCategory

variable {B : CommRingCat} {A : Over (Spec B)} [AddObj A] {p : ℕ} [Fact p.Prime]
    {I T : Type} [Fintype I] [Fintype T] {b : B ⟶ of (valRingCp p)}
    (ξ : ℂ ≃+* ℂ_[p]) {u : T → MvPowerSeries I ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)

theorem TaylorPoint.localize {q : disc b T ⟶ A}
    {x : (I → ℂ) → (Spec (of ℂ) ⟶ (extended A b).left)}
    (hx : TaylorPoint (transported ξ hu q).left (fun w => x w ≫ (projection A b).left))
    (hb : ∀ w, x w ≫ (extended A b).hom = specMap (complexScalar ξ)) :
    TaylorPoint (transported ξ hu (extendDisc q)).left x := by
  let y (w : I → ℂ) : Over.mk (Spec.map (complexBase b ξ)) ⟶ A :=
    Over.homMk (x w ≫ (projection A b).left) (by
      rw [Category.assoc,(baseChange A b).isPullback.w,← Category.assoc,hb]
      exact (scalarPoint ξ b).w)
  have he : (fun w => (lift (y w) (scalarPoint ξ b)).left) = x := by
    funext w
    apply (baseChange A b).isPullback.hom_ext
    · exact congrArg CommaMorphism.left (lift_fst (y w) (scalarPoint ξ b))
    · exact (congrArg CommaMorphism.left (lift_snd (y w) (scalarPoint ξ b))).trans (hb w).symm
  rw [← he]
  exact TaylorPoint.extend ξ hu (x := y) hx

variable {R V : Type} [CommRing R] [FinComplexSpace V]

theorem holomorphic_extension {b : B ⟶ of R} {s : Spec (of ℂ) ⟶ Spec (of R)}
    {x : V → (Spec (of ℂ) ⟶ (extended A b).left)} {v : V}
    (h : HolomorphicAt (fun w => x w ≫ (projection A b).left) v)
    (hb : ∀ w, x w ≫ (extended A b).hom = s) : HolomorphicAt x v := by
  let y (w : V) : Over.mk (s ≫ Spec.map b) ⟶ A :=
    Over.homMk (x w ≫ (projection A b).left) (by
      rw [Category.assoc,(baseChange A b).isPullback.w,← Category.assoc,hb]; rfl)
  let r : Over.mk (s ≫ Spec.map b) ⟶ Over.mk (Spec.map b) := Over.homMk s rfl
  have h₀ : HolomorphicAt (fun _ : V => r.left) v := by
    intro D g _ hg
    exact ⟨Filter.Eventually.of_forall (fun _ => hg),analyticAt_const⟩
  have hh := HolomorphicAt.pair_over_spec (φ := y) (ψ := fun _ => r) h h₀
  suffices he : (fun w => (lift (y w) r).left) = x by rwa [he] at hh
  funext w
  apply (baseChange A b).isPullback.hom_ext
  · exact congrArg CommaMorphism.left (lift_fst (y w) r)
  · exact (congrArg CommaMorphism.left (lift_snd (y w) r)).trans (hb w).symm


end Colmez.Local.FrameReading
