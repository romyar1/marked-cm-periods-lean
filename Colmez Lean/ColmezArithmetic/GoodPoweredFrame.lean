import ColmezArithmetic.GoodReadingPolarization

/-!
# Powers of the actual algebraic comparison frames
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat
  SeriesPoint

variable {I T R : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {B : CommRingCat} {A : Over (Spec B)} {b : B ⟶ of (valRingCp p)}
    {ξ : ℂ ≃+* ℂ_[p]} {t : disc b T ⟶ A} {u : T → MvPowerSeries I ℂ_[p]}
    {hu : ∀ i, (u i).constantCoeff = 0} {F G : MvPowerSeries I ℂ}

omit [Fintype I] in
theorem normalized_mul : normalized (F*G) = normalized F * normalized G := by
  rw [normalized,normalized,normalized,map_mul,mul_inv,map_mul]
  ring

omit [Fintype I] in
theorem ReadsFrame.mul (h : ReadsFrame ξ hu t F) (h' : ReadsFrame ξ hu t G) :
    ReadsFrame ξ hu t (F*G) := by
  obtain ⟨J,L,f,j,hf,hj,rfl⟩ := h
  obtain ⟨K,M,g,k,hg,hk,rfl⟩ := h'
  exact ⟨_,L.mul M,_,(j,k),hf.mul hg,landsIn_inf.mpr ⟨hj,hk⟩,normalized_mul.symm⟩

omit [Fintype I] in
theorem ReadsFrame.pow (h : ReadsFrame ξ hu t F) (n : ℕ) : ReadsFrame ξ hu t (F^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h₁ : (LineBundle.one : LineBundle A.left Unit).IsFrame 1 := by
      simp [LineBundle.IsFrame,LineBundle.IsSection,PointFn.IsRegularOn]
    exact ⟨Unit,LineBundle.one,1,(),h₁,by simp,by simp [normalized]⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h

variable {P : Parameters I T p} {v w : R → I → ℂ_[p]} {q : I → ℂ_[p]}

theorem ReadsPolarization.pow (h : ReadsPolarization ξ P t F v w q) (n : ℕ) :
    ReadsPolarization ξ P t (F^n) v w q := by
  refine ⟨by rw [map_pow,h.origin,one_pow],?_,fun z => ?_,?_⟩
  · obtain ⟨V,hV,hc⟩ := h.cube
    refine ⟨_,hV.pow n,?_⟩
    have he := congrArg (fun W => W^n) hc
    simp only [Cube,map_pow]
    simp only [mul_pow] at he
    exact he
  · obtain ⟨V,hV,hr⟩ := h.rosati z
    refine ⟨_,hV.pow n,?_⟩
    have he := congrArg (fun W => W^n) hr
    simp only [Ordinary.Adjunction,map_pow]
    simp only [mul_pow] at he
    exact he
  obtain ⟨V,hV,hg⟩ := h.graph
  refine ⟨_,hV.pow n,?_⟩
  have he := congrArg (fun W => W^n) hg
  rw [mul_pow,mul_pow] at he
  rw [map_pow,map_pow,← pow_mul,mul_comm n,pow_mul]
  exact he

end Colmez.Local.FrameReading
