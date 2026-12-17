import ColmezArithmetic.GoodReadingTransport

/-!
# Normalized frames and sections on the transported germ of a scheme
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat
  SeriesPoint

variable {I T : Type} [Fintype T] {p : ℕ} [Fact p.Prime]
    {B : CommRingCat} {A : Over (Spec B)} {b : B ⟶ of (valRingCp p)}
    (ξ : ℂ ≃+* ℂ_[p]) {u : T → MvPowerSeries I ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)
    (t : disc b T ⟶ A)

/-- A normalized frame value on the complex formal point. The
chosen trivialization must also contain the integral point. -/
def ReadsFrame (F : MvPowerSeries I ℂ) : Prop :=
  ∃ (J : Type) (L : LineBundle A.left J) (f : J → PointFn A.left) (j : J),
    L.IsFrame f ∧ LandsIn t.left (L.opens j) ∧
    F = normalized (f j _ (transported ξ hu t).left)

/-- A section value is allowed to vanish at the identity. -/
def ReadsSection (F : MvPowerSeries I ℂ) : Prop :=
  ∃ (J : Type) (L : LineBundle A.left J) (f : J → PointFn A.left) (j : J),
    L.IsSection f ∧ LandsIn t.left (L.opens j) ∧
    F = f j _ (transported ξ hu t).left

variable {ξ hu t} {F : MvPowerSeries I ℂ}

theorem ReadsFrame.smooth (h : ReadsFrame ξ hu t F) :
    (MvPowerSeries.map ξ.toRingHom F).constantCoeff = 1 ∧
      MvPowerSeries.map ξ.toRingHom F ∈ functions u hu := by
  obtain ⟨J,L,f,j,hf,ht,rfl⟩ := h
  have hq : LandsIn (transported ξ hu t).left (L.opens j) :=
    ht.comp (changeToComplex b ξ hu).left
  exact ⟨by rw [constantCoeff_map,normalized_origin (hf.2 j _ _ hq),map_one],
    (matched_transport ξ hu t).frame hf hq ht⟩

theorem ReadsSection.smooth (h : ReadsSection ξ hu t F) :
    MvPowerSeries.map ξ.toRingHom F ∈ functions u hu := by
  obtain ⟨J,L,f,j,hf,ht,rfl⟩ := h
  have hq : LandsIn (transported ξ hu t).left (L.opens j) :=
    ht.comp (changeToComplex b ξ hu).left
  exact (matched_transport ξ hu t).section hf hq ht

end Colmez.Local.FrameReading
