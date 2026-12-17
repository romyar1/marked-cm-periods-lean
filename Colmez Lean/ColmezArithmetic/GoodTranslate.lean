import ColmezArithmetic.FixedTranslate

/-!
# Undoing a prime-to-p displacement on a good-prime cell

The translated section and the normalized frame have a common
factor U^(d²) after multiplying all jet variables by d. The inverse
coordinate change is integral because d is prime to p.
-/

noncomputable section
namespace Colmez.Local

open New MvPowerSeries MatrixCongruence

variable {σ : Type} {p : ℕ} [Fact p.Prime]
    {F U : MvPowerSeries σ ℂ_[p]}

/-- The theta identity for the translate and the square identity for
the unshifted frame, on the same original scaled disc. -/
def ThetaCell (U F : MvPowerSeries σ ℂ_[p]) : Prop :=
  ∃ (d : ℕ) (f : MvPowerSeries σ (valRingCp p)), p.Coprime d ∧
    rescale (fun _ => (d : ℂ_[p])) F = U ^ (d ^ 2) * seriesToCp f ∧
    Fixed.Equivalent (rescale (fun _ => (d : ℂ_[p])) U) (U ^ (d ^ 2))

theorem ThetaCell.factor (h : ThetaCell U F) : ∃ G, Fixed.Integral G ∧ F = G * U := by
  classical
  obtain ⟨d,f,hd,hf,he⟩ := h
  obtain ⟨V,_,hV,hv⟩ := he.symm
  have hdi : ‖(d : ℂ_[p])‖ = 1 := hd.norm_natCast_eq_one _
  have hd0 : (d : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp (by rw [hdi]; exact one_ne_zero)
  let w : σ → ℂ_[p] := fun _ => (d : ℂ_[p])⁻¹
  have hw : Fixed.Bounded w := fun _ => by simp [w,hdi]
  have hmul : (fun _ : σ => (d : ℂ_[p])) * w = 1 := by
    ext v; simp [w,hd0]
  have hg : Fixed.Integral (seriesToCp f) := by
    intro a; simpa [seriesToCp] using mem_valRingCp.mp (coeff a f).property
  refine ⟨_,(hV.mul hg).shrink hw,?_⟩
  rw [hv, mul_right_comm] at hf
  have hh := congrArg (rescale w) hf
  rw [rescale_rescale, hmul, rescale_one, map_mul, rescale_rescale, hmul, rescale_one] at hh
  exact hh

theorem ThetaCell.jet_comparison [Finite σ] (h : ThetaCell U F) (H : ℕ) :
    Compared (integralJets σ (valRingCp p) H) (MatrixCongruence.jet H F)
      (MatrixCongruence.jet H U) := by
  obtain ⟨G,hG,rfl⟩ := h.factor
  exact ⟨_, jet_mem_iff.mpr (fun a _ => mem_valRingCp.mpr (hG a)), map_mul ..⟩

namespace Frame

variable {I n m : Type} [Fintype I] [DecidableEq I] [Fintype n] [Fintype m] [DecidableEq m]
    {H : ℕ} {P : ExitPlan I} {u : Lists I n m (valRingCp p)} (D : Frame P H u)

/-- Finite integral linear combinations of products of translated
cells share the same frame indexed by matrix positions. -/
def ThetaExpansion (f : MvPowerSeries (Variables I m) ℂ_[p]) : Prop :=
  ∃ (k : ℕ) (V : Fin k → m × n → MvPowerSeries (Variables I m) ℂ_[p])
    (w : Fin k → valRingCp p), f = ∑ j, C (w j : ℂ_[p]) * ∏ c, V j c ∧
    ∀ j c, ThetaCell (D.U c) (V j c)

omit [DecidableEq I] [DecidableEq m] in
theorem translated_of_theta {f : MvPowerSeries (Variables I m) ℂ_[p]}
    (h : D.ThetaExpansion f) : D.Translated f := by
  obtain ⟨k,V,w,he,hV⟩ := h
  exact ⟨k,V,w,he, fun j c => (hV j c).jet_comparison H⟩

end Frame
end Colmez.Local
