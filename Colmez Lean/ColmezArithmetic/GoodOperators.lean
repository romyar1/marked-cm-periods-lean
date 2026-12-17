import ColmezArithmetic.GoodSpan
import ColmezArithmetic.GoodOrbit
import ColmezArithmetic.GoodSmoothNatural

/-!
# Uniformizer iterates on the original smooth chart
-/

noncomputable section
namespace Colmez.Local.Good

open New MvPowerSeries SmoothChart Ordinary Tate.FormalInverse

variable {I T S : Type} [Fintype I] [Fintype T] [Fintype S] {p : ℕ} [Fact p.Prime]
    {P : Parameters I T p} {u v : I → ℂ_[p]} {D : S → MvPowerSeries I ℂ_[p]}

theorem SmoothAction.iterate (hv : SmoothAction P v) (n : ℕ)
    {F : MvPowerSeries I ℂ_[p]} (hf : F ∈ P.base.ring) :
    rescale (v ^ n) F ∈ P.base.ring := by
  induction n with
  | zero =>
    simpa only [pow_zero,rescale_one,RingHom.id_apply] using hf
  | succ n ih =>
    rw [pow_succ,← rescale_rescale]
    exact smooth_rescale (A := P.u) (ha := P.zero) (D := P.u) (hd := P.zero) hv ih

theorem SmoothAction.power (hv : SmoothAction P v) (n : ℕ) : SmoothAction P (v ^ n) := by
  intro i
  exact hv.iterate n ((mem_iff P.u P.zero).mpr ⟨X i,by
    simp [seriesToCp,subst_X (hasSubst_of_constantCoeff_zero P.zero)]⟩)

variable {h : ℕ} {W : Fin h → MvPowerSeries I ℂ_[p]}

theorem SmoothAction.orbit (hv : SmoothAction P v) (hw : ∀ t, W t ∈ P.base.ring)
    (d : ℕ → ℕ) (x : Tate.LeadingCoefficient.Coord h d) :
    orbitCoordinates d v W x ∈ P.base.ring :=
  hv.iterate x.2.val (hw x.1)

theorem generators_of_orbit [DecidableEq T] (J : Matrix I T ℂ_[p])
    (hJ : jac P.u * J = 1) (hu : SmoothAction P u) (hv : SmoothAction P v)
    (hW : ∀ t, (W t).constantCoeff = 0) (hw : ∀ t, W t ∈ P.base.ring)
    (d : ℕ → ℕ) (L : Matrix T (Tate.LeadingCoefficient.Coord h d) (valRingCp p))
    (hL : jac (fun j => rescale u (P.u j)) =
      L.map (valRingCp p).subtype * jac (orbitCoordinates d v W)) :
    CotangentGenerators P u (orbitCoordinates d v W) :=
  cotangentGenerators_of_span (P := P) J hJ hu (orbit_origin d hW) (hv.orbit hw d) L hL

end Colmez.Local.Good
