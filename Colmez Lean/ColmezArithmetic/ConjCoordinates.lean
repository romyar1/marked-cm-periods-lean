/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugateWeilChart.lean, lines 99–172,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import ColmezArithmetic.ConjPeriods
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear
import ColmezArithmetic.SeparationVacuumTate
import New.Derivatives.Vacuum.IntegralVacuum

/-!
# Coordinates of a rescaled conjugate lattice
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
variable {K E : Type} [Field K] [Field E] [CMType E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [ModuleObj (𝓞 E) M.group]
    {η : K →+* ℂ} {ρ : ℂ ≃+* ℂ}
set_option maxHeartbeats 1200000

/-- The principal rescaling of the CM ideal and the archimedean factor of
the chosen polarizer convert Fock coordinates to algebraic Lie coordinates. -/
def fockCoordinates (T : IdealPeriods M E η ρ) [WeilData (Fibre E ρ)] (c : Eˣ) :
    (InfinitePlace (Fibre E ρ) × Unit → ℂ) ≃L[ℂ] ((InfinitePlace E) → ℂ) :=
  let r := (places E ρ).trans (Equiv.prodUnique (InfinitePlace (Fibre E ρ)) Unit).symm
  let d (i : (InfinitePlace E)) : ℂˣ := Units.mk0 (T.vector i * ρ (Φ i (c : E)) * (WeilData.scaleIdele (Fibre E ρ) : 𝔸 (Fibre E ρ)).1 ((places E ρ) i))
    (mul_ne_zero (mul_ne_zero (T.vector_ne i) ((map_ne_zero _).mpr ((map_ne_zero _).mpr c.ne_zero)))
      (scaleIdele_fst_ne_zero _))
  ((LinearEquiv.funCongrLeft ℂ ℂ r).trans (LinearEquiv.piCongrRight fun i ↦
    LinearEquiv.smulOfUnit (M := ℂ) (d i))).toContinuousLinearEquiv

/-- The multiplier of a marked coordinate includes the archimedean component
of the same Weil scale that defines the finite lattice. -/
def multiplier (T : IdealPeriods M E η ρ) [WeilData (Fibre E ρ)] (c : Eˣ) (i : InfinitePlace E) : ℂ :=
  T.vector i * ρ (Φ i (c : E)) * (WeilData.scaleIdele (Fibre E ρ) : 𝔸 (Fibre E ρ)).1 ((places E ρ) i)

theorem fockCoordinates_apply (T : IdealPeriods M E η ρ) [WeilData (Fibre E ρ)] (c : Eˣ)
    (z : InfinitePlace (Fibre E ρ) × Unit → ℂ) (i : InfinitePlace E) :
    T.fockCoordinates c z i = T.multiplier c i * z ((places E ρ) i, ()) := rfl

/-- Rational periods in the Fock lattice are the same physical points after
the principal correction. -/
theorem fockCoordinates_realImage (T : IdealPeriods M E η ρ) [WeilData (Fibre E ρ)] (c : Eˣ) (γ : Unit → (Fibre E ρ)) (i : (InfinitePlace E)) :
    T.fockCoordinates c (realImage γ) i = ρ (Φ i ((c : E) * (show E from γ ()))) * T.vector i := by
  change (T.vector i * ρ (Φ i (c : E)) * (WeilData.scaleIdele (Fibre E ρ) : 𝔸 (Fibre E ρ)).1 ((places E ρ) i)) *
    realImage γ ((places E ρ) i,()) = _
  erw [realImage_apply (E := (Fibre E ρ)) γ ((places E ρ) i,()), places_apply E ρ i (show E from γ ()), map_mul,map_mul]
  have cancel (b u x y : ℂ) (hy : y ≠ 0) : b * u * y * (x / y) = u * x * b := by
    field_simp
  exact cancel _ _ _ _ (scaleIdele_fst_ne_zero (E := (Fibre E ρ)) ((places E ρ) i))

/-- The two fractional ideals agree after multiplication by `c`. Only their
lattices matter here, so local units in the two generators are unrestricted. -/
def MatchesIdeal (T : IdealPeriods M E η ρ) [W : WeilData (Fibre E ρ)] (c : Eˣ) : Prop :=
  ∀ x : (Fibre E ρ), (show (𝔸f E)ˣ from W.α).inv * algebraMap E _ x ∈ Ô E ↔
    T.idele.inv * algebraMap E _ ((c : E) * (show E from x)) ∈ Ô E

/-- In Fock coordinates the period lattice is precisely the physical Weil lattice. -/
theorem fockLattice (T : IdealPeriods M E η ρ) [W : WeilData (Fibre E ρ)] (c : Eˣ)
    (matchIdeal : T.MatchesIdeal c) :
    (T.uniformisation.ofLinearEquiv (T.fockCoordinates c)).lattice = realLattice (Fibre E ρ) Unit := by
  have mem (γ : Unit → (Fibre E ρ)) : γ ∈ idealLattice (Fibre E ρ) Unit ↔
      T.idele.inv * algebraMap E _ ((c : E) * (show E from γ ())) ∈ Ô E := by
    change (∀ i : Unit, (show (𝔸f E)ˣ from W.α).inv * algebraMap E _ (γ i) ∈ Ô E) ↔ _
    exact ⟨fun h ↦ (matchIdeal _).mp (h ()), fun h ⟨⟩ ↦ (matchIdeal _).mpr h⟩
  ext z
  rw [Uniformisation.mem_lattice_ofLinearEquiv,T.periods,mem_realLattice]
  constructor
  · rintro ⟨a,ha,eqn⟩
    let γ : Unit → (Fibre E ρ) := fun _ ↦ c.inv * a
    have hc : (c : E) * (show E from γ ()) = a := c.mul_inv_cancel_left a
    refine ⟨γ,(mem γ).mpr (hc ▸ ha), (T.fockCoordinates c).injective ?_⟩
    funext i
    rw [T.fockCoordinates_realImage, hc, eqn]
  · rintro ⟨γ,hγ,rfl⟩
    exact ⟨_,(mem γ).mp hγ,funext (T.fockCoordinates_realImage c γ)⟩

/-- The reindexed physical exponential still intertwines the integral CM action. -/
theorem fockCM (T : IdealPeriods M E η ρ) [W : WeilData (Fibre E ρ)] (c : Eˣ) :
    let u := T.uniformisation.ofLinearEquiv (T.fockCoordinates c)
    ∀ (a : 𝓞 (Fibre E ρ)) z, markedExpMap (M := M) u (cmActionFock (Fibre E ρ) Unit a z) = (show 𝓞 E from a) • markedExpMap u z := by
  intro u a z
  change markedExpMap (M := M) T.uniformisation (T.fockCoordinates c (cmActionFock (Fibre E ρ) Unit a z)) = _
  apply Eq.trans _ (T.cm (show 𝓞 E from a) (T.fockCoordinates c z))
  apply congrArg
  funext i
  rw [T.fockCoordinates_apply, T.fockCoordinates_apply, cmActionFock_apply]
  erw [places_apply E ρ i (show E from (a : (Fibre E ρ)))]
  exact mul_left_comm _ _ _

end Colmez.Vacuum.IdealPeriods
