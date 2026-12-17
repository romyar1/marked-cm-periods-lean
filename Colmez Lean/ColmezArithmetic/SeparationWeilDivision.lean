import ColmezArithmetic.SeparationWeilAddress
import ColmezArithmetic.SeparationWeilConjugacy

/-!
# Extending one marked generator to the full division group

Work on the given integral scheme. Reduction of a finite address
to an integral CM multiple is simultaneous in the two CM types.
-/
noncomputable section
open New New.Variety New.Space New.Arakelov New.stdLattice NumberField CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open WeilComparison
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ)) {N : ℕ}

theorem multiple_at_half (act : C.Equivariant) (hN : N ≠ 0) {u g : Unit → E} (a : 𝓞 E)
    (h : Approximates (finiteImage ((a : E) • g)) N u) :
    C.e (halfPoint N u) = a • C.e (halfPoint N g) := by
  rw [← act,← half_diagonal,← sub_eq_zero,← map_sub,C.kernel]
  exact half_congruent hN h

omit [ModuleObj (𝓞 E) B.A] in
theorem real_of_half (hN : N ≠ 0) (u : Unit → E) :
    C.e (realImage u) = -((4*N) • C.e (halfPoint N u)) := by
  rw [← map_nsmul,clear_half hN]
  change C.e (realImageHom u) = -C.e (realImageHom (-u))
  rw [map_neg,map_neg,neg_neg]

set_option maxHeartbeats 1550000 in
theorem matching_points (act : C.Equivariant) (act' : C'.Equivariant)
    (div : C.MarkedDivision ρ C') (hN : N ≠ 0)
    {x : Unit → 𝔸f E} (hx : N • x ∈ New.stdLattice E Unit)
    {u : Unit → E} {v : Unit → Fibre E ρ}
    (hu : Approximates x N u) (hv : Approximates (E := Fibre E ρ) x N v) :
    (C'.e (realImage v)).left = specMap (ρ : ℂ →+* ℂ) ≫ (C.e (realImage u)).left := by
  obtain ⟨a,y,hy,he⟩ := address_scalar hN hx
  have hg : Approximates (divisionAddress E N) N (divisionGenerator E hN) :=
    (rational_approx (divisionAddress E N) hN).choose_spec
  have hg' : Approximates (divisionAddress (Fibre E ρ) N) N (divisionGenerator (Fibre E ρ) hN) :=
    (rational_approx (divisionAddress (Fibre E ρ) N) hN).choose_spec
  have h := C.multiple_at_half act hN a (address_approx a hy he hu hg)
  have h' := C'.multiple_at_half act' hN a (address_approx (E := Fibre E ρ) a hy he hv hg')
  have hd : C'.e (halfPoint N (divisionGenerator (Fibre E ρ) hN)) =
      changePoint ρ σ ≫ C.e (halfPoint N (divisionGenerator E hN)) := Over.OverMorphism.ext (div N hN)
  change _ = (changePoint ρ σ ≫ C.e (realImage u)).left
  rw [C.real_of_half hN,C'.real_of_half hN,h,h',hd,AddGrpObj.comp_neg,AddMonObj.comp_nsmul,
    ModuleObj.comp_smul]
  rfl

end Colmez.Vacuum.IntegralSection.Chart
