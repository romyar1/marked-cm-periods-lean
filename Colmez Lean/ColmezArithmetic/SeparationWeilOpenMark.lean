import ColmezArithmetic.SeparationWeilProjectedSection
import ColmezArithmetic.SeparationWeilIntegralOpen
import ColmezArithmetic.BostReduced

/-!
# Integral finite marking on the descended Picard class

The commutator and marking are unchanged by enlargement of the atlas.
Local primitive sections furnish the needed simultaneous chart on
the zero section before any global principalization.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez
open Vacuum Vacuum.IntegralSection Vacuum.Poincare Vacuum.Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {d : Fin n → E →ₐ[ℚ] L} {Λ : Submodule ℤ (Fin n → ℂ)}
    {Q : Over (Spec (of ℂ))} [IsAbelianScheme Q] [ModuleObj (𝓞 E) Q]
    {p : (Over.map (complexBase σ)).obj Q ⟶ B.A}
    {J : Type} {M : LineBundle B.A.left J}
    {J' : Type} {N : LineBundle Q.left J'}
    {v : Uniformisation Q (TorusSpace E)}
    (U : CMExponential B.A d σ Λ) {I : Type}
    (e : InfinitePlace E ≃ I) (i : I ≃ Fin n) {s : I → ℂ} (hs : ∀ j, s j ≠ 0)

local notation "f" => axisMap B U e i hs

set_option maxHeartbeats 2300000 in
theorem SignedLine.marking_of_rigid (S : SignedLine v N)
    (ha : ∀ w : InfinitePlace E, ∀ a : 𝓞 E, σ (d (i (e w)) a) = Φ w a)
    (hp : IsGroupBaseChange (R := 𝓞 E) _ p)
    (lat : v.lattice = realLattice E Unit)
    (cls : (M.pull p.left).picClass = N.picClass)
    (proj : ∀ z, atGeneric (O := ℂ) v.expMap z ≫ p.left = (f z).left)
    {r : J → PointFn (Spec (of (𝓞 L)))}
    (hr : (M.pull (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left).IsFrame r)
    (hq : CMExponential.Projective Q) :
    ∃ D : LineBundle B.A.left (Option J), D.picClass = M.picClass ∧
      FiniteMarking U e i hs D none := by
  have par : M.picClass.ParallelogramLaw := by
    apply Change.symmetric_of_marked (complexMap_injective σ) hp
    rw [Pic.pull_picClass,cls]
    exact S.parallelogram
  obtain ⟨hnt,hinv⟩ := SignedLine.integral_space U e i hs S hp lat cls proj hr hq
  let C := ERH.VacuumDescent.CubicalFibreModel.ofParallelogram B.A M r hr par
  have nt : Nontrivial (C.line.H0 (𝓞 L)) := hnt
  have fin : Module.Finite (𝓞 L) (C.line.H0 (𝓞 L)) :=
    inferInstanceAs (Module.Finite (𝓞 L) (M.H0 (𝓞 L)))
  have op : ∃ D : LineBundle B.A.left (Option J), D.picClass = M.picClass ∧
      LandsIn (0 : Over.mk (𝟙 (Spec (of (𝓞 L)))) ⟶ B.A).left (D.opens none) :=
    Origin.chart_of_reductions σ C par (fun p _ _ => exists_reduced_section σ C p)
  obtain ⟨D,eq,ho⟩ := op
  refine ⟨D,eq,SignedLine.marking U e i hs S ha ho hp lat ?_ proj⟩
  rw [← Pic.pull_picClass,eq,Pic.pull_picClass,cls]

end Colmez
